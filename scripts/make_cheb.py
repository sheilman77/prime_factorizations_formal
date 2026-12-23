#!/usr/bin/env python3
"""Generate or audit the Chebyshev coefficient tables in Arratia/Cheb*.lean.

With no arguments, recompute all witness values from the checked-in integer
coefficients. This uses only the Python standard library. --lean prints Lean
declarations on stdout. --search solves the original floating point programs
before recomputing the witnesses. This optional search uses NumPy and SciPy.
There is no dependency from the Lean proof to this script or to an LP solver.
"""

from argparse import ArgumentParser
from ast import literal_eval
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1] / 'Arratia'
# D, K, upper, scale, log(n)/n penalty, tail penalty in search
TABLES = {
    '1045': (240, 3000, True, 10**9, 1/17500, 2),
    '953': (240, 3000, False, 10**9, 1/17500, 2),
    '1017': (2300, 38000, True, 10**11, 2e-7, 1.22),
    '981': (1200, 18000, False, 10**11, 2e-7, 1.2),
    '985': (2100, 33000, False, 10**11, 2e-7, 1.25),
}
# Integer proof parameters. The tail penalties used to prove the final
# inequalities can be larger than the values used to guide search.
CHECKS = {
    '1045': [(17500, 2, 1045)],
    '953': [(17500, 2, 953)],
    '1017': [(260000, 2, 1017), (5000000, F(5, 4), 1014)],
    '981': [(5000000, F(5, 4), 981)],
    '985': [(5000000, F(5, 4), F(98593, 100))],
}


def propose(D, K, upper, scale, mu, tail):
    import numpy as np
    from scipy import sparse
    from scipy.optimize import linprog

    d = np.arange(1, D + 1)
    sign = 1 if upper else -1
    if K <= 3000:
        # Positive and negative parts of w_d/d. Add violated rows in batches.
        costs = np.r_[-sign*np.log(d) + mu*d + upper*(d-1)*tail/(K+1),
                      sign*np.log(d) + mu*d + (not upper)*(d-1)*tail/(K+1)]
        r = np.arange(1, K + 1)[:, None] % d
        a = sign*np.hstack((-r, r))
        b = sign*np.ones(K)
        eq = np.r_[np.ones(D), -np.ones(D)][None, :]
        active = np.arange(K) < 256
        for _ in range(50):
            lp = linprog(costs, -a[active], -b[active], eq, np.zeros(1),
                         method='highs-ds')
            if not lp.success:
                raise RuntimeError(lp.message)
            violation = b - a@lp.x
            if max(violation) < 1e-6:
                break
            idx = np.argpartition(violation, -64)[-64:]
            active[idx[violation[idx] > 1e-6]] = True
        else:
            raise RuntimeError('cutting plane iteration limit')
        units = lp.x[:D] - lp.x[D:]
    else:
        # Positive and negative parts of w_d. First differences of the
        # K inequalities involve only divisors of k and adjacent slack terms.
        rows = np.r_[np.zeros(D, dtype=int),
                     np.concatenate([np.arange(x, K+1, x) for x in d])]
        cols = np.r_[np.arange(D), np.repeat(np.arange(D), K//d)]
        data = np.r_[1./d, np.ones(len(rows)-D)]
        a = sparse.csc_array((data, (rows, cols)), shape=(K+1, D))
        diff = sparse.diags([np.ones(K), -np.ones(K-1)], [0, -1],
                            shape=(K, K), format='csc')
        slacks = sparse.vstack([sparse.csr_array((1, K)), -sign*diff])
        eq = sparse.hstack((a, -a, slacks), format='csc')
        rhs = np.zeros(K+1)
        rhs[1] = 1
        penalty = (1-1./d)*tail/(K+1)
        costs = np.r_[-sign*np.log(d)/d + mu + upper*penalty,
                      sign*np.log(d)/d + mu + (not upper)*penalty,
                      np.zeros(K)]
        lp = linprog(costs, A_eq=eq, b_eq=rhs, method='highs-ipm')
        if not lp.success:
            raise RuntimeError(lp.message)
        units = (lp.x[:D] - lp.x[D:2*D])/d
    z = [int(x) for x in np.rint(units * scale)]
    z[0] -= sum(z)
    return ([(i, v) for i, v in enumerate(z, 1) if v > 0],
            [(i, -v) for i, v in enumerate(z, 1) if v < 0])


def read(source, key):
    marker = 'def ' + key + ' : '
    return literal_eval(source.split(marker)[1].split(':=', 1)[1].split('\n\n', 1)[0].strip())


def evaluate(name, search, lean):
    D, K, upper, scale, mu, tail = TABLES[name]
    table = (ROOT / ('Cheb' + name + '.lean')).read_text(encoding="utf-8")
    proof = (ROOT / ('Cheb' + name + 'Result.lean')).read_text(encoding="utf-8")
    p, m = propose(D, K, upper, scale, mu, tail) if search else (
        read(table, 'P'), read(table, 'M'))
    assert all(1 <= d <= D and v > 0 for d, v in p+m)
    assert sum(v for d, v in p) == sum(v for d, v in m)
    diff = [0]*(K+1)
    for block, sign in [(p, 1), (m, -1)]:
        for d, v in block:
            for i in range(d, K+1, d):
                diff[i] += sign*d*v
    f = list(accumulate(diff))[1:]
    T = min(f) if upper else max(f)
    B = sum((d-1)*v for d, v in (p if upper else m)) + (T if upper else -T)
    assert T > 0 and B >= 0
    if K > 3000:
        assert sum(v for d, v in p)*K + T + 1 <= 2**63
    lengths = {d: (d**10000).bit_length()-1 for d, _ in p+m}
    pb = [lengths[d] for d, _ in p]
    mb = [lengths[d] for d, _ in m]

    def weight(block, high):
        return sum(v*(lengths[d]+high)*(693147+high) for d, v in block)

    pm = sum(d*v for d, v in p)
    mm = sum(d*v for d, v in m)
    pl = weight(p, not upper)
    ml = weight(m, upper)
    assert pm <= mm if upper else mm <= pm
    log_slope = F(ml-pl, 10**10*T)
    log = sys.stderr if lean else sys.stdout
    print(f'Cheb{name}  entries={len(p)+len(m)}  {K=}  {T=}  {B=}', file=log)
    for denominator, factor, bound in CHECKS[name]:
        error = F(pm+mm, T*denominator) + factor*F(B, T*(K+1))
        rate = log_slope + (error if upper else -error)
        print(f'  exact {rate}  approximate {float(rate):.10f}', file=log)
        assert rate <= F(bound, 1000) if upper else rate >= F(bound, 1000)
    values = {'p_mass': pm, 'm_mass': mm, 'p_log': pl, 'm_log': ml}
    if not search:
        for key, expected in [('T', T), ('K', K), ('B', B)]:
            assert re.search(rf'def {key} : ℕ := {expected}\b', table)
        assert read(proof, 'pb') == pb and read(proof, 'mb') == mb
        for key, value in values.items():
            assert re.search(rf'theorem {key} : [^\n=]+ = {value}\b', proof)
    if lean:
        print(f'-- Cheb{name}')
        for key, term in [('P', p), ('M', m)]:
            print(f'def {key} : Table :=\n  {term}\n')
        for key, term in [('T', T), ('K', K), ('B', B)]:
            print(f'def {key} : ℕ := {term}')
        for key, term in [('pb', pb), ('mb', mb)]:
            print(f'\ndef {key} : List ℕ := {term}')
        for key, value in values.items():
            print(f'-- {key} = {value}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--table', choices=TABLES, help='select one result')
    parser.add_argument('--lean', action='store_true', help='print witness declarations')
    parser.add_argument('--search', action='store_true', help='rerun numerical discovery')
    args = parser.parse_args()
    for name in [args.table] if args.table else TABLES:
        evaluate(name, args.search, args.lean)
