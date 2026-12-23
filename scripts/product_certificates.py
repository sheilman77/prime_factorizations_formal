#!/usr/bin/env python3
"""Recompute and compare the integer certificates used by Arratia.Product.

The optional --output DIRECTORY saves regenerated Lean rows for inspection.
All mathematical correctness checks are performed by Lean, independently of
this standard-library-only script.
"""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCALE = 10**9
D = 10**12
N = 98304
PROOF = "(by decide) (by decide) (by decide +kernel)"


def log_bounds(q):
    k = q.bit_length() - 1
    a, b = q - 2**k, q + 2**k
    low = 693147180 * k + (2 * SCALE * a * (3 * b**2 + a**2)) // (3 * b**3)
    return low, low + 2000001 + k


def states():
    """Map each endpoint q to the state for primes strictly below q."""
    composite = bytearray(N + 1)
    a = b = D
    low = high = theta = count = 0
    values = {}
    for q in range(2, N + 2):
        if q == 2 or q % 1024 == 0 or q == N + 1:
            values[q] = (f"{a} {b} {low} {high}", theta, count)
        if q > N:
            break
        lq, hq = log_bounds(q)
        if 241 <= q < N and a * lq < 550000000 * D:
            raise ValueError(f"product check fails at {q}")
        if not composite[q]:
            for j in range(q * q, N + 1, q):
                composite[j] = 1
            a = a * (q - 1) // q
            b = b * (q - 1) // q + 1
            low += lq // (q - 1)
            high += hq // (q - 1) + 1
            theta += lq
            count += 1
    return values


def generate(values):
    sets = {
        "Checked": [2] + list(range(1024, 16385, 1024)),
        "Extended": list(range(16384, N + 1, 2048)),
        "ThetaSeed": [2] + list(range(4096, N, 4096)) + [N + 1],
        "CountSeed": [2] + list(range(4096, 32769, 4096)),
    }
    for name, endpoints in sets.items():
        rows = []
        for i, j in zip(endpoints, endpoints[1:]):
            a, t, k = values[i]
            b, u, m = values[j]
            if name == "ThetaSeed":
                theorem = f"below{i} : Below {i} {t} → Below {j} {u}"
                step = f"check_sound {j-i} {i} {t}"
            elif name == "CountSeed":
                theorem = f"tally{i} : rank {i} = ({k}:ℕ) → rank {j} = ({m}:ℕ)"
                step = f"tally_sound {j-i} {i} {k}"
            else:
                theorem = f"row{i} : Span {i} {j} {a} {b}"
                step = f"run_sound {j-i} {i} {a}"
            rows.append(f"theorem {theorem} :=\n  {step} {PROOF}\n")
        yield f"Product{name}", rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write generated rows as text files")
    args = parser.parse_args()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
    for module, rows in generate(states()):
        path = ROOT / "Arratia" / f"{module}.lean"
        source = path.read_text(encoding="utf-8")
        block = "\n".join(rows)
        if args.output:
            (args.output / f"{module}.rows.txt").write_text(block, encoding="utf-8", newline="\n")
        if block not in source:
            raise SystemExit(f"Certificate block differs from {path}")
        print(f"{module}.lean matches all {len(rows)} generated rows")


if __name__ == "__main__":
    main()
