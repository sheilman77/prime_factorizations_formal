# Theta and prime counts from 216,000 onward

For every real $x\ge216{,}000$, the declarations in
`Arratia/Theta4Result.lean` give

$$
0.9839x\le\theta(x)\le1.014x,\qquad
  \frac{x}{\log x}\left(0.9839+\frac{0.985}{\log x}\right)
  \le\pi(x)\le
  \frac{x}{\log x}\left(1.014+\frac{1.14}{\log x}\right).
$$

The names in `Arratia.Theta4` are
`theta_lo_exact`, `theta_hi_exact`, `pi_lo_exact` and `pi_hi_exact`.
The upper-window argument uses `theta_lo`, `theta_hi`, `pi_lo` and
`pi_hi`. These retain the same upper bound on theta and relax the
other constants. Throughout, $\theta$
and $\pi$ include the prime at the argument when it is prime.

## Finite panels

On $216{,}000\le x<10^8$, `Mesh.finite_bounds` gives
$0.996x\le\theta(x)\le1.009x$ and

$$
\frac{x}{\log x}\left(0.996+\frac{1.19}{\log x}\right)
  \le\pi(x)\le
  \frac{x}{\log x}\left(1.009+\frac{1.10}{\log x}\right).
$$

The computation starts at 98,304. There are 1,229 primes below
10,001 and a further 8,210 in $[10{,}001,98{,}304)$. The initial
bounds for the sum of their logarithms come from
`Arratia.Buchstab.Mesh.initial`. Each panel $[s,e)$ advances the
rank, which counts primes strictly below its argument, by the exact
number of primes there. The sieve removes multiples of all primes
through 10,000. This suffices for every position in the computation.

Write $r,R$ for the ranks at $s,e$, let $S=10^9$, and let
$\ell\le S\log s$ and $h\ge S\log e$ be directed integer bounds.
For $x\in[s,e)$ we have $r\le\pi(x)\le R$. With the positive
factor $1000S^2\log^2 x$ cleared, the tests

$$
e(996Sh+1190S^2)\le1000r\ell^2,\qquad
 1000Rh^2\le s(1009S\ell+1100S^2)
$$

suffice for both prime-count bounds. The theta tests use monotonicity
between the same two endpoints. The checker skips the four comparisons
when $e\le216{,}000$ and still advances the rank and theta bounds.

The kernel checks 393 blocks covering 20,460 panels. The declarations
`Mesh.run_sound`, `Mesh.checked` and `Mesh.join` prove that each
accepted block and each concatenation of adjacent blocks transports
the three endpoint quantities and certifies all real arguments in its
range from 216,000 onward. The Python script
`scripts/theta4mesh.py` reproduces the proposed literals and compares
them with those in the Lean files. Its `--write` option regenerates the
files. The Lean build checks every certificate independently of Python.

## Unbounded range

Write $L_n=\log n$, $G_n=\pi(n)L_n-\theta(n)$, and
$\delta_n=L_{n+1}-L_n$. Since a new prime contributes the same
new logarithm to both terms defining the gap, the exact identity
$G_{n+1}=G_n+\pi(n)\delta_n$ holds even when $n+1$ is prime.
Multiplication by $L_{n+1}$ gives

$$
G_{n+1}L_{n+1}-G_nL_n
   =\pi(n)L_n\,\delta_n+G_{n+1}\delta_n.
$$

At $n=10^8$, the certified count and both endpoint bounds on theta
yield $0.060n\le G_n\le0.0617n$. The endpoint logarithm therefore
starts the induction for
$0.9851n\le G_nL_n\le1.14n$. In the induction step the existing
estimates give

$$
0.98593n\le\pi(n)L_n\le1.076n,\qquad
 0\le G_{n+1}\le0.062(n+1),\qquad
 0.99999\le n\delta_n\le1.
$$

These imply the same bounds on the next integer.
For $n=\lfloor x\rfloor$ the count and theta stay fixed on
$[n,n+1)$. The inequality $n(\log x-\log n)\le x-n$
controls the increase of the product within that interval. This gives

$$
0.985x\le \bigl(\pi(x)\log x-\theta(x)\bigr)\log x\le1.14x.
$$

Combining this with the existing two-sided theta bounds gives the
prime-count estimates above. The induction and interpolation are
`gap_bounds` and `gap_real` in `Arratia/Theta4Large.lean`.
