# Geometric atoms and conditional prefix sampling

All theorem names below are in `Arratia.Geometric`. The modules can
be checked together with `lake build Arratia.PrefixSampling`.

## The integer source

`Arratia.SourceAtoms` proves that the support of $M_n$ consists
exactly of the positive integers whose prime factors are at most $n$.
For each such integer $m$, `sourceLaw_apply` gives

$$
\Pr(M_n=m)=\frac1m\prod_{q\le n}\left(1-\frac1q\right),
$$

with products over primes. The proof uses the joint event fixing each
prime exponent. Reconstruction identifies this event on the support
with the singleton $\{m\}$. The full formula including zero masses
is `sourceLaw_apply_ite`. The theorem `sourceLaw_hasRationalMass`
applies to the entire countable law.

## The longest admissible prefix

For $1\le j\le n$, let $P^+(j)$ be the greatest prime factor
with $P^+(1)=1$. Define

$$
A_n(j)=\{q\le n:q\text{ prime},\
                q<P^+(j)\ \text{or}\ q\le\lfloor n/j\rfloor\}.
$$

In `Arratia.PrefixAtoms`, `finiteSource_iff_coordinates` identifies
$J_n=j$ with the event that $v_q(M_n)=v_q(j)$ for $q\in A_n(j)$
and $v_q(M_n)\ge v_q(j)$ for every other prime through $n$.
The sorted order of the word fixes all multiplicities below
$P^+(j)$. Maximality of the prefix prevents an additional prime
of size at most $n/j$.

The theorem `finiteSource_apply` multiplies the coordinate
probabilities and proves

$$
\Pr(J_n=j)=\frac1j\prod_{q\in A_n(j)}\left(1-\frac1q\right).
$$

`finiteSource_support_iff` proves that all and only $1,\ldots,n$
have positive probability when $n>0$. The theorem
`finiteSource_hasRationalMass` supplies the rationality needed to
clear denominators in the finite transport problem.

## Conditional sampling

`Arratia.PrefixSampling` defines `givenPrefix` by restricting the
original integer law to $J_n=j$ and normalizing it.
`givenPrefix_fiber` identifies this law with the conditional kernel
`Probability.fiberKernel` for the map `Prefix.finiteSource n`.
The conditional exponents are independent by `givenPrefix_independent`.
Their exact distributions, proved in `givenPrefix_marginal`, are

$$
v_q(M_n)\mid J_n=j \ \sim\
 \begin{cases}
   v_q(j), & q\in A_n(j),\\
   v_q(j)+G_q,&q\notin A_n(j),
 \end{cases}
 \qquad \Pr(G_q=k)=(1-1/q)q^{-k}.
$$

`primeExponent_tail_event` proves the geometric translation rule
for arbitrary events. `givenPrefix_cylinder` gives the product
probability for any subset of the prime coordinates.
