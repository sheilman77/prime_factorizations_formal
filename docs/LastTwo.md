# Deleting one of the two largest factors

In an ascending prime factor list we count factors with multiplicity. For a positive integer $m$, let $J_n(m)$ be the product of the longest prefix of that list whose product is at most $n$. In Lean this function is `Prefix.finiteSource n`.

The theorem `Arratia.lastTwoCoupling` supplies a joint law of the full source $M$ and the uniform target $N$. On every supported pair, one can choose a factor $P$ so that

$$
\operatorname{word}(N/P)
    \preceq \operatorname{word}(J_n(M))
    \preceq \operatorname{word}(M).
$$

Here $\preceq$ means initial segment.

* For $N=1$, use $P=1$.
* For a prime $N$, use $P=N$.
* For $N$ with at least two factors, use one of its two final prime factors.

The theorem includes $N\mid J_n(M)P$ and $N\mid MP$. The full joint law and the image under $(M,N)\mapsto(J_n(M),N)$ both have rational atom probabilities. The exact mass formula and the conditional sampling rule for $M$ given its finite prefix are proved in [PrefixAtoms.lean](../Arratia/PrefixAtoms.lean) and [PrefixSampling.lean](../Arratia/PrefixSampling.lean).

## Direct Hall argument

Fix a subset $A$ of $[n]$. Let $W(A)$ be the set of all words that extend at least one residual word allowed by a target in $A$. In particular, a target of 1 or a prime puts the empty word in $W(A)$. Let $U$ be the integers whose ascending prime words belong to $W(A)$.

This choice is important. Extending a word preserves the event. Multiplying an integer by a small prime can change the beginning of its ascending factor list. Consequently the proof uses closure under suffix extension directly.

The Hall inequality to prove is

$$
\frac{|A|}{n}\le \Pr(J_n(M)\in U).
$$

If the empty word is available the right side is one. Otherwise every target in $A$ has at least two prime factors. Deleting its last factor exhibits a proper prefix whose product lies in $U$. Choose a first entry $rp$ no later than this prefix. There are two cases.

1. At least two factors follow the first entry. What remains is a composite $p$-rough number, so the targets with the fixed entry are counted by the corresponding rough-number bound.
2. Exactly one factor follows the first entry. The target is $rpq$. Both $rp$ and $rq$ are allowed residual products, and $r$ lies outside $U$. Thus both endpoints of the semiprime edge belong to the selected vertex set, also when $p=q$.

The fractional orientation bounds the second contribution by the sum of vertex capacities. The capacity formula cancels the composite count from the first contribution. Summing the resulting $\alpha_p/(rp)$ over the first entries bounds $|A|/n$. Each term is the exact probability of the source prefix $rp$. Two distinct first entries cannot be prefixes of the same word. Each such prefix has product at most $n$ and is therefore retained in $J_n(M)$. This proves the Hall inequality.

`Arratia.LastTwo.hall_of_triangle` uses only the triangle of master inequalities at $n$. The global master theorem supplies it. The finite weighted Hall theorem then gives a rational transport. Restoring $M$ conditional on the finite source preserves its geometric law and the support restriction. Projecting the lifted joint law back to the finite prefix recovers the original finite joint law exactly.

## What the theorem specifies

The coupling may choose its own probabilities for the two eligible deletions. The measurable choice of a deletion is formalized in `Arratia.jointWitness`. The [sparse network proof](SparseNetwork.md) gives an integral flow after clearing by the cutoff LCM. The manuscript’s particular logarithmic randomization conditional on the target is a separate claim and remains outside this formalization.
