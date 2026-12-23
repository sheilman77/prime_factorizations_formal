# How the Lean proof fits together

The target is the first theorem of the manuscript in [reference/arratia_one_prime_proof_revised.tex](../reference/arratia_one_prime_proof_revised.tex). The formal argument uses a different set of estimates in its last two ranges. All names below are relative to `Arratia`.

## Reading the statement

Start with [tests/Statement.lean](../tests/Statement.lean). The statement before the proof term uses Lean and Mathlib alone. In particular, it does not require a project-specific definition of a coupling, independence, an exponent distribution, or an exceptional event.

* The sample space is $\mathbb N\times\mathbb N$, with the usual discrete measurable structure. The probability measure is the measure of a probability mass function on that space.
* A sample is $(M,N)$. The target variable is the second projection. The probability of $N=k$ is $1/n$ on the positive integers through $n$ and zero elsewhere.
* Set $Z_p=v_p(M)$. The index type in the independence assertion is exactly $\{p\in\mathbb N:p\text{ prime},\ p\le n\}$. The Lean function $Z$ is defined on all natural numbers for convenient use in a sum. Only those prime indices occur in the required laws.
* `ProbabilityTheory.iIndepFun` asserts mutual independence of this family. For every prime index $p$ and every natural $a$, the tail probability is $1/p^a$. No independence between $N$ and the vector is required.
* Natural subtraction gives $\max(0,v_p(N)-Z_p)$. The final quantifier `∀ᵐ` means almost everywhere with respect to the same probability measure.

`onePrimeWithMultiplier` gives the positive source, bounds on the target, and the identity

$$
M=\prod_{p\le n}p^{v_p(M)}
$$

almost surely. It also supplies the factor

$$
P=\prod_{p\le n}p^{(v_p(N)-v_p(M))_+}.
$$

The theorem proves $N\mid MP$. If $N\mid M$ then $P=1$. In the other case $P$ is the unique deficient prime. At $n=1$ the index family is empty. The sum is zero and the product is one.

`Geometric.exponentVector` is an independent sequence of uncapped draws, ordered by the sorted list of primes. The support has exactly the prescribed length. In [JointLaw.lean](../Arratia/JointLaw.lean), events on arbitrary subsets of the prime coordinates are computed from the cylinder lemma. Intersections factor into products of marginal probabilities. This yields Mathlib independence on the actual joint probability space. The PMF is countably supported, so a support inequality implies the almost-everywhere assertion.

## From an arithmetic inequality to transport

Write $\Phi(p,y)$ for the number of positive integers at most $y$ with no prime divisor below $p$. In the following sums and products the indices are prime. Put

$$
\alpha_p=\prod_{q<p}(1-1/q), \qquad
 E(p,y)=\Phi(p,y)-y\alpha_p,\qquad C=11/10.
$$

`Arithmetic.Master p y` means

$$
E(p,y)\le
 1+\frac{\log p}{C}\sum_{p<q\le y}\alpha_q
 -\frac{\alpha_p}{C}\sum_{q<p}\log q.
$$

Here is the chain of implications used for the main theorem.

1. `master_all` supplies this inequality for all prime $p$ and real $y\ge p$. In particular it supplies every finite triangle $p\le m,\;pm\le n$.
2. `load_from_triangle` in [Local.lean](../Arratia/Local.lean) bounds the load of each vertex of a fractional orientation of the semiprime graph. When $p^2\le x$ it uses the master inequality at $x/p$ and a floor comparison. When $p^2>x$ it uses the diagonal instances of the same triangle.
3. `Charging.core_count_le_firstEntry_mass` covers every target in the deletion core of a divisibility upset. A first entry with at least two factors remaining is charged to a composite rough number. The one-factor remainder contributes a semiprime edge. The orientation bound lets these charges fit into the mass of the first-entry cylinders.
4. `ProbabilityCharging.fullCoreBound_of_feasible_orientations` uses disjointness of those cylinders and their exact geometric probabilities. `Geometric.fullCoreBound_implies_capped` transfers the resulting inequalities to the finite gcd cap.
5. The weighted Hall theorem supplies an integer flow on the cap. The source conditional on its cap is then restored. This preserves both marginals and divisibility, including outcomes with $M>n$. The resulting existence assertion is `arratiaConjecture`.
6. `onePrime` and `arratia_one_prime` express the conclusion directly with prime valuations, geometric tails, mutual independence, and a measure-one bound.

The integer source has support consisting exactly of the positive integers all of whose prime divisors are at most $n$. On this support its mass at $m$ is $\alpha_{n+1}/m$. [SourceAtoms.lean](../Arratia/SourceAtoms.lean) proves this description. The two rational coupling theorems use finite integer flow, rational conditional probabilities, and injectivity of exponent reconstruction on the support. Each atom has rational probability. These countably many probabilities need not have a common denominator.

## The two ranges meet at 216,000

`master_of_windows` in [FourthWindow.lean](../Arratia/FourthWindow.lean) applies the two inputs below at the same $t=216000$.

| Input | Verified domain | Result |
|---|---|---|
| `Lower4.bound` | Integer $59\le p<t$, real $p^2\le y<\max(p^4,512^4)$ | $E(p,y)\le 7y(\log p)^3/(\log y)^4$. If $p>601$, also $(\log y)^2(E(p,y)+p)\le0.465y\log p$. |
| `Upper4.density_verified` | Real $z\ge t,\ z^2\le x\le z^4$ | $(\log z)\Phi(z,x)/x\le0.5876$. |

The hypotheses of the original reductions concern certain integer jumps. Both new estimates hold over the larger domains shown. The upper range includes the point $z=t$. Neither result requires the threshold to be prime.

The finite calculation uses blocks with endpoints $\min(t,\lceil(7/6)^k\rceil)$. Dividing $y$ by a prime in a single block reaches at most two earlier intervals of the argument grid. A two-sided recurrence with integer bounds traverses 320 initial cells and 61 further rows of 320 cells each. This avoids scanning every argument up to $216000^4$. The code proves the recurrence in Lean, including the effect of rounding, before applying the integer tests to its rows. See [Lower4.md](Lower4.md).

On the upper range, the prime estimates are proved first for a finite mesh reaching $10^8$, then by an unbounded argument. The sharper prime counts control the semiprime contribution up to the cube. One more use of the Buchstab identity handles the interval up to the fourth power. See [Theta4.md](Theta4.md) and [Upper4.md](Upper4.md).

## Coverage of the remaining cases

[Frontier.lean](../Arratia/Frontier.lean) uses the previously checked small thresholds, ranges below the square, finite rectangles and tails to describe the outstanding cases. In particular, all thresholds through 601 and all arguments at most the square are already handled.

For $p\ge216000$ the upper estimate above the cube combines with the lower product bound $\alpha_p\log p\ge0.56034$. At and below the cube the sharper earlier estimates are used. `upper_window_bound` supplies both the master inequality and the discrepancy estimate on the required jumps. Below 216000, `Lower4.bound` gives the discrepancy directly and pays for $E+p$ where the master reduction needs it.

The initial discrepancy estimate extends from jumps to all intervening integers, then to real arguments. `Buchstab.Decay.propagate` uses strong induction on the prime threshold and the iterated Buchstab identity. The resulting `rough_discrepancy` holds for every prime $p\ge59$ and real $x\ge p^2$. `Buchstab.Decay.fourth_power` handles the outstanding indices at and above the fourth power, including equality. Thus neither the finite mesh nor the earlier ten-billion triangle bounds the cutoff of the final theorem.
