# Lower window below 216000

In `Arratia.Lower4Result`, the theorem `Arratia.Lower4.bound` treats every
integer $59\le p<216000$ and every real
$p^2\le y<\max(p^4,512^4)$. Write

$$
E(p,y)=\Phi(p,y)-y\prod_{q<p}(1-1/q),
$$

where $q$ ranges over primes and $\Phi$ counts positive integers at
most $y$ with no prime factor smaller than $p$. The theorem gives

$$
E(p,y) \le 7\,\frac{y(\log p)^3}{(\log y)^4}.
$$

When $601<p$ it also gives

$$
(\log y)^2(E(p,y)+p)\le \frac{465}{1000}\,y\log p.
$$

The specialization `Arratia.Lower4.nat_bound` gives the two estimates
at integer arguments. The theorem `Arratia.lower_window_at_216000` in
`Arratia/OnePrime.lean` combines them to give `LowerWindow 216000`. The second estimate uses only the
`threshold` field of `Frontier`. The proof covers composite thresholds
and real arguments between jumps of the rough count.

## Grid and induction

Put $R=7/6$, $D=10^9$, $I_i=[R^i,R^{i+1})$, and
$e_k=\min(216000,\lceil R^k\rceil)$. The indices
$19\le k<80$ give 61 blocks from $e_{19}=19$ through $e_{80}=216000$.
Every row has 320 entries for $0\le i<320$. Each entry stores two
nonnegative integer bounds $U_i,V_i$ satisfying

$$
D E(p,y)\le U_i y,\qquad -D E(p,y)\le V_i y
 \qquad (y\in I_i).
$$

Initially $|E(19,y)|\le15$ follows from the bound $112/15$
at threshold 17 and a single application of the prime recurrence.
`seed_good` in `Arratia.Lower4Step` converts this to the first row. For each block,
a row known at $e_k$ gives a new row valid simultaneously for
$e_k\le p\le e_{k+1}$.

The half-open Buchstab identity for the discrepancy is

$$
E(p,y)=E(e_k,y)-\sum_{e_k\le q<p} E(q,y/q).
$$

For every prime in the sum, $R^k\le q<R^{k+1}$. If $i>k$ and
$y\in I_i$, then $y/q$ lies in $I_{i-k-1}$ or $I_{i-k}$.
Both have index smaller than $i$, so the proof can use the
**new** row at those indices. Let $M^-$ be the larger of the two
new $V$ entries and $M^+$ the larger of the two new $U$ entries.
For $i\le k$, use $M^-=A_k$ and $M^+=D$ from the trivial
bounds $0\le\Phi(q,x)\le x$, where

$$
A_k\ge D\alpha(e_k),\quad
 \alpha(z)=\prod_{q<z}(1-1/q),\qquad
 W_k\ge D\sum_{e_k\le q<e_{k+1}}\frac1q.
$$

Writing $U'_i,V'_i$ for the new row, the checked inequalities are

$$
D U'_i\ge D U_i+W_k M^-,
 \qquad D V'_i\ge D V_i+W_k M^+.
$$

There is a second way to verify the negative bound. One and the
surviving primes imply
$\Phi(p,y)\ge\max(0,1+\pi(y)-B_k)$, where
$B_k=\#\{q<e_{k+1}:q\text{ prime}\}$.
For a lower bound $N_i\le\pi(y)$ throughout $I_i$, put

$$
C_{ki}=\left\lfloor\frac{D\max(0,1+N_i-B_k)}{R^{i+1}}\right\rfloor .
$$

Then $D\Phi(p,y)\ge C_{ki}y$. The verifier accepts
$A_k\le V'_i+C_{ki}$ in place of the second update inequality.
For $i<80$, $N_i$ counts primes strictly below $e_i$.
For $i\ge80$, set $n=\lfloor R^i\rfloor\ge216000$.
`Arratia.Cheb.pi_953` and $\log R\le155/1000$ justify
$N_i=\lfloor953 n/(155i)\rfloor$.

## Checking the target inequalities

For a threshold $p\in[e_k,e_{k+1})$ and $y\in I_i$ in the
claimed range, `index_bounds` gives $26\le k$, $2k\le i$ and
$i<4(k+1)$ or $i<162$. In particular $i<320$.
If $p>601$, then $k\ge41$. The verified series for $\log R$
gives

$$
154 k /1000\le\log p,\qquad \log y\le155(i+1)/1000.
$$

Since $y\ge p^2$, the integer
$c_k=\lfloor D/R^k\rfloor+1$ satisfies $Dp\le c_k y$.
The two remaining integer tests are

$$
U'_i(155(i+1))^4\le 7000 D(154k)^3,
 \qquad (U'_i+c_k)(155(i+1))^2\le465D(154k).
$$

The second test applies for $k\ge41$. `Arratia.Lower4Bound`
proves that these tests suffice for the displayed real inequalities.

## Replay and regeneration

From the project root run

```sh
lake build Arratia.Lower4Result
python3 scripts/prime_cells.py
python3 scripts/lower4.py
```

The Python commands compare freshly generated data with the source
files. Pass `--write` to either command to regenerate its files.
Only the Python standard library is required.

`prime_cells.py` produces `Lower4Data`, `Lower4Leaf0` through
`Lower4Leaf3` and `Lower4Tables`. The proofs in `Lower4Verify`
justify the primality scan, the exact counts and the upward rounding
at each prime. `lower4.py` produces `Lower4Envelope` with two
packed natural numbers per row, using 40 bits per entry.
`Lower4Check` defines all the integer tests. The kernel verifies
320 seed entries and 19,520 updates using `decide +kernel`.
The Lean proof checks the actual coefficients read from the packed
rows and uses no assumption about the generator or the packing.
