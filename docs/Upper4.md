# An upper bound through the fourth power

The theorem `Arratia.Upper4.density_verified` proves that for every real
$z\ge216000$ and $z^2\le x\le z^4$,

$$
\frac{\log z}{x}\Phi(z,x) \le 0.5876 .
$$

Here $\Phi(z,x)$ counts positive integers up to $x$ with all prime
factors at least $z$. The bound includes real split points, both
endpoints, and the jump at $x=z^3$ when $z$ is prime.

`Arratia.Upper4.verified` specializes this result to
`Arratia.UpperWindow 216000`. The theorem `Arratia.Upper4.strip`
also supplies the estimates in `Arratia.Buchstab.Decay.Strip` at
$10^8$. The upper window is one of the two hypotheses of
`Arratia.arratiaConjecture_of_windows`. The other hypothesis concerns the
finite range below 216000 and is separate from this estimate.

## Prime bounds and partial summation

Set $U=1.014,\ L=0.98,\ J=1.23,\ K=0.90$. The prime estimates in
[Upper4Bounds.lean](../Arratia/Upper4Bounds.lean) use the four theorems
`Theta4.theta_hi`, `Theta4.theta_lo`, `Theta4.pi_hi`, and `Theta4.pi_lo`.
For $v\ge216000$ these give

$$
Lv\le\theta(v)\le Uv,\qquad
 \frac v{\log v}\left(L+\frac K{\log v}\right)
 \le\pi(v)\le
 \frac v{\log v}\left(U+\frac J{\log v}\right).
$$

At the start of a prime sum one needs $\theta(a^-)$, the sum of
$\log q$ over primes strictly less than $a$. The possible jump is
at most $\log a\le a/16000$. Hence $Ua-\theta(a^-)\le Da$ with
$D=0.0341$.

For nonnegative decreasing weights $f$, the theorem
`Upper4.abel_sum` gives

$$
\sum_{a\le q\le b}\log q\,f(q)
 \le U(F(b)-F(a))+Da f(a)
$$

when $(v-u)f(v)\le F(v)-F(u)$ on the interval. The sum is over
primes and may also exclude the upper endpoint. This last convention
is used for the fourth-power step.

## From the square to the cube

Write $u=\log x/\log z$, $w=1/\log z$ and $P=\pi(\sqrt x)$.
The exact count in `Buchstab.first_exact` contains a term
$-P^2/2$. Applying the lower prime estimate here produces a
contribution $-2w(L+2Kw/u)^2/u^2$ after normalization. Retaining
the cross term of the square yields a negative quadratic correction
in $w$.

For $2\le u\le3$, the prime counts at $x/q$ lead to two sums of
$1/(q\log^k(x/q))$, with $k=1,2$ and $z\le q\le\sqrt x$. Their
primitive differences after partial summation are $w^k I_k(u)$, where

$$
I_1(u)=\frac{\log(u-1)}u,\qquad
 I_2(u)=\frac{\log(u-1)+1-1/(u-1)}{u^2}.
$$

Combining these terms gives the following majorant, proved in
`Upper4.density_bound` and expanded from `Upper4.envelope`.

$$
\begin{aligned}
 &\frac{U+U^2\log(u-1)}u\\
 &\quad + w\frac{J-2L^2+UJ(\log(u-1)+1-1/(u-1))}{u^2}
         -\frac{8LK w^2}{u^3}\\
 &\quad + D\frac{w}{u-1}\left(U+J\frac{w}{u-1}\right)
         +0.0001+0.051 e^{-49(u-2)/4}.
 \end{aligned}
$$

The proof splits at $2.1,\ 2.25,\ 2.5$. The exponential term matters
most near the square, while the leading profile reaches its maximum
farther to the right. The coefficient of $w$ is at most $0.0886$
by tangent bounds at $u=3$. Together with the quadratic term it
contributes at most $0.0055$ since $w\le4/49$. All decimals here
are rational constants in Lean.

| Lean theorem | Domain | Upper bound |
| --- | --- | --- |
| `Upper4.first` | $2\le u\le3,\ z\ge216000$ | $0.5864$ |
| `Upper4.endpoint` | $u=3,\ z\ge216000$ | $0.5828$ |
| `Upper4.endpoint_large` | $u=3,\ z\ge10^8$ | $0.581$ |

## From the cube to the fourth power

For $3\le u\le4$, let $b=x^{1/3}$ and $r=\log z/\log b$.
In the half-open Buchstab identity

$$
\Phi(z,x)=\Phi(b,x)+\sum_{z\le q<b}\Phi(q,x/q),
$$

each inner argument satisfies $q^2\le x/q\le q^3$. The endpoint
has $x=b^3$. Another partial summation, now with weight
$1/(q\log^2 q)$, gives

$$
\frac{\log z}{x}\Phi(z,x)
 \le 0.5828\,r+0.5864\left(1.014(1-r)+0.0028\right)
 \le 0.5876 .
$$

The last inequality uses $r\ge3/4$. The theorem
`Upper4.through_fourth` joins the two closed intervals.
