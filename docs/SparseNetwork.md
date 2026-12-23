# An integer flow on the prefix tree

The endpoint is `Arratia.Sparse.sparse_max_flow` in `Arratia/SparseFlow.lean`. It holds for every positive integer $n$, including 1. Let

$$
Q=\operatorname{lcm}(1,\dots,n),\qquad
  \sigma(j)=\Pr(J_n(M)=j).
$$

## Clearing the denominators

For $1\le j\le n$, the exact prefix law is

$$
\sigma(j) = \frac{\prod_{q\in A_n(j)}(q-1)}{j\prod_{q\in A_n(j)}q},
  \qquad
  A_n(j)=\{q\le n:q\text{ prime},\ q<P^+(j)\text{ or }jq\le n\}.
$$

Here $P^+(1)=1$ and otherwise $P^+(j)$ is the largest prime factor.

The entire denominator before cancellation divides $Q$. To see why, first fix one $q$ in the product. If $jq\le n$, then $jq\mid Q$ immediately. Otherwise write $j=kp$ with a prime $p>q$. Then both $kp$ and $kq$ divide $Q$, and $p,q$ are coprime. It follows that $kpq\mid Q$. The same coprimality argument combines all the distinct primes $q$, keeping $j$ as the common factor at every step. Also $n\mid Q$. The proof is in [PrefixDenominator.lean](../Arratia/PrefixDenominator.lean).

## Integer weights

The theorem `Sparse.exactFlow` in [IntegralTransport.lean](../Arratia/IntegralTransport.lean) applies the weighted Hall theorem after clearing the prefix and target probabilities by this particular $Q$. It gives a nonnegative integer matrix $w$ with

$$
\sum_i w_{ji}=Q\sigma(j),\qquad
   \sum_j w_{ji}=Q/n .
$$

A positive entry is possible only if the target $i$ has an allowed residual that is a prefix of $j$. The indices in Lean have type `Fin n`, so each represented positive integer is one more than its index.

## Graph and paths

The vertex set consists of an origin, a sink, $n$ tree vertices and $n$ target vertices. The four kinds of directed arcs are as follows.

| From | To | Capacity | Number at most |
| --- | --- | --- | ---: |
| Origin | Tree vertex $j$ | $Q\sigma(j)$ | $n$ |
| Tree vertex $j>1$ | Tree vertex obtained by deleting its last prime | $Q$ | $n-1$ |
| Permitted residual of $k$ | Target $k$ | $Q$ | $2n$ |
| Target $k$ | Sink | $Q/n$ | $n$ |

The two residual choices coincide for a repeated last prime and for targets with at most one prime letter. The edge set is a finite set, so repeated choices give a single arc. The upper bounds are $2n+2$ vertices and $5n-1$ arcs. The theorem `Sparse.edge_endpoints` verifies closure of the edges on this vertex set.

[PrefixRoutes.lean](../Arratia/PrefixRoutes.lean) and [SparseNetwork.lean](../Arratia/SparseNetwork.lean) prove that a tree vertex reaches a target along the internal arcs if and only if the last-two prefix condition holds. One direction follows by tracing the parent edges. Conversely, if a residual is a prefix, remove the suffix one prime at a time and then take the residual edge to the target.

## Conservation and optimality

[ArcFlow.lean](../Arratia/ArcFlow.lean) routes a single positive demand by induction on the number of available arcs. Erasing the final arc leaves its starting vertex reachable, because the path can be truncated before the first use of that arc. This gives a route using each arc at most once. Adding the routes for all positive entries of $w$ gives an integral current bounded on every internal edge by $\sum_{j,i}w_{ji}=Q$.

`Sparse.Flow.feasible` expresses the three capacity bounds and the balance equations. At each vertex, internal inflow plus the supply from the origin equals internal outflow plus demand to the sink. The value is the sum received by the sink. Its $n$ incoming capacities imply an upper bound of $Q$ for any feasible flow. The constructed flow attains the bound and has the same supply and demand totals as the matrix.

Dividing the matrix by $Q$ gives the finite coupling. The existence proof uses the Hall theorem to obtain the matrix and routes it through the smaller network. It does not implement a max-flow algorithm or prove a running-time bound. The separate theorem `lastTwoCoupling` lifts a rational prefix coupling to the full geometric law. Neither existence proof prescribes the manuscript's logarithmic choice probabilities.
