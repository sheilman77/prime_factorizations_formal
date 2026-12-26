# Arratia’s one-prime coupling in Lean 4

[Main theorem](Arratia/OnePrime.lean) · [Statement check](tests/Statement.lean) · [Proof guide](docs/ProofGuide.md) · [PDF overview](docs/arratia_lean_note.pdf) · [Verification](docs/Verification.md)

For each positive integer $n$, one can jointly sample a uniform integer $N$ from $\{1,\ldots,n\}$ and mutually independent geometric variables $Z_p$ indexed by the primes $p\le n$. Each $Z_p$ has tail probability $\Pr(Z_p\ge a)=p^{-a}$ for every integer $a\ge 0$. The coupling satisfies

$$
\sum_{\substack{p\le n \\ p\ \mathrm{prime}}}
  \max\{v_p(N)-Z_p,0\}\le 1
\qquad\text{almost surely}.
$$

Here $v_p(N)$ is the exponent of $p$ in $N$. Equivalently, if $M$ is the product of the prime powers $p^{Z_p}$, then $N$ divides $M$ after multiplying $M$ by at most one prime. The coupling may depend on $n$, and $N$ may depend on the geometric variables.

## Palomar submission

This branch prepares [Theorem 2.1](https://hexagonmath.org/2612.08170v1) for [Palomar](https://palomar-registry.org/how-to-submit). It is based on the [original Lean 4.24.0 release](https://github.com/sheilman77/prime_factorizations_formal/tree/06c6bf92fbc2a93ceb93c21b81abf4545efcce95). The [local verification results](docs/Verification.md#local-checks-for-the-lean-4370-port) cover the Lean build, statement and axiom audits. The full sandboxed replay remains to be checked on the published commit.

- [Challenge.lean](Challenge.lean) states `ArratiaSubmission.main_result` using Mathlib alone. Its single `sorry` marks the statement to be checked.
- [Solution.lean](Solution.lean) independently states the same theorem and proves it by applying `Arratia.arratia_one_prime`. It never imports the challenge.
- [comparator.json](comparator.json) identifies the two modules and permits only `propext`, `Classical.choice` and `Quot.sound`.
- [formalization.yaml](formalization.yaml) records the scope, attribution and relationship to the paper. Steven Heilman is the project author and maintainer. The paper credits the proof and formalization to ChatGPT Astra 6.3. The project uses the [Apache 2.0 license](LICENSE). The source paper retains its own license.

Pushing a branch named `palomar` starts [Palomar mechanical preflight](.github/workflows/palomar-preflight.yml) on GitHub Actions. This uses the registry's pinned reusable workflow and the maintainer's authorization category. Review the result under **Actions**. After a successful check, copy that commit's full 40-character SHA and use it with the public repository URL at the [submission site](https://submit.palomar-registry.org). The project uses the default paths, so leave all three optional path fields blank. Save the private status link. Registration requires a separate submission. A merge or subsequent edit creates a different commit that needs its own check.

## Build and verify

Use Git, [Elan](https://github.com/leanprover/elan) for Lean and Lake, and Python 3.10 or later. [lean-toolchain](lean-toolchain) selects Lean 4.37.0. [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies. From the repository root, run

```sh
lake exe cache get
python3 scripts/verify.py --serial
```

The first command fetches compiled Mathlib dependencies. The second builds the full project, including both Palomar modules, and runs the statement, axiom, dependency and source checks. A first build can take hours. The serial option limits peak memory. For an incremental build, use `python3 scripts/verify.py`. To build the library alone, run `lake build`. For the two Palomar targets and their dependencies, run `lake build Challenge Solution`.

The [GitHub Actions workflow](.github/workflows/verify.yml) runs on demand. Under **Actions**, select **Verify Arratia** and then **Run workflow**.

## Inspect the theorem

```lean
import Arratia.OnePrime

#check Arratia.arratia_one_prime
#print axioms Arratia.arratia_one_prime
```

The theorem takes `(n : ℕ) (hn : 0 < n)`. It uses Mathlib’s `iIndepFun` for mutual independence and natural-number subtraction for the positive part. The case $n=1$ has an empty prime sum.

| File | What it checks |
| --- | --- |
| [tests/Statement.lean](tests/Statement.lean) | Restates the conclusion in Mathlib notation and applies the theorem. |
| [ArratiaEquivalence.lean](ArratiaEquivalence.lean) | Proves both directions between the public formulation and the expanded manuscript formulation using Mathlib alone. |
| [ArratiaStatementCheck.lean](ArratiaStatementCheck.lean) | Checks the full type by definitional equality and derives the manuscript formulation from the proved theorem. |
| [tests/AxiomAudit.lean](tests/AxiomAudit.lean) | Rejects project axioms and checks the transitive axiom dependencies of all project theorems. |
| [tests/Dependencies.lean](tests/Dependencies.lean) | Checks that the main proof uses the arithmetic estimates and probability lemmas. |

The [archived Lean 4.24.0 audit](logs/verification.txt) covered 322 project modules and 7,274 theorem declarations, including private and generated lemmas. It found only `propext`, `Classical.choice` and `Quot.sound`. The [statement correspondence audit](logs/ArratiaStatementAudit.txt) records the two additional checks for that earlier version.

## Read the proof

The [proof guide](docs/ProofGuide.md) connects estimates for rough numbers to a fractional orientation, a weighted Hall argument and the final probability law. The analytic ranges meet at 216,000. See the [finite recurrence](docs/Lower4.md), [prime estimates](docs/Theta4.md) and [unbounded range](docs/Upper4.md).

The target is the first theorem of the [reference manuscript](reference/arratia_one_prime_proof_revised.tex). The Lean proof uses different estimates in the last two ranges. Additional results cover [conditional sampling](docs/PrefixSampling.md), [last-two deletion](docs/LastTwo.md) and [sparse integral transport](docs/SparseNetwork.md). The prescribed logarithmic deletion law and a single joint construction for every cutoff are outside the scope of the formalization.

For certificate regeneration, individual kernel replays and the original audit records, see [Verification and provenance](docs/Verification.md).
