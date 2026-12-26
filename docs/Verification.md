# Verification and provenance

The [build instructions](../README.md#build-and-verify) run [scripts/verify.py](../scripts/verify.py) with the pinned [Lean version](../lean-toolchain) and [package revisions](../lake-manifest.json). Mathlib is at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The script needs only Python’s standard library, Lean and Lake. Use an environment with network access for initial dependency setup or supply a local Lake cache.

## Check a release

From the root of an unmodified release on Linux, check file integrity with

```sh
sha256sum -c --quiet SOURCE_MANIFEST.sha256
```

The [manifest](../SOURCE_MANIFEST.sha256) covers every distributed file except itself. It describes this snapshot. Editing a file will change its digest. The build and the workflow work independently of this manifest.

For a fast source-only check, run `python3 scripts/audit_sources.py`. It compares the root imports to the module files and scans the project, the solution and three statement checks for forbidden tokens, ignoring comments and strings. It also checks that the two copies of the equivalence proof agree. The [Lean axiom audit](../tests/AxiomAudit.lean) separately inspects declarations in the compiled environment.

## Palomar checks

Run `python3 scripts/check-lean-sources.py` for the module and file-length checks from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). The script is distributed here under Apache-2.0. The file [Challenge.lean](../Challenge.lean) deliberately leaves the target open. The corresponding theorem in [Solution.lean](../Solution.lean) must be proved independently and may use only the axioms listed in [comparator.json](../comparator.json).

For the full mechanical check, use [Palomar mechanical preflight](../.github/workflows/palomar-preflight.yml) on the exact public commit. The project's own build and source checks do not run the registry's independent kernel replay. The workflow is pinned to a [PalomarSubmission revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8). The registry can update its verifier between a preflight and a submission.

## Check the statement

After the project builds, the following commands can be run individually. The verification script runs all three. Keep the last two in separate processes because they share names in the `ArratiaStatementCheck` namespace.

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false tests/Statement.lean
lake env lean -j1 -DElab.async=false -DautoImplicit=false ArratiaEquivalence.lean
lake env lean -j1 -DElab.async=false -DautoImplicit=false ArratiaStatementCheck.lean
```

The [Mathlib-only file](../ArratiaEquivalence.lean) proves `publicForm n ↔ paperForm n` for each positive $n$. The [project check](../ArratiaStatementCheck.lean) verifies that the elaborated theorem type is definitionally equal to `∀ n : ℕ, 0 < n → publicForm n`. It also checks that the type mentions no project constants.

Both formulations use the discrete space $\mathbb N\times\mathbb N$. In `paperForm` the target takes values from 1 through $n$ everywhere, the coordinates satisfy the finite-intersection law, and the deficit and divisibility conclusions hold on one event of probability one. The translation changes the target only on a null set. The mapping from the manuscript’s prose to `paperForm` is a mathematical interpretation. Lean checks the equivalence of the two formal propositions.

## Optional independent checks

| Command from the repository root | Scope |
| --- | --- |
| `lake env lean tests/Review.lean` | Prints definitions and theorem statements for inspection. |
| `python3 scripts/replay.py OnePrime JointLaw` | Replays two selected modules in fresh environments loaded from their imports. |
| `python3 scripts/replay.py` | Replays the 63 modules listed in the [recorded replay](../logs/replay.txt). |
| `python3 scripts/check_dependency_hashes.py` | Compares the source files in `.lake/packages` with the [stored digests](DependencyProvenance.json). |

The dependency comparison covers 9 pinned revisions, 10,503 regular files and one symbolic link. Use a checkout with LF line endings and real symbolic links, such as a Linux filesystem. The comparison excludes compiled artifacts and the Lean toolchain.

### Regenerate certificates

Lean checks the integer certificates directly from the committed Lean sources. The Python generators can reproduce or audit the data in a temporary copy. The commands below use a separate environment. The recorded packaging check used Python 3.12 and NumPy 2.3.5.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-certificates.txt
.venv/bin/python scripts/reproduce.py
```

The pinned NumPy version requires Python 3.11 or later. The optional `--search` mode of `scripts/make_cheb.py` also uses SciPy. Certificate regeneration uses the existing integer coefficients and skips that search.

## Local checks for the Lean 4.37.0 port

The port was built from source with local copies of the pinned package revisions. The project used Lake's package override option to locate those copies. The distributed manifest uses the public Git repositories. The following results describe the port as packaged on December 26, 2026.

| Check | Observed result |
| --- | --- |
| Lean build | All 322 project modules, `Challenge` and `Solution` compiled. Some deprecation and linter warnings remain. |
| Public statement | The solution's theorem signature matches the original `arratia_one_prime` signature byte for byte. The full declared type is definitionally equal to the public formulation. Its type uses no project constants. |
| Paper correspondence | Lean proved both directions of the equivalence with `paperForm` and derived the manuscript statement. |
| Axioms | The audit inspected 7,422 stored project theorem declarations, including generated and private entries. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The separate `#print axioms ArratiaSubmission.main_result` check reported the same three. |
| Main theorem dependencies | The dependency trace reached 5,901 project theorem declarations across 270 modules and found all eight requested dependencies. |
| Kernel replay of selected modules | `OnePrime`, `JointLaw`, `Upper4Result` and `Lower4Result` passed in fresh environments. |
| Certificates | Regenerating in a temporary directory left all 321 files in `Arratia/` byte-identical. The proof retains the original 1,859 `decide +kernel` checks. |
| Palomar source requirements | All 348 Lean files passed the source inspection and Lean's module-header parser. The metadata and Comparator configuration passed the submission parser. |
| Comparator on the two exports | Statement comparison and the permitted-axioms check succeeded. The sandbox could not create a network namespace for the final kernel process, so the full Comparator job did not pass locally. |

Run the GitHub preflight for the exact published commit to check the full export in the registry's verifier, including the independent kernel. The local checks establish no registry status.

## Archived results for Lean 4.24.0

The audit records in `logs/` and `VerificationSummary.json` describe the [Lean 4.24.0 version](https://github.com/sheilman77/prime_factorizations_formal/tree/06c6bf92fbc2a93ceb93c21b81abf4545efcce95) and its correspondence checks. Use a fresh workflow run for a Lean 4.37.0 commit. The two additional checks have since been incorporated into `scripts/verify.py`.

- The [build log](../logs/verification.txt) and [summary](VerificationSummary.json) record the main theorem, the axiom audit and 5,893 project theorem declarations in the dependency trace across 270 modules. The build used local copies of the pinned dependencies. The command paths for Lake and Python in the log have been normalized.
- The [source inventory](../logs/module-builds.txt) gives the digest of each built project module. The [review output](../logs/review.txt) expands the principal definitions.
- The [statement audit](../logs/ArratiaStatementAudit.txt) identifies the previously verified input archive by digest. That digest refers to the original proof archive. The current distribution has its own [file manifest](../SOURCE_MANIFEST.sha256).
- The [dependency check](../logs/dependency-check.txt), [replay log](../logs/replay.txt) and [regeneration record](../logs/regeneration.txt) document the additional checks. The current dependency inventory has been regenerated for the Lean 4.37.0 port.

The [seven-page overview](arratia_lean_note.pdf) and [its TeX source](arratia_lean_note.tex) describe the formal proof. The [original manuscript](../reference/arratia_one_prime_proof_revised.tex) and its [computation archive](../reference/arratia_orientation_certificate.tar.gz) are preserved for comparison. Their [source hashes](source-provenance.json) are recorded separately. The Lean build reads neither reference file.
