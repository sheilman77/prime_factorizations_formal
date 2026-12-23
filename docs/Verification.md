# Verification and provenance

The [build instructions](../README.md#build-and-verify) run [scripts/verify.py](../scripts/verify.py) with the pinned [Lean version](../lean-toolchain) and [package revisions](../lake-manifest.json). Mathlib is at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The script needs only Python’s standard library, Lean and Lake. Use an environment with network access for initial dependency setup or supply a local Lake cache.

## Check a release

From the root of an unmodified release on Linux, check file integrity with

```sh
sha256sum -c --quiet SOURCE_MANIFEST.sha256
```

The [manifest](../SOURCE_MANIFEST.sha256) covers every distributed file except itself. It describes this snapshot. Editing a file will change its digest. The build and the workflow work independently of this manifest.

For a fast source-only check, run `python3 scripts/audit_sources.py`. It compares the root imports to the module files and scans the project and three statement checks for forbidden tokens, ignoring comments and strings. It also checks that the two copies of the equivalence proof agree. The [Lean axiom audit](../tests/AxiomAudit.lean) separately inspects declarations in the compiled environment.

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

The dependency comparison covers 9 pinned revisions, 8,275 regular files and one symbolic link. Use a checkout with LF line endings and real symbolic links, such as a Linux filesystem. The comparison excludes compiled artifacts and the Lean toolchain.

### Regenerate certificates

Lean checks the integer certificates directly from the committed Lean sources. The Python generators can reproduce or audit the data in a temporary copy. The commands below use a separate environment. The recorded packaging check used Python 3.12 and NumPy 2.3.5.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-certificates.txt
.venv/bin/python scripts/reproduce.py
```

The pinned NumPy version requires Python 3.11 or later. The optional `--search` mode of `scripts/make_cheb.py` also uses SciPy. Certificate regeneration uses the existing integer coefficients and skips that search.

## Recorded results

The audit records describe the earlier verified build and the subsequent correspondence checks. The two additional checks have since been incorporated into `scripts/verify.py`.

- The [build log](../logs/verification.txt) and [summary](VerificationSummary.json) record the main theorem, the axiom audit and 5,893 project theorem declarations in the dependency trace across 270 modules. The build used local copies of the pinned dependencies. The command paths for Lake and Python in the log have been normalized.
- The [source inventory](../logs/module-builds.txt) gives the digest of each built project module. The [review output](../logs/review.txt) expands the principal definitions.
- The [statement audit](../logs/ArratiaStatementAudit.txt) identifies the previously verified input archive by digest. That digest refers to the original proof archive. The current distribution has its own [file manifest](../SOURCE_MANIFEST.sha256).
- The [dependency check](../logs/dependency-check.txt), [replay log](../logs/replay.txt) and [regeneration record](../logs/regeneration.txt) document the additional checks. The distributed dependency inventory retains the original file digests and symlink target, with machine-specific metadata removed.

The [seven-page overview](arratia_lean_note.pdf) and [its TeX source](arratia_lean_note.tex) describe the formal proof. The [original manuscript](../reference/arratia_one_prime_proof_revised.tex) and its [computation archive](../reference/arratia_orientation_certificate.tar.gz) are preserved for comparison. Their [source hashes](source-provenance.json) are recorded separately. The Lean build reads neither reference file.
