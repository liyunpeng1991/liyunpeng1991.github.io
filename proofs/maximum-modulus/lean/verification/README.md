# Verification evidence

[public-commit-report.md](public-commit-report.md) records successful verification
of source commit `c063e5f83dfa71c97871eabc8b70cf8a8c1e0bc9`:

- Clean build, 43 direct source checks, and 42 project-module kernel replays.
- Eight theorem and bridge targets, with all checks completed.
- Exported-proof comparison using the bundled checkers and Lean's default kernel.
- All 126 audited production declarations and all eight targets use only
  `propext`, `Classical.choice`, and `Quot.sound`.

The associated commands, outputs, provenance, harnesses, and comparison results
are under [published-commit/](published-commit/). The statement review was
AI-assisted. The report explains the native macOS sandbox and the scope of
kernel replay relative to pinned dependencies.

## Earlier verification

[prize-report.md](prize-report.md) records the successful audit of temporary
snapshot `8b731b51dcb0ed3d7e8c6463b6266c35d8099c85`. Its supporting records include:

- [Original project checks](evidence/original-clean-verification/).
- [Eight-target audit](audit/workflow-run-01/) and
  [complete target axioms](evidence/target-axioms-complete.txt).
- [Independent statement bridges](audit/OriginalProblem.lean),
  [expected-goal challenge](audit/ComparatorChallenge.lean), and
  [comparator configuration](audit/comparator.json).
- [Comparator output](logs/comparator-paranoid-01.log) and
  [technical review](evidence/external-check-review.md).

The challenge's private specification axiom states the expected goal; it is
excluded from the production proof and permitted solution axioms.

## Reproduction and file integrity

See the [Lean README](../README.md) for project build commands and exact pins.
The reports provide commands for the additional audit and exported-proof checks.
Large raw exports, tool binaries, and caches are omitted; export sizes, hashes,
and generation commands remain in the records.

These public evidence copies have local paths substituted and editorial notes
removed. See [EVIDENCE.md](../../EVIDENCE.md) for their scope and checksum conventions.
The current distribution is covered by [SHA256SUMS](../../SHA256SUMS) and
[PUBLICATION-MANIFEST.json](../../PUBLICATION-MANIFEST.json).
