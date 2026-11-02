# Maximum-modulus points: paper and Lean proof

The revised paper, *A cofinal bound for maximum-modulus points of entire functions*,
is available as [PDF v2](../../papers/maximum-modulus-points-v2.pdf) and
[LaTeX source](../../papers/maximum-modulus-points-v2.tex).
Every nonzero entire function that is not a monomial has a fixed finite bound on
its number of exact maximum-modulus points at arbitrarily large radii.
This rules out divergence along all large radii. The earlier stronger claims
about locally finite exceptional radii and sharpness are outside the verified scope.

The [Lean project](lean/README.md) contains the theorem, its proof, pinned
dependencies, and build instructions. Its 53 production source, configuration,
and build-script files are unchanged from the verified source at commit
`c063e5f83dfa71c97871eabc8b70cf8a8c1e0bc9`.

- [Verification of the published source](lean/verification/public-commit-report.md):
  the clean build, 43 source checks, 42 project-module kernel replays, eight target
  checks, and exported-proof comparison all passed.
- [Historical verification](lean/verification/prize-report.md) records the earlier
  checks of temporary snapshot `8b731b51dcb0ed3d7e8c6463b6266c35d8099c85`.
- [Evidence guide](lean/verification/README.md) explains the records and reproduction.

`maximum_modulus_points.tex` is the earlier manuscript required by
`lean/scripts/source_integrity.py`. Keep it immediately above `lean/` when running
the full verification script. Its SHA-256 is
`bc951c3ffa7d3579b2f39a0949e38db27338ac32ac050e3f5359d4452573a7b1`.

`PUBLICATION-MANIFEST.json` and `SHA256SUMS` cover the current distribution.
Historical evidence uses substituted local paths, as described in
[EVIDENCE.md](EVIDENCE.md).
