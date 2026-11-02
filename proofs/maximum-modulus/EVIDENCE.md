# Published verification records

The retained logs and reports record the completed October 2026 checks.
Local filesystem paths in these public copies have been replaced with neutral
paths under `/workspace/`; contact metadata in the source-commit record is omitted.
The reports also have editorial corrections. These copies are not byte-for-byte
original execution records. Mathematical statements, proof sources, checker
outcomes, timings, dependency pins, and recorded artifact digests are preserved.

The placeholder directories identify the original project
(`/workspace/users/researcher/project`), the earlier audit
(`/workspace/tmp/audit-history`), the published-source audit
(`/workspace/tmp/audit-public`), and the pinned workflow (`/workspace/tmp/workflow`).
The retained audit scripts and sandbox profiles are path-substituted records
of the original harness; adapt their paths and isolation settings before reuse.
Use the Lean README for the supported project build and verification commands.

Digests embedded in historical records describe the artifacts checked at that
time, before path substitution. They are not checksums of the edited copies.
`PUBLICATION-MANIFEST.json` lists the current distributed files and their digests;
`SHA256SUMS` covers those files and the manifest itself. Neither lists itself
recursively. From this directory, check the current package with:

```sh
shasum -a 256 -c SHA256SUMS
```
