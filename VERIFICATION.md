# Verification record, 21 December 2026

## Mathematica

Run `bash Mathematica/verify.sh` in the repository root. The run with Mathematica 14.3.0 and HolonomicFunctions 1.7.3 passed all 86 checks, including seven checks that the source files ran to completion. We also evaluated the eleven input cells of [paper.nb](Mathematica/paper.nb) in a kernel with the notebook directory supplied explicitly.

The [comparison](Mathematica/Comparison.md) gives the computed recurrence and the manuscript formula for each shift. In (2.7)–(2.9), (2.28)–(2.30) and (4.1), both the coefficient of the unshifted value and the inhomogeneous term agree identically. The checks against Lean use the definitions of the rational functions in the source files.

For a separate test we altered a coefficient in (2.7), a sign in (2.30), the diagonal coefficient $\alpha$ in (4.1) and the Lean definition of $Q_3$ in a temporary copy. The verifier detected all four changes and exited with a failure status.

## Lean

We built the project from an empty project build directory with cached dependencies. The versions and commands are in the [Lean guide](formalization/README.md). The build, the two audits and the check of the theorem statements all passed.

```text
AXIOM_AUDIT_PASS checked=1634
PROOF_ROUTE_AUDIT_PASS roots=20 distinct_project_nodes=1234 required_checks=140 forbidden_checks=52
```

The axiom audit concerns transitive dependencies. The [mathematical hypotheses](formalization/README.md#hypotheses) remain explicit in the theorem statements.

## Manuscript checks

The development checks against the manuscript with SHA-256
`f87eb4c62b91a6aa0f0c101168368731eea5a070188f65777f551b9015c43835`
passed all 19 stages, including ten source generators and 73 regression tests. The Lean files here agree byte for byte with the files checked in that run.

After further prose revisions, we checked the 19 entries in [recurrences.txt](Mathematica/recurrences.txt) against the manuscript with SHA-256
`bb8c40b092c8816fd2ad73da49e9b65e68dc772a98adcd2706f1a73720f1dd8d`.
All entries agreed. The ten source generators and all 73 regression tests passed again. Regenerating the recurrence certificates changed only the manuscript hash.

The [revised TeX file](paper/spkl.tex) now in the repository has SHA-256
`bdc6c161397cd1246a93d44f51f0697467ad00252ae4d8f157e1e2de292443ad`.
The 19 entries still agree, as checked with [Extract.wl](Mathematica/Extract.wl). The text extracted from the 25-page [PDF](paper/spkl.pdf) matches the output of a fresh XeLaTeX build. The earlier development checks above refer to the indicated snapshots and require the authors’ development files.
