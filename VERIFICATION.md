# Verification record, 21 December 2026

## Mathematica

Run `bash Mathematica/verify.sh` in the repository root. The run with Mathematica 14.3.0 and HolonomicFunctions 1.7.3 passed all 86 checks, including seven checks that the source files ran to completion. We also evaluated the eleven input cells of [paper.nb](Mathematica/paper.nb) in a kernel with the notebook directory supplied explicitly.

The [comparison](Mathematica/Comparison.md) gives the computed recurrence and the manuscript formula for each shift. In (2.7)–(2.9), (2.28)–(2.30) and (4.1), both the coefficient of the unshifted value and the inhomogeneous term agree identically. The checks against Lean use the definitions of the rational functions in the source files.

For a separate test we altered a coefficient in (2.7), a sign in (2.30), the diagonal coefficient $\alpha$ in (4.1) and the Lean definition of $Q_m$ in a temporary copy. The verifier detected all four changes and exited with a failure status.

## Lean

We built the revised sources with Lake and the pinned dependencies. The [notation table](formalization/README.md#notation-in-the-manuscript) identifies the Lean definitions for Sections 2–5. The versions and commands are in the [Lean guide](formalization/README.md). The build, the two audits and the check of the theorem statements all passed.

```text
AXIOM_AUDIT_PASS checked=1642
PROOF_ROUTE_AUDIT_PASS roots=20 distinct_project_nodes=1238 required_checks=144 forbidden_checks=52
```

The axiom audit concerns transitive dependencies. The [mathematical hypotheses](formalization/README.md#hypotheses) remain explicit in the theorem statements.

## Manuscript checks

The [TeX source](paper/spkl.tex) has SHA-256
`697e489c7ba15fc9f2f6cfe9612a24e90338f9f765b14af7ac5885e9a140b16e`.
The text extracted from the 25-page [PDF](paper/spkl.pdf) agrees page for page with a fresh XeLaTeX build.

[Extract.wl](Mathematica/Extract.wl) matched all 19 entries in [recurrences.txt](Mathematica/recurrences.txt) to this source. The homogeneous and inhomogeneous coefficients in (2.22)–(2.27) carry the subscript of the variable shifted in (2.28)–(2.30). The Mathematica checks compare the six rational functions to the Lean definitions by these names.

All ten development generators reproduced their expected output and all 73 manuscript regression tests passed. These additional checks use the authors’ development files. The public Mathematica and Lean checks run independently of those generators.
