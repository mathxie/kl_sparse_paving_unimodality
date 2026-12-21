# Unimodality of Kazhdan–Lusztig polynomials of sparse paving matroids

**Matthew H. Y. Xie and Zuo-Ru Zhang**

- Preprint: [arXiv:2609.40084](https://arxiv.org/abs/2609.40084) (math.CO)
- DOI: [10.48550/arXiv.2609.40084](https://doi.org/10.48550/arXiv.2609.40084)
- First submitted: 30 September 2026

## Paper

| Version | PDF | TeX |
|---|---|---|
| Revised manuscript, 21 December 2026 (25 pages) | [PDF](paper/spkl.pdf) | [TeX](paper/spkl.tex) |
| [arXiv v1](https://arxiv.org/abs/2609.40084v1), 30 September 2026 (29 pages) | [PDF](https://github.com/mathxie/kl_sparse_paving_unimodality/blob/70aecb9b2d1b8531940da7ee19873be185782bb1/paper/spkl.pdf) | [TeX](https://github.com/mathxie/kl_sparse_paving_unimodality/blob/70aecb9b2d1b8531940da7ee19873be185782bb1/paper/spkl.tex) |

To build the revised manuscript, run `latexmk -xelatex spkl.tex` in [paper/](paper/). The arXiv version uses pdfLaTeX.

## Results

For every loopless sparse paving matroid, the coefficients of its Kazhdan–Lusztig polynomial form a unimodal sequence. Strict unimodality fails for exactly five triples of the corank, rank and number of circuit-hyperplanes. The two exceptions of rank three have polynomial $1+t$. The other three have rank five and equal coefficients of $t$ and $t^2$. We also determine the modes and classify the degenerate cases of positive rank and corank.

## Reproduce the computations

This repository contains the [Mathematica notebook](Mathematica/paper.nb), [Wolfram Language source](Mathematica/paper.wl) and [Lean 4 proofs](formalization/README.md). Download the [whole repository](https://github.com/mathxie/kl_sparse_paving_unimodality/archive/refs/heads/main.zip) so that the notebook can read the accompanying formulas and Lean definitions.

| Task | Where to start |
|---|---|
| Derive six recurrences with HolonomicFunctions | [Derivation](Mathematica/Recurrences.wl) · [comparison with the manuscript](Mathematica/Comparison.md) |
| Check telescoping, sign estimates and terminal coefficients | [Mathematica guide](Mathematica/README.md) |
| Compute coefficients and modes for particular parameters | [Examples](Mathematica/Examples.wl) |
| Inspect the mathematical hypotheses | [PaperInputs](formalization/SparsePaving/PaperTheorems.lean) · [Steiner bound](formalization/SparsePaving/SteinerBound.lean) |
| Check the statements and proof dependencies | [Lean guide](formalization/README.md) · [statements](formalization/Statements.lean) |

### Mathematica

Install [Christoph Koutschan’s HolonomicFunctions](https://risc.jku.at/sw/holonomicfunctions/) in the Wolfram kernel’s search path. Open `Mathematica/paper.nb` in a fresh kernel or run the following command from the repository root.

```bash
bash Mathematica/verify.sh
```

The program derives the shifts in $m,d,i$ separately for the uniform coefficients and the normalized differences. It compares the homogeneous and inhomogeneous terms with the corresponding formulas in the manuscript. It then composes five of the shifts to recover the recurrence on the critical diagonal.

### Lean

With the pinned Lean toolchain available, run

```bash
cd formalization
lake exe cache get
bash verify.sh
```

Lean proves the coefficient results over the full parameter ranges. For matroids, the specialization to Kazhdan–Lusztig polynomials uses the explicit literature inputs in `PaperInputs`. The upper bound $A(17,4,6)\leq949$ also uses the nonexistence of a Steiner system $S(4,5,17)$. This separate input is used only in the realizability argument. Whether $A(17,4,6)\geq940$ remains open in the paper.

## Manuscript version

Equation and theorem numbers refer to the manuscript of 21 December 2026. They may differ from arXiv v1. The [formula file](Mathematica/recurrences.txt) contains the expressions needed for comparison. The [verification record](VERIFICATION.md) identifies the manuscript and the checks performed.

## Citation

```bibtex
@misc{xiezhang2026sparsepaving,
  author        = {Xie, Matthew H. Y. and Zhang, Zuo-Ru},
  title         = {Unimodality of Kazhdan--Lusztig polynomials of sparse paving matroids},
  year          = {2026},
  eprint        = {2609.40084},
  archivePrefix = {arXiv},
  primaryClass  = {math.CO},
  doi           = {10.48550/arXiv.2609.40084}
}
```
