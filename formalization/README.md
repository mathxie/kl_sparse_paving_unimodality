# Lean 4 formalization

The library proves the coefficient inequalities for symbolic parameters, including the induction in the corank. It uses exact rational coefficients. The definitions of the coefficient sequence, its differences and the admissible range for the number of circuit-hyperplanes are in [Basic.lean](SparsePaving/Basic.lean).

## Running the checks

The project pins Lean to `v4.31.0-rc2` and mathlib to `261b5e314a7e71cff47a151b610fa834b3e6a7ae`. From the root of the repository run

```bash
cd formalization
lake exe cache get
bash verify.sh
```

[verify.sh](verify.sh) builds the library, checks transitive axiom dependencies, checks selected paths through the proofs and prints the hypotheses and statements in [Statements.lean](Statements.lean). A Lean build requires neither Mathematica nor Python. Some files identify generators used during development. The resulting terms are included here and are checked by Lean.

## Main statements

The names below are in the namespace `SparsePaving`. In the paper $m$ denotes the corank, $d$ the rank, and $\lambda$ the number of circuit-hyperplanes. Lean uses `lam` for $\lambda$.

| Result | Declaration or file |
|---|---|
| Theorem 1.1, unimodality at every rank | [paper_unimodal](SparsePaving/PaperTheorems.lean) |
| Theorem 1.1, all five exceptions to strict unimodality | [paper_strict_iff_all_ranks](SparsePaving/AllRanks.lean) |
| Two linear and three quadratic exceptions, including existence | [paper_rank_three_plateau, paper_rank_five_plateau, all_plateau_realizable](SparsePaving/AllRanks.lean) |
| Theorem 1.2, exact mode membership, $m\geq2$ and $d\geq5$ | [paper_mode_iff](SparsePaving/PaperTheorems.lean) and [ExactModes.lean](SparsePaving/ExactModes.lean) |
| Theorem 1.3, degenerate cases of positive rank and corank | [paper_degenerate_iff](SparsePaving/PaperTheorems.lean) |
| Lemma 2.1, corank one | [paper_corank_one](SparsePaving/PaperTheorems.lean) |
| Lemma 2.2 and Proposition 2.5 | [Recurrence comparison and theorem names](../Mathematica/Comparison.md) |
| Lemma 2.3, alternative sum | [uniformCoeff_fixed_rank_factorial_sum](SparsePaving/ManuscriptTerminalSum.lean) |
| Theorem 3.8, signs of the differences | [paper_first_difference_signs](SparsePaving/PaperTheorems.lean) |
| Lemmas 4.1 and 4.2 | [CriticalNegative](SparsePaving/CriticalNegative.lean), [CriticalSandwich](SparsePaving/CriticalSandwich.lean) and [CriticalPositive](SparsePaving/CriticalPositive.lean) |
| Lemma 4.3 | [LowRanks](SparsePaving/LowRanks.lean) and [AllRanks](SparsePaving/AllRanks.lean) |
| Section 4, realizability | [Realizability](SparsePaving/Realizability.lean), [BlockExamples](SparsePaving/BlockExamples.lean) and [SteinerBound](SparsePaving/SteinerBound.lean) |
| Lemma 5.1, positivity at the last possible index | [paper_terminal_positive](SparsePaving/PaperTheorems.lean) and [ManuscriptTerminalBounds](SparsePaving/ManuscriptTerminalBounds.lean) |

The earlier `paper_strict_iff` is the high-rank step. Use `paper_strict_iff_all_ranks` for the full theorem. The parameter bound `Admissible` alone does not imply that the parameters occur for a matroid.

## Notation in the manuscript

The subscript on each recurrence coefficient specifies which argument increases by one. In particular, $Q_m$ acts on the corank and $Q_i$ acts on the coefficient index. The arguments of all six functions in Lean are `m d i`, in that order.

| Manuscript | Lean | Definitions |
|---|---|---|
| $Q_d,R_d$ in (2.28) | `recurrenceQd`, `recurrenceRd` | [Rank shift](SparsePaving/RecurrenceCoefficients.lean) |
| $Q_m,R_m$ in (2.29) | `recurrenceQm`, `recurrenceRm` | [Corank shift](SparsePaving/RecurrenceCoefficients.lean) |
| $Q_i,R_i$ in (2.30) | `recurrenceQi`, `recurrenceRi` | [Index shift](SparsePaving/IndexRecurrenceData.lean) |
| $\theta_d^-,\theta_d^+,\Lambda_i$ | `boundaryThetaMinus`, `boundaryThetaPlus`, `boundaryLambda` | [Boundary formulas](SparsePaving/ManuscriptBoundaryData.lean) |
| $\Phi_i,S_i$ | `boundaryPhi`, `boundaryS` | [Quartics in the corank](SparsePaving/ManuscriptBoundaryData.lean) |
| $\gamma,\sigma$ | `boundaryGamma`, `boundarySigma` | [Product formula for the second quartic](SparsePaving/ManuscriptNotation.lean) |
| $\nu(m,d)$ | `secondNu m d` | [First two positive indices](SparsePaving/SecondCoefficient.lean) |
| $I(i),\mu(i)$ | `criticalI i`, `criticalMu i` | [Critical interval and first corank step](SparsePaving/CriticalSandwich.lean) |
| $\tau(m,d)$ | `terminalTau m d` | [Terminal ratio](SparsePaving/ManuscriptNotation.lean) |
| $f_k(m),g(m)$ | `terminalF k m`, `terminalG k m` | [Bounds for even rank](SparsePaving/ManuscriptTerminalBounds.lean) |

The symbols `boundaryP0` through `boundaryP4` denote the five coefficients of $\Phi_i$. In Section 5, $C=\binom{m+d}{m}$. The functions `oddTauOverC m k` and `evenTauOverC m k` give $\tau(m,d)/C$ at $d=2k+1$ and $d=2k$, respectively. The theorems `terminalTau_odd` and `terminalTau_even` recover the unnormalized ratio. The even theorem writes the rank as $2k+2$ to keep the last index equal to $k$.

## Hypotheses

[PaperInputs](SparsePaving/PaperTheorems.lean) makes the following assumptions about a matroid polynomial family $K$ and a uniform polynomial family $U$.

* The uniform formula gives the constant term, the degree bound and the finite sum for the other coefficients.
* The constant coefficient of $K$ is one for loopless matroids. The degree bound is given separately through rank four.
* In corank zero, the Boolean specialization of the recursion is supplied from rank three onward. [RankBoundary.lean](SparsePaving/RankBoundary.lean) derives the value one. In ranks zero through two the constant term and degree bound suffice.
* The sparse paving correction formula holds for positive corank and rank at least two.

These are explicit inputs to the matroid theorems. The library does not derive the two literature formulas from the general Kazhdan–Lusztig recursion. Its proofs of the coefficient inequalities and the recurrences use no computer algebra output as a hypothesis.

The Johnson bound alone gives 952. With the nonexistence theorem of Östergård and Pottonen expressed as `NoSteiner4517`, [steiner_completion](SparsePaving/SteinerBound.lean) and the counting argument give 949. The theorem `fourth_exception_range_sharp` gives $940\leq\lambda\leq949$ if the fourth exception occurs. The quoted lower bound 858 is a literature value. The existence of the fourth exception is left open. A supplementary asymptotic result in the library uses an additional counting limit and plays no role in Theorems 1.1–1.3.

## Proof checks

[AxiomAudit.lean](SparsePaving/AxiomAudit.lean) allows only `propext`, `Classical.choice` and `Quot.sound` in the transitive axiom dependencies of project theorems. [ProofRouteAudit.lean](ProofRouteAudit.lean) checks that named intermediate proofs occur in the dependencies of the relevant conclusions. It also excludes superseded arguments from selected proofs. The hypotheses above are theorem parameters, so they should be read separately from the axiom audit.
