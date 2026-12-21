# Mathematica computations

The notation follows the paper. The uniform matroid has corank $m$ and rank $d$. The number of circuit-hyperplanes is $\lambda$. Indices start at zero.

Use a fresh kernel with [HolonomicFunctions](https://risc.jku.at/sw/holonomicfunctions/) on `$Path`. The computations were tested with Mathematica 14.3.0 and HolonomicFunctions 1.7.3. The package is distributed separately by RISC. Run [paper.nb](paper.nb) in place, or run `bash Mathematica/verify.sh` from the repository root. The script returns a nonzero status on failure. The same computations run from a Mathematica session started in the repository root.

```wl
Get["Mathematica/paper.wl"]
SPKL`coefficients[4, 5, 3]    (* {1, 105, 105} *)
SPKL`modes[4, 5, 3]           (* {1, 2} *)
SPKL`modes[4, 5, 4]           (* {1} *)
SPKL`coefficients[4, 3, 7]    (* {1} *)
```

The arguments are ordered as $(m,d,\lambda)$. The coefficient list ends at the actual degree. These routines evaluate the formula for the supplied parameters. In particular, evaluating $(6,11,940)$ does not establish that a matroid with those parameters exists.

## Deriving the recurrences

[Recurrences.wl](Recurrences.wl) starts with the summand $v_h$ of (2.5). For the normalized differences it uses the summand

$$
w_h=\frac{v_h(m,d,i+1)-v_h(m,d,i)}
{\lambda_{\max}(m,d)\,\delta(d,i)}.
$$

The commands use `Annihilator` with `Inhomogeneous -> True` for each shift. For example,

```wl
Annihilator[Sum[v[h,m,d,i],{h,0,m-1}], S[m], Inhomogeneous->True, Head->uu]
```

The actual commands run in the `SPKL` context. For each shift, the program solves for the new value, rewrites factorials by integer shifts and subtracts the manuscript expression. The two residuals must vanish identically. The six outputs are available in ``SPKL`derived`` and the manuscript expressions in ``SPKL`paper``. The five successive shifts $d,d,d,m,i$ give (4.1). See the [side-by-side comparison](Comparison.md).

[ReadFormulas.wl](ReadFormulas.wl) reads [recurrences.txt](recurrences.txt), a transcription with TeX spacing and display commands removed. It also reads the polynomials defining $Q_d,Q_m,Q_i,R_d,R_m,R_i$ and the two diagonal coefficients in the Lean sources. It accepts a restricted arithmetic grammar. From the repository root, compare the selected formulas with the [revised manuscript](../paper/spkl.tex) in a fresh kernel.

```wl
Get["Mathematica/Extract.wl"]
SPKLSource`matches["paper/spkl.tex"]
```

## Further checks

| File | Mathematical content |
|---|---|
| [Sec2.wl](Sec2.wl) | Ratios, telescoping identities, boundary terms, the alternative finite sum, the sign of the correction and the normalized recurrences |
| [Sec3.wl](Sec3.wl) | Polynomial expansions for the base cases and the induction, the two boundary polynomials, and the comparisons involving the first three coefficients |
| [Sec4.wl](Sec4.wl) | The sign of the inhomogeneous term, the interval $-3/8<z(i)<0$, and the two corank steps |
| [Examples.wl](Examples.wl) | Low ranks, four thresholds, five plateaus, Fano and Witt families, Brouwer’s 123 words, and the arithmetic of the Johnson bounds |
| [Sec5.wl](Sec5.wl) | Odd and even terminal coefficients, the endpoint inequalities and the corank-one parity test |

The symbolic checks use exact arithmetic. For the shifted polynomial estimates the code tests all coefficients and the constant term. The separate [Lean development](../formalization/README.md) proves the induction and the sign conclusions. Version 1.7.3 of HolonomicFunctions can signal an abort while loading. Only this initialization is guarded. Every subsequent computation, including all six invocations of the package, is required to succeed.
