# Comparison of the recurrences

The [Wolfram Language program](Recurrences.wl) computes the six shifts independently from the two finite sums. It obtains (4.1) by composing the shifts in the order $d,d,d,m,i$. The two residuals are the differences between the coefficients of the current value and the differences between the constant terms. The table and expressions below come from a run of HolonomicFunctions 1.7.3 in Mathematica 14.3.0.

| Equation | Shift | Residuals | Lean theorem |
|---|---|---|---|
| (2.7) | corank of u | `{0, 0}` | [`uniformCoeff_succ_m`](../formalization/SparsePaving/RecurrenceM.lean) |
| (2.8) | rank of u | `{0, 0}` | [`uniformCoeff_succ_d`](../formalization/SparsePaving/UniformRecurrences.lean) |
| (2.9) | index of u | `{0, 0}` | [`uniformCoeff_succ_i_full`](../formalization/SparsePaving/IndexEndpoint.lean) |
| (2.28) | rank of b | `{0, 0}` | [`normalizedDifference_succ_d`](../formalization/SparsePaving/NormalizedRecurrenceD.lean) |
| (2.29) | corank of b | `{0, 0}` | [`normalizedDifference_succ_m`](../formalization/SparsePaving/NormalizedRecurrenceM.lean) |
| (2.30) | index of b | `{0, 0}` | [`normalizedDifference_succ_i`](../formalization/SparsePaving/NormalizedRecurrenceI.lean) |
| (4.1) | diagonal z | `{0, 0}` | [`manuscript_diagonal_recurrence2`](../formalization/SparsePaving/DiagonalManuscriptRecurrences.lean) |

The uniform recurrences hold for $m\geq1$, $i\geq1$ and $d\geq2i+1$. The index recurrence includes $d=2i+1$ and $d=2i+2$, where the shifted coefficient vanishes. The normalized rank and corank recurrences require $d\geq2i+3$, and the normalized index recurrence requires $d\geq2i+5$. The diagonal calculation starts at $i=2$.

The algebraic comparisons are identities after cancellation. The endpoint and denominator arguments are in [Sec2.wl](Sec2.wl) and the linked Lean proofs. Mathematica also reads the numerators and denominators of the six normalized recurrence coefficients and the two diagonal coefficients directly from the Lean source files.

## Computed right sides

In these expressions `u0` and `b0` are the unshifted values. The last entry is the pair of coefficients of the affine map on the diagonal. The two expressions in each entry may have different factorizations.

<details>
<summary>(2.7) · corank of u</summary>

Derived expression

```wl
((1 + d + m)*u0 + (1 + d + m)!/((d - i)*(i + m)*(1 + i + m)*(-1 + d - 2*i)!*(-1 + i)!*i!*m!))/(1 + d - i
+ m)
```

Manuscript expression

```wl
((1 + d + m)*u0)/(1 + d - i + m) + (Binomial[1 + d + m, i]*Binomial[d - i + m, 1 + i + m]*Binomial[-1 + i
+ m, m])/(d - i)
```

</details>

<details>
<summary>(2.8) · rank of u</summary>

Derived expression

```wl
((1 + d + m)*u0 + (1 + d + m)!/((d - i)*(1 + d - i)*(i + m)*(d - 2*i)!*(-1 + i)!*i!*(-1 + m)!))/(1 + d -
i + m)
```

Manuscript expression

```wl
((1 + d + m)*u0)/(1 + d - i + m) + (m*Binomial[1 + d + m, i]*Binomial[d - i + m, i + m]*Binomial[-1 + i +
m, m])/((d - i)*(1 + d - i))
```

</details>

<details>
<summary>(2.9) · index of u</summary>

Derived expression

```wl
-(((d - i + m)*u0)/(1 + i)) + ((d^2 - d*(1 + 3*i) + i*(2 + 3*i + m))*(d + m)!)/((-1 + d - i)*(d - i)*(i +
m)*(1 + i + m)*(-1 + d - 2*i)!*i!*(1 + i)!*(-1 + m)!)
```

Manuscript expression

```wl
((-d + i - m)*u0)/(1 + i) + (m*(-d + d^2 + 2*i - 3*d*i + 3*i^2 + i*m)*Binomial[d + m, i]*Binomial[d - i +
m, 1 + i + m]*Binomial[-1 + i + m, m])/((-1 + d - i)*(d - i)*i*(1 + i))
```

</details>

<details>
<summary>(2.28) · rank of b</summary>

Derived expression

```wl
((2 + d - i)*(3 + d + m)*((4*b0*(d - 2*i)*((-2 + d)*(-1 + d)^2*(1 + d) + 2*(-3 + d*(2 + (5 - 3*d)*d))*i +
3*(-2 + d*(-3 + 4*d))*i^2 + 2*(1 - 5*d)*i^3 + 3*i^4))/(-2 + d - i) + ((2 + i)*m*(d^4*(i + m) +
d^3*(-5*i^2 + i*(3 - 4*m) + (1 + m)^2) + d^2*(-m + i*(-6 - 17*i + 7*i^2 + 2*(-6 + i)*m - 5*m^2)) +
i*(3*(1 + m)^2 - 3*i^3*(3 + m) - i^2*(-1 + m)*(5 + 3*m) + i*(9 + m*(11 + 4*m))) + d*(-3*i^4 - (1 + m)^2 +
i^3*(25 + 4*m) - i*(3 + 2*m*(1 + m)) + i^2*(6 + m*(16 + 7*m)))))/((i + m)*(1 + i + m))))/(4*(d^4 + d^3*(1
- 6*i) + d*i*(6 + 5*(3 - 2*i)*i) + 2*d^2*(-1 - 4*i + 6*i^2) + i*(2 + (-3 + i)*i*(1 + 3*i)))*(1 + d +
m)*(1 + d - i + m))
```

Manuscript expression

```wl
(b0*(d - 2*i)*(2 + d - i)*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d - i) - (-2 + d - i)*(d -
i)*i*(2 + i))*(3 + d + m))/((-2 + d - i)*((-1 + d - 2*i)*(d - 2*i)*(d - i)*(2 + d - i) - (-1 + d - i)*(1
+ d - i)*i*(2 + i))*(1 + d + m)*(1 + d - i + m)) + ((-1 + d - i)*(2 + d - i)*(2 + i)*m*(3 + d + m)*(-1 -
d + (1 + d)^2 + 2*i - 3*(1 + d)*i + 3*i^2 + i*m))/(4*((-1 + d - 2*i)*(d - 2*i)*(d - i)*(2 + d - i) - (-1
+ d - i)*(1 + d - i)*i*(2 + i))*(i + m)*(1 + i + m)) - ((d - 2*i)*(2 + d - i)*((-2 + d - 2*i)*(-1 + d -
2*i)*(-1 + d - i)*(1 + d - i) - (-2 + d - i)*(d - i)*i*(2 + i))*(3 + d + m)*(((-2 + d - i)*(-1 + d -
i)*i*(2 + i)*m*(1 + d + m)*(2 + d + m))/(4*(d - 2*i)*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d -
i) - (-2 + d - i)*(d - i)*i*(2 + i))*(i + m)) + ((-2 + d - i)*(1 + d - i)*(2 + i)*m*(2 + d + m)*(-d + d^2
+ 2*i - 3*d*i + 3*i^2 + i*m))/(4*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d - i) - (-2 + d -
i)*(d - i)*i*(2 + i))*(i + m)*(1 + i + m))))/((-2 + d - i)*((-1 + d - 2*i)*(d - 2*i)*(d - i)*(2 + d - i)
- (-1 + d - i)*(1 + d - i)*i*(2 + i))*(1 + d + m)*(1 + d - i + m))
```

</details>

<details>
<summary>(2.29) · corank of b</summary>

Derived expression

```wl
-1/4*((1 + m)*(3 + d + m)*(-4*b0*((-2 + d)*(-1 + d)^2*(1 + d) + 2*(-3 + d*(2 + (5 - 3*d)*d))*i + 3*(-2 +
d*(-3 + 4*d))*i^2 + 2*(1 - 5*d)*i^3 + 3*i^4)*(d - i + m)*(i + m)*(1 + i + m)*(2 + i + m) + (1 + d - i)*(2
+ i)*(2 - d + i)*(1 + d + m)*((-1 + d - 2*i)*(d - i)*(d - 2*(1 + i))*(1 + d - i + m)*(i + m) - (-1 + d -
i)*i*(1 + i)*(d - i + m)*(2 + i + m)) + (1 + d - i)*(1 + i)*(2 + i)*(2 - d + i)*m*(2 + i + m)*(d^2 - d*(1
+ 3*i) + i*(2 + 3*i + m))))/(((-2 + d)*(-1 + d)^2*(1 + d) + 2*(-3 + d*(2 + (5 - 3*d)*d))*i + 3*(-2 +
d*(-3 + 4*d))*i^2 + 2*(1 - 5*d)*i^3 + 3*i^4)*(1 + d + m)*(d - i + m)*(1 + d - i + m)*(i + m)*(1 + i +
m)*(2 + i + m))
```

Manuscript expression

```wl
(b0*(1 + m)*(3 + d + m))/((1 + d + m)*(1 + d - i + m)) + ((-2 + d - i)*(1 + d - i)*(2 + i)*(1 + m)*(3 + d
+ m)*(-d + d^2 + 2*i - 3*d*i + 3*i^2 + i*(1 + m)))/(4*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d
- i) - (-2 + d - i)*(d - i)*i*(2 + i))*(1 + i + m)*(2 + i + m)) - ((1 + m)*(3 + d + m)*(((-2 + d - i)*(-1
+ d - i)*(1 + d - i)*i*(2 + i)*(1 + d + m)*(2 + d + m))/(4*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1
+ d - i) - (-2 + d - i)*(d - i)*i*(2 + i))*(i + m)*(1 + i + m)) + ((-2 + d - i)*(1 + d - i)*(2 + i)*m*(2
+ d + m)*(-d + d^2 + 2*i - 3*d*i + 3*i^2 + i*m))/(4*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d -
i) - (-2 + d - i)*(d - i)*i*(2 + i))*(i + m)*(1 + i + m))))/((1 + d + m)*(1 + d - i + m))
```

</details>

<details>
<summary>(2.30) · index of b</summary>

Derived expression

```wl
((-3 + d - i)*(3 + i)*((-4*b0*(1 + i)*((-2 + d)*(-1 + d)^2*(1 + d) + 2*(-3 + d*(2 + (5 - 3*d)*d))*i +
3*(-2 + d*(-3 + 4*d))*i^2 + 2*(1 - 5*d)*i^3 + 3*i^4)*(d - i + m))/((1 + d - i)*(2 + i)) + (m*(2 + d +
m)*(d^5*(i + m) - d^4*(7 + 8*i)*(i + m) - d^2*(-6 + 61*i^2 + 95*i^3 + 39*i^4 + (5 + 4*i)*(4 + i*(14 +
11*i))*m + (1 + i)*(3 + 5*i)*m^2) + d*(1 + i)*(-4 + 2*i*(1 + i)*(-1 + 3*i)*(7 + 5*i) + (8 + i*(48 + i*(80
+ 37*i)))*m + (2 + i*(8 + 7*i))*m^2) + d^3*(-2 + 25*i^3 + m*(18 + m) + i^2*(42 + 26*m) + i*(14 + m*(45 +
m))) + i*(1 + i)^2*(8 - 2*m - i*(-10 + 9*i^2 + 12*i*(1 + m) + m*(16 + 3*m)))))/((i + m)*(1 + i + m)*(2 +
i + m))))/(4*(-1 + d - 2*i)*(d - 2*(1 + i))*(-9 + d^4 - 3*d^3*(3 + 2*i) - d*(2 + i)*(3 + 2*i)*(2 + 5*i) +
i^2*(18 + i*(14 + 3*i)) + d^2*(23 + 2*i*(17 + 6*i))))
```

Manuscript expression

```wl
-((b0*(-3 + d - i)*(1 + i)*(3 + i)*((-2 + d - 2*i)*(-1 + d - 2*i)*(-1 + d - i)*(1 + d - i) - (-2 + d -
i)*(d - i)*i*(2 + i))*(d - i + m))/((-2 + d - 2*i)*(-1 + d - 2*i)*(1 + d - i)*(2 + i)*(-((-3 + d - i)*(-1
+ d - i)*(1 + i)*(3 + i)) + (-2 + d - i)*(d - i)*(-2 + d - 2*(1 + i))*(-1 + d - 2*(1 + i))))) - ((-3 + d
- i)*(-2 + d - i)*(1 + i)^2*(3 + i)*m*(2 + d + m)*(-d + d^2 + 2*i - 3*d*i + 3*i^2 + i*m))/(4*(-2 + d -
2*i)*(-1 + d - 2*i)*(-((-3 + d - i)*(-1 + d - i)*(1 + i)*(3 + i)) + (-2 + d - i)*(d - i)*(-2 + d - 2*(1 +
i))*(-1 + d - 2*(1 + i)))*(i + m)*(1 + i + m)) + ((-3 + d - i)*(d - i)*(3 + i)*m*(2 + d + m)*(-d + d^2 +
2*(1 + i) - 3*d*(1 + i) + 3*(1 + i)^2 + (1 + i)*m))/(4*(-((-3 + d - i)*(-1 + d - i)*(1 + i)*(3 + i)) +
(-2 + d - i)*(d - i)*(-2 + d - 2*(1 + i))*(-1 + d - 2*(1 + i)))*(1 + i + m)*(2 + i + m))
```

</details>

<details>
<summary>(4.1) · diagonal z</summary>

Derived expression

```wl
{-1/3*((1 + i)*(3 + i)^2*(5 + 2*i)^2*(9 + 4*i))/((2 + i)*(1 + 2*i)*(3 + 2*i)*(5 + 3*i)*(7 + 3*i)*(5 +
4*i)), -1/6*((3 + i)^2*(5 + 2*i)*(55 + 82*i + 28*i^2))/((2 + i)*(1 + 2*i)*(5 + 3*i)*(7 + 3*i)*(5 + 4*i))}
```

Manuscript expression

```wl
{-1/3*((1 + i)*(3 + i)^2*(5 + 2*i)^2*(9 + 4*i))/((2 + i)*(1 + 2*i)*(3 + 2*i)*(5 + 3*i)*(7 + 3*i)*(5 +
4*i)), -1/6*((3 + i)^2*(5 + 2*i)*(55 + 82*i + 28*i^2))/((2 + i)*(1 + 2*i)*(5 + 3*i)*(7 + 3*i)*(5 + 4*i))}
```

</details>
