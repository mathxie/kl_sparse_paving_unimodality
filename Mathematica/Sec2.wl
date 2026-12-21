(* Section 2. Coefficient formulas and recurrences.
   Symbolic identities are checked after cancellation on the domains in
   the paper. The literature formulas for uniform and sparse paving
   matroids are inputs. No summation package is needed. *)
Module[
  {m, d, i, h, n, j, t, p, r, k, s, fac, f, choose, v, u1, ratio,
   ell, shift, z, y, em, ed, vi, term, omega, rho, g, delta,
   lambdaMax, theta, lambda, scale, diff, u, b, hh, kd, km,
   qd, qi, qm, rd, ri, rm, transfer, transferI, co, rest, advance,
   positive, x, w, a, inc, domain, signG},

  (* f[a+s] represents (a+s)!, with the symbolic part a left as fac[a].
     Expand only the integer shift s by the factorial recurrence. In a
     binomial coefficient the inverse factorials give zero at the upper
     boundary where the lower argument exceeds the upper argument. *)
  fac[0] = 1;
  f[t_] := Module[{a, offset},
    offset = t /. {m -> 0, d -> 0, i -> 0, h -> 0};
    a = Expand[t - offset];
    fac[a] If[offset >= 0, Times @@ Table[a + s, {s, 1, offset}],
      1/(Times @@ Table[a - s, {s, 0, -offset - 1}])]
  ];
  choose[p_, k_] := f[p]/(f[k] f[p-k]);
  n = m + d;
  j = d - i;
  v[t_, p_, r_, k_] :=
    choose[t+k-1, t] choose[r+t-k, t+k+1] choose[r+p, k]/(r-k);

  (* A polynomial with nonnegative coefficients and positive constant
     term is positive for nonnegative arguments. Verify this criterion
     on the numerator and denominator of the rational functions below. *)
  positive[p_] := Module[{q = Together[p], test},
    test[a_] := PolynomialQ[a, {x, w, m}] &&
      TrueQ[(a /. {x -> 0, w -> 0, m -> 0}) > 0] &&
      AllTrue[Last /@ CoefficientRules[a, {x, w, m}], Positive];
    test[Numerator[q]] && test[Denominator[q]]
  ];
  domain = {d -> 2 x+3+w, i -> x};
  inc[p_] := positive[p /. domain] &&
    positive[((p /. d -> d+1) - p) /. domain];

  (* Lemma 2.1. Corank one, including the constant coefficient. *)
  u1[r_, k_] := choose[r+1, k] choose[r-k, k+1]/(r-k);
  ratio = (d+1-i) (d-2 i-1) (d-2 i-2)/((d-i-1) (i+1) (i+2));
  check["2. Corank one and the ratio of successive coefficients",
    zeroQ[u1[d, 0] - 1] && zeroQ[v[0, 1, d, i]/u1[d, i] - 1] &&
    zeroQ[u1[d, i+1]/u1[d, i] - ratio]];
  check["2. Corank one at the two critical ranks",
    zeroQ[(ratio /. d -> 3 i+2) - i (2 i+3)/((i+2) (2 i+1))] &&
    zeroQ[(ratio /. d -> 3 i+3) - (i+2)/(i+1)] &&
    zeroQ[(ratio /. i -> 0) - (d+1) (d-2)/2]];

  check["2. Strict increase in d and the crossing of 1 in corank one",
    AllTrue[{d+1-i, d-2 i-1, (d-2 i-2)/(d-i-1)}, inc] &&
    positive[(ratio - 1) /. {i -> 0, d -> 3+w}] &&
    positive[(1 - ratio) /. {i -> 1+x, d -> 3 (1+x)+2}] &&
    positive[(ratio - 1) /. {i -> 1+x, d -> 3 (1+x)+3}]];

  (* Lemma 2.2. UniformTelescoping.lean and UniformRecurrences.lean.
     Divide the two telescoping identities by the nonzero v_h.
     The factors z and y are Z_h/v_h and Y_h/v_h, respectively. *)
  ell[t_] := d^2 - 3 d i - d + 3 i^2 + i t + 2 i;
  shift = (n+1)/(n-i+1);
  z[t_] := shift t (t+i+1)/((d-2 i) (d-i+1));
  y[t_] := t (n-i) ell[t]/(i (i+1) (d-i-1) (d+t-i));
  rho = (h+i) (d+h-i+1)/((h+1) (h+i+2));
  check["2. Ratios for h and m",
    zeroQ[v[h+1, m, d, i]/v[h, m, d, i] - rho] &&
    zeroQ[v[h, m+1, d, i]/v[h, m, d, i] - shift]];
  check["2. Rank telescoping identity and lower endpoint",
    zeroQ[z[0]] &&
    zeroQ[v[h, m, d+1, i]/v[h, m, d, i] - shift - z[h+1] rho + z[h]]];
  check["2. Index telescoping identity and lower endpoint",
    zeroQ[y[0]] &&
    zeroQ[v[h, m, d, i+1]/v[h, m, d, i] - (i-n)/(i+1) - y[h+1] rho + y[h]]];
  co = Cancel[Together[v[h, m, d, i+1]/v[h, m, d, i]]];
  check["2. The index shift vanishes at the last coefficient",
    zeroQ[co /. d -> 2 i+1] && zeroQ[co /. d -> 2 i+2]];
  em = choose[i+m-1, m] choose[n+1, i] choose[d-i+m, i+m+1]/(d-i);
  ed = m choose[i+m-1, m] choose[n+1, i] choose[d-i+m, i+m]/
    ((d-i) (d-i+1));
  vi = m ell[m] choose[i+m-1, m] choose[n, i] choose[d-i+m, i+m+1]/
    (i (i+1) (d-i-1) (d-i));
  check["2. Upper endpoints for the three shifts of u",
    zeroQ[em/v[m, m+1, d, i] - 1] &&
    zeroQ[ed/v[m, m, d, i] - z[m]] &&
    zeroQ[vi/v[m, m, d, i] - y[m]]];

  (* Lemma 2.3. ManuscriptTerminalSum.lean. The alternative finite sum after removing binomial(n,i).
     Pascal's identity below telescopes to the initial value at d=2i+1.
     The term with h=2i is evaluated separately. *)
  term[t_] := f[t-i+m]/((i+m) f[i-1] f[m-1] (t-i) (t-i+1) f[t-2 i]);
  check["2. Fixed rank sum, initial value",
    zeroQ[v[h, m, 2 i+1, i]/choose[2 i+1+m, i] -
      choose[h+i-1, h]/(i+1)] &&
    zeroQ[choose[h+i, h] - choose[h+i-1, h-1] - choose[h+i-1, h]] &&
    zeroQ[term[2 i] - choose[m+i-1, m-1]/(i+1)]];
  check["2. Fixed rank sum, successive difference",
    zeroQ[ed/choose[n+1, i] - term[d]]];

  (* Lemma 2.4. Delta.lean, RatioCorrection.lean and Quartic.lean. *)
  omega[r_, k_] := 2 f[r]/((r-k-1) (r-k+1) f[k-1] f[k+1] f[r-2 k-1]);
  rho = (j^2-1)/(i (i+2)) (1-(i+1)/j) (1-i/(j-2));
  g[r_, k_] := (r-k-1) (r-k+1) (r-2 k-1) (r-2 k-2) -
    k (k+2) (r-k-2) (r-k);
  delta[r_, k_] := 2 f[r] g[r, k]/
    (f[k] f[k+2] f[r-2 k-1] (r-k-2) (r-k-1) (r-k) (r-k+1));
  check["2. Correction term and ratio",
    zeroQ[u1[d, i] - u1[d-1, i] - omega[d, i]] &&
    zeroQ[omega[d, i+1]/omega[d, i] - rho]];
  check["2. Correction ratio at the two critical ranks",
    zeroQ[(rho /. d -> 3 i+2) - 1 - 3/(4 i (i+2))] &&
    zeroQ[(rho /. d -> 3 i+1) - 1 + (8 i^2+3 i-2)/((i+2) (4 i^2-1))]];
  domain = {d -> 2 (x+1)+3+w, i -> x+1};
  check["2. Strict increase in d and the crossing of 1 for omega",
    AllTrue[{(j^2-1)/(i (i+2)), 1-(i+1)/j, 1-i/(j-2)}, inc] &&
    positive[(rho - 1) /. {i -> x+1, d -> 3 (x+1)+2}] &&
    positive[(1 - rho) /. {i -> x+2, d -> 3 (x+2)+1}]];
  check["2. Quartic formula for delta",
    zeroQ[omega[d, i+1] - omega[d, i] - delta[d, i]]];

  (* Proposition 2.5. NormalizedRecurrenceD, NormalizedRecurrenceI and
     NormalizedRecurrenceM. Work throughout with independent variables
     for u and its inhomogeneous terms in the elimination step. *)
  lambdaMax = 2 choose[n, m]/(n+2);
  theta = (n+2)/(2 (Max[m, d]+1));
  scale = lambdaMax delta[d, i];
  b = diff/scale;
  check["2. Sparse paving factorization and the sharp bound",
    zeroQ[diff - lambda delta[d, i] - delta[d, i] (lambdaMax b - lambda)] &&
    zeroQ[lambdaMax theta - choose[n, m]/(Max[m, d]+1)]];
  hh = m (i+2) (j-2) (j+1) (n+2) ell[m]/(4 (i+m) (i+m+1) g[d, i]);
  kd = i m (i+2) (j-2) (j-1) (n+1) (n+2)/(4 (d-2 i) (i+m) g[d, i]);
  km = i (i+2) (j-2) (j-1) (j+1) (n+1) (n+2)/(4 (i+m) (i+m+1) g[d, i]);
  check["2. Normalization of V, E_d and E_m",
    zeroQ[vi/scale - hh] &&
    zeroQ[(n-i+1)/(i+1) ed/scale - kd] &&
    zeroQ[(n-i+1)/(i+1) em/scale - km]];

  qd = (d-2 i) (j+2) (n+3) g[d, i]/((j-2) (n+1) (n-i+1) g[d+1, i]);
  qi = -(i+1) (i+3) (j-3) (n-i) g[d, i]/
    ((i+2) (d-2 i-2) (d-2 i-1) (j+1) g[d, i+1]);
  qm = (m+1) (n+3)/((n+1) (n-i+1));
  rd = (hh /. d -> d+1) - qd (hh+kd);
  ri = (hh /. i -> i+1) + (i+1)/(n-i) qi hh;
  rm = (hh /. m -> m+1) - qm (hh+km);

  (* HomogeneousSigns.lean. The sign of G(r,k) is positive
     exactly when r >= 3k+2. Only linear integer comparisons remain
     after removing the positive factors of the Q's. *)
  signG[r_, k_] := r >= 3 k+2;
  check["2. Signs of Qd, Qi and Qm",
    positive[(Cancel[qd g[d+1, i]/g[d, i]] /. domain) /. m -> m+1] &&
    positive[Cancel[-qi g[d, i+1]/g[d, i]] /.
      {d -> 2 (x+1)+5+w, i -> x+1, m -> m+1}] &&
    positive[(qm /. domain) /. m -> m+1] &&
    Resolve[ForAll[{d, i}, Equivalent[Xor[signG[d, i], signG[d+1, i]],
      d == 3 i+1]], Integers] &&
    Resolve[ForAll[{d, i}, Equivalent[Xor[signG[d, i], signG[d, i+1]],
      3 i+2 <= d <= 3 i+4]], Integers]];

  (* Eliminate u from D = -(n+1) u/(i+1) + V, and check the
     homogeneous and inhomogeneous parts of each affine map. *)
  advance[p_, k_] := (p /. k -> k+1) /. fac[t_] :> f[t];
  co = (n+2)/(n-i+1);
  transfer = co (diff-p) - (n+2)/(i+1) rest + t;
  transferI = -(n-i)/(i+2) diff - (i+1)/(i+2) p + t;
  check["2. Elimination of u in the three difference recurrences",
    zeroQ[(transfer /. diff -> -(n+1) u/(i+1)+p) -
      (-(n+2)/(i+1) (shift u+rest)+t)] &&
    zeroQ[(transferI /. diff -> -(n+1) u/(i+1)+p) -
      (-(n+1)/(i+2) ((i-n)/(i+1) u+p)+t)]];
  check["2. Rank recurrence for b",
    zeroQ[co scale/advance[scale, d] - qd] &&
    zeroQ[(transfer /. {diff -> 0, p -> vi, rest -> ed, t -> advance[vi, d]})/
      advance[scale, d] - rd]];
  check["2. Index recurrence for b",
    zeroQ[-(n-i)/(i+2) scale/advance[scale, i] - qi] &&
    zeroQ[(transferI /. {diff -> 0, p -> vi, t -> advance[vi, i]})/
      advance[scale, i] - ri]];
  check["2. Corank recurrence for b",
    zeroQ[co scale/advance[scale, m] - qm] &&
    zeroQ[(transfer /. {diff -> 0, p -> vi, rest -> em, t -> advance[vi, m]})/
      advance[scale, m] - rm]];
];
True
