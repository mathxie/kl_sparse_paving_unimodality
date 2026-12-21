(* Section 4. The critical line d = 3 i + 2.
   See CriticalNegative.lean, DiagonalManuscriptRecurrences.lean,
   CriticalSandwich.lean and CriticalPositive.lean in SparsePaving/. *)
Module[{m, d, i, h, r, x, y, z, g, hh, kd, km, rank, index, corank, psi,
        positive, above, ratio, steps, next, alpha, beta, u, omega, initial,
        criticalI, upper, lower, bridge, mu, theta, sharp, j, margin, tail},

  (* On a nonnegative orthant, positive constant term and nonnegative
     coefficients suffice. Apply this test separately to both polynomials
     of a fraction, orienting the denominator at the origin. *)
  positive[f_, vars_] := Module[{num, den, atZero, sign},
    {num, den} = Through[{Numerator, Denominator}[Together[f]]];
    atZero = Thread[vars -> 0];
    sign = Sign[den /. atZero];
    AllTrue[sign {num, den}, Function[p,
      PolynomialQ[p, vars] && TrueQ[(p /. atZero) > 0] &&
      AllTrue[Last /@ CoefficientRules[Expand[p], vars], TrueQ[# >= 0] &]]]
  ];
  above[f_, start_] := positive[f /. i -> x + start, {x}];

  (* The three affine maps b -> Q b + R from Section 2. *)
  g[d_, i_] := (d-i-1) (d-i+1) (d-2 i-1) (d-2 i-2) - i (i+2) (d-i-2) (d-i);
  hh[m_, d_, i_] := m (i+2) (d-i-2) (d-i+1) (m+d+2) *
    (d^2 - 3 d i - d + 3 i^2 + i m + 2 i)/(4 (i+m) (i+m+1) g[d,i]);
  kd[m_, d_, i_] := i m (i+2) (d-i-2) (d-i-1) (m+d+1) (m+d+2) /
    (4 (d-2 i) (i+m) g[d,i]);
  km[m_, d_, i_] := i (i+2) (d-i-2) (d-i-1) (d-i+1) (m+d+1) (m+d+2) /
    (4 (i+m) (i+m+1) g[d,i]);
  rank[m_, d_, i_] := With[{
    q = (d-2 i) (d-i+2) (m+d+3) g[d,i] /
        ((d-i-2) (m+d+1) (m+d-i+1) g[d+1,i])},
    {q, hh[m,d+1,i] - q (hh[m,d,i] + kd[m,d,i])}];
  index[m_, d_, i_] := With[{
    q = -(i+1) (i+3) (d-i-3) (m+d-i) g[d,i] /
        ((i+2) (d-2 i-2) (d-2 i-1) (d-i+1) g[d,i+1])},
    {q, hh[m,d,i+1] + (i+1)/(m+d-i) q hh[m,d,i]}];
  corank[m_, d_, i_] := With[{
    q = (m+1) (m+d+3)/((m+d+1) (m+d-i+1))},
    {q, hh[m+1,d,i] - q (hh[m,d,i] + km[m,d,i])}];

  (* Lemma 4.1. The induction on m gives negativity up to i+1. *)
  ratio = (d+1-i) (d-2 i-1) (d-2 i-2)/((d-i-1) (i+1) (i+2)) /. d -> 3 i+2;
  check["4. Corank one on the critical line",
    zeroQ[ratio - i (2 i+3)/((i+2) (2 i+1))] && above[1-ratio, 2]];
  psi[m_, i_] := 3 i^3 - 2 m i^2 + 6 i^2 - m^2 i - 4 m i + 3 i - m;
  check["4. Factorization of Rm using Psi",
    zeroQ[Last[corank[m,3 i+2,i]] + (i+2) (2 i+3) (m+1) (3 i+m+5) psi[m,i] /
      (3 (i+m) (i+m+1) (i+m+2) (2 i+m+3) (3 i+m+3))]];
  check["4. Propagation for 1 <= m <= i and change of sign at m = i+1",
    zeroQ[psi[m,m+r] - (4 m^2 r + 2 m^2 + 7 m r^2 + 8 m r + 2 m + 3 r^3 + 6 r^2 + 3 r)] &&
    positive[psi[x+1,x+1+r], {x,r}] &&
    positive[First[corank[x+1,3 y+8,y+2]], {x,y}] &&
    zeroQ[psi[i+1,i] + (i+1) (2 i+1)] && above[Last[corank[i+1,3 i+2,i]], 2]];

  (* The extra case m = i+2. The rank increases three times, the
     corank once, and the coefficient index once. *)
  check["4. The quartics along the five shifts are positive",
    zeroQ[g[3 i+2,i] - 3 i (i+1)] && zeroQ[g[3 i+5,i+1] - 3 (i+1) (i+2)] &&
    AllTrue[Table[g[3 i+h,i], {h,2,5}], above[#,2] &]];
  steps = {rank[i+2,3 i+2,i], rank[i+2,3 i+3,i], rank[i+2,3 i+4,i],
           corank[i+2,3 i+5,i], index[i+3,3 i+5,i]};
  next = Fold[Together[#2[[1]] #1 + #2[[2]]] &, z, steps];
  alpha = -(i+1) (i+3)^2 (2 i+5)^2 (4 i+9) /
    (3 (i+2) (2 i+1) (2 i+3) (3 i+5) (3 i+7) (4 i+5));
  beta = -(i+3)^2 (2 i+5) (28 i^2+82 i+55) /
    (6 (i+2) (2 i+1) (3 i+5) (3 i+7) (4 i+5));
  check["4. Five shifts give z(i+1) = alpha(i) z(i) + beta(i)",
    zeroQ[next - (alpha z + beta)] && above[-alpha,2]];

  (* Compute z(2) directly from the defining sum and the correction. *)
  u[m_, d_, i_] := Binomial[d+m,i]/(d-i) *
    Sum[Binomial[h+i-1,h] Binomial[d+h-i,h+i+1], {h,0,m-1}];
  omega[d_, i_] := u[1,d,i] - u[1,d-1,i];
  initial = (u[4,8,3] - u[4,8,2]) / ((2 Binomial[12,4]/14) (omega[8,3] - omega[8,2]));
  check["4. Initial value z(2) from the finite sum",
    initial == -49/135 && initial+3/8 == 13/1080 && -3/8 < initial < 0];
  criticalI = 106 i^4 + 377 i^3 + 32 i^2 - 965 i - 750;
  upper = -(i+3)^2 (2 i+5) (50 i^2+151 i+105) /
    (24 (i+2) (2 i+1) (2 i+3) (3 i+5) (3 i+7));
  lower = (4 i+9) criticalI / (24 (i+2) (2 i+1) (3 i+5) (3 i+7) (4 i+5));
  check["4. Both endpoint inequalities preserve the interval (-3/8,0)",
    zeroQ[beta - (3/8) alpha - upper] && zeroQ[beta + 3/8 - lower] &&
    zeroQ[criticalI - ((106 i^4-750) + i (377 i^2-965) + 32 i^2)] &&
    AllTrue[{106 i^4-750, 377 i^2-965, -upper, lower}, above[#,2] &]];

  (* Lemma 4.2. Pass from z(i) to the next two coranks. *)
  bridge = corank[i+2,3 i+2,i] . {z,1};
  mu = (i+3) (3 i-1) (4 i+7)/(24 (i+1) (3 i+5));
  check["4. Substituting the lower endpoint at m = i+2 yields mu(i)",
    zeroQ[bridge - (i+3) (4 i+7)/((3 i+5) (4 i+5)) (z + (3 i^2+5 i+1)/(6 (i+1)))] &&
    zeroQ[(3 i^2+5 i+1)/(6 (i+1)) - 3/8 - (3 i-1) (4 i+5)/(24 (i+1))] &&
    zeroQ[(bridge /. z -> -3/8) - mu] && above[mu,2]];
  theta = (4 i+7)/(6 (i+1));
  sharp = (4 i+7) (3 i^2-4 i-23)/(24 (i+1) (3 i+5));
  check["4. mu(i) exceeds theta at m = i+3 for i >= 4",
    zeroQ[theta - ((i+3)+(3 i+2)+2)/(2 (3 i+3))] &&
    zeroQ[mu - theta - sharp] && above[sharp,4]];
  j = 48 i^5 + 286 i^4 + 391 i^3 - 502 i^2 - 1543 i - 960;
  margin = corank[i+3,3 i+2,i] . {mu,1} - 1;
  check["4. The second corank shift gives b > 1 for every i >= 2",
    zeroQ[margin - j/(12 (i+1) (2 i+3) (2 i+5) (3 i+5))] &&
    zeroQ[j - ((48 i^5-960) + i^2 (286 i^2-502) + i (391 i^2-1543))] &&
    AllTrue[{48 i^5-960, 286 i^2-502, 391 i^2-1543, margin}, above[#,2] &]];
  tail = Total[corank[i+4+y,3 i+2,i]] - 1;
  check["4. The inequality b > 1 propagates for all m >= i+4",
    positive[tail /. i -> x+2, {x,y}]]
];
True
