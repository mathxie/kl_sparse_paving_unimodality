(* Section 5. Compare \tau(m,d)/Binomial[m+d,m] with the two branches
   of the upper bound for the number of circuit-hyperplanes. *)
Module[{m,k,x,y,j,t,term,ratio,odd,even,g,f,p,q,positive},
  positive[a_] := PolynomialQ[a,{x,y}] &&
    TrueQ[(a/.{x->0,y->0})>0] &&
    AllTrue[Last /@ CoefficientRules[Expand[a],{x,y}],NonNegative];
  term[j_,t_] := (t-j+m)!/((t-j)(t-j+1)(t-2j)!);
  (* j is the last possible index. Use Lemma 2.3 and the closed form
     for omega, leaving only one or two terms in the sum. *)
  ratio[d_,j_] := FullSimplify[FunctionExpand[
    Binomial[d+m,j] Total[Table[term[j,2j+t],{t,0,Simplify[d-1-2j]}]] /
    ((j+m) (j-1)! (m-1)! Binomial[d+m,m]) *
    ((d-j-1)(d-j+1)(j-1)!(j+1)!(d-2j-1)!)/(2 d!)],
    Assumptions -> m>=2 && k>=2 && Element[{m,k},Integers]];
  odd = m(k+2)/(2(k+m)(k+m+1));
  even = k m (k+2)(k^2+k m-m+1)/(2(k-1)(k+1)(k+m-1)(k+m)(k+m+1));
  check["5.1. Odd and even terminal ratios from the finite sum",
    zeroQ[ratio[2k+1,k]-odd] && zeroQ[ratio[2k,k-1]-even]];
  check["5.1. Odd rank, m <= 2k+1",
    zeroQ[odd-1/(2k+2)-(m-1)(k^2+k-m)/(2(k+1)(k+m)(k+m+1))] &&
    positive[(k^2+k-m)/.{m->2k+1}/.k->2+x]];
  check["5.1. Odd rank, m > 2k+1",
    zeroQ[odd-1/(m+1)-k(m^2-3m-2k-2)/(2(m+1)(k+m)(k+m+1))] &&
    positive[(m^2-3m-2k-2)/.m->2k+1+y/.k->2+x]];
  g[t_] := t/((t+k-1)(t+k));
  f[t_] := k(k+2) g[t]/(2(k+1));
  check["5.1. Even rank, lower estimate and successive difference",
    zeroQ[even-f[m]-2 f[m]/((k-1)(k+m+1))] &&
    zeroQ[g[m+1]-g[m]-(k-m-1)/((m+k-1)(m+k)(m+k+1))]];
  p = k^2-k-1;
  q = 2k^3-4k^2-4k+3;
  check["5.1. Even rank, endpoints for 2 <= m <= 2k",
    zeroQ[(2k+1) f[2]-1-p/(k+1)^2] &&
    zeroQ[(2k+1) f[2k]-1-q/(3(k+1)(3k-1))] &&
    positive[p/.k->3+x] && positive[q/.k->3+x]];
  check["5.1. Even rank, monotonicity of the factors for m > 2k",
    zeroQ[(m+1)f[m]-k(k+2)/(2(k+1)) m/(m+k) (m+1)/(m+k-1)] &&
    zeroQ[(m+1)/(m+1+k)-m/(m+k)-k/((m+k)(m+1+k))] &&
    zeroQ[(m+2)/(m+k)-(m+1)/(m+k-1)-(k-2)/((m+k)(m+k-1))]];
  check["1.3. Corank one and one circuit-hyperplane",
    (* d=2x gives equal degree bounds. For d=2x+1 the first is smaller. *)
    FullSimplify[{Floor[(2x-2)/2],Floor[(2x-1)/2],
      Floor[(2x+1-2)/2],Floor[(2x+1-1)/2]} == {x-1,x-1,x-1,x},
      Element[x,Integers]]]
];
True
