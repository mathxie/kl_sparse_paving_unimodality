(* The six first-order inhomogeneous recurrences in Section 2.
   The right sides in recurrences.txt are used only for comparison.
   We compute each recurrence independently from the finite sum. *)
paper = Catch[readFormulas[FileNameJoin[{directory, "recurrences.txt"}]], "source"];
If[!AssociationQ[paper], Print[paper]; Return[False]];

v[h_,m_,d_,i_] := Binomial[h+i-1,h] Binomial[d+h-i,h+i+1] Binomial[d+m,i]/(d-i);
u1[d_,i_] := Binomial[d+1,i] Binomial[d-i,i+1]/(d-i);
omega[d_,i_] := u1[d,i] - u1[d-1,i];
delta[d_,i_] := omega[d,i+1] - omega[d,i];
w[h_,m_,d_,i_] := Simplify[FunctionExpand[
    (v[h,m,d,i+1]-v[h,m,d,i]) (m+d+2)/(2 Binomial[m+d,m] delta[d,i])]];
check["Uniform summand (2.6)", zeroQ[paper["v-def"]-v[h,m,d,i]]];

(* Lemma 2.2. The other two parameters are suppressed in each head. *)
annM = Annihilator[Sum[v[h,m,d,i],{h,0,m-1}],S[m],Inhomogeneous->True,Head->uu];
annD = Annihilator[Sum[v[h,m,d,i],{h,0,m-1}],S[d],Inhomogeneous->True,Head->uu];
annI = Annihilator[Sum[v[h,m,d,i],{h,0,m-1}],S[i],Inhomogeneous->True,Head->uu];

(* Proposition 2.5. Use the normalized summand directly. *)
annBD = Annihilator[Sum[w[h,m,d,i],{h,0,m-1}],S[d],Inhomogeneous->True,Head->bb];
annBM = Annihilator[Sum[w[h,m,d,i],{h,0,m-1}],S[m],Inhomogeneous->True,Head->bb];
annBI = Annihilator[Sum[w[h,m,d,i],{h,0,m-1}],S[i],Inhomogeneous->True,Head->bb];

(* Compare the two affine maps coefficient by coefficient. Normalize
   factorials with the same variable part using (x+1)! = (x+1) x!.
   The independent telescoping checks cover the summation endpoints. *)
shiftedFactorial[t_] := Module[{a, k, j},
  k = t /. {m->0,d->0,i->0};
  a = Expand[t-k];
  If[!IntegerQ[k], Return[$Failed]];
  factorialBase[a] If[k>=0, Times@@Table[a+j,{j,1,k}],
    1/(Times@@Table[a-j,{j,0,-k-1}])]
];
canonical[t_] := t /. Binomial[a_,b_] :> a!/(b! (a-b)!) /.
  Gamma[a_] :> (a-1)! /. Factorial[a_] :> shiftedFactorial[a];
derived = <||>;
compare[label_,key_,eq_,head_,x_,current_] := Module[
  {solutions, rhs, target, residual, pair, original},
  solutions = SolveValues[eq, head[x+1]];
  If[!MatchQ[solutions,{_}], check[label <> " unique solution",False]; Return[False]];
  rhs = FullSimplify[Collect[First[solutions],head[x],FunctionExpand]] /.
    Gamma[a_] :> (a-1)!;
  original = rhs /. head[x] -> current;
  target = paper[key];
  AssociateTo[derived,key->original];
  Print[label, "  ", key, "   HolonomicFunctions: ", ToString[original,InputForm]];
  Print["  manuscript: ", ToString[target,InputForm]];
  If[!AllTrue[{original,target},PolynomialQ[#,current] && Exponent[#,current]==1 &],
    check[label <> " affine form",False]; Return[False]];
  residual = canonical[original-target];
  pair = (Cancel[Together[Coefficient[residual,current,#]]] & /@ {1,0});
  Print["  residuals {homogeneous coefficient, inhomogeneous term} = ",pair];
  check[label <> " " <> key,pair === {0,0}]
];
compare["(2.7)", "u-shift-m",annM,uu,m,u0];
compare["(2.8)", "u-shift-d",annD,uu,d,u0];
compare["(2.9)", "u-shift-i",annI,uu,i,u0];
compare["(2.28)","b-rec-d",annBD,bb,d,b0];
compare["(2.29)","b-rec-m",annBM,bb,m,b0];
compare["(2.30)","b-rec-i",annBI,bb,i,b0];
(* Equation (4.1). Compose the package output, with simultaneous
   substitution for all three indices at each step. *)
step[label_,p_,r_,k_,z_] := Together[derived[label] /. {m->p,d->r,i->k,b0->z}];
nextZ = Fold[step[#2[[1]],#2[[2]],#2[[3]],#2[[4]],#1] &, z0, {
  {"b-rec-d",i+2,3 i+2,i}, {"b-rec-d",i+2,3 i+3,i}, {"b-rec-d",i+2,3 i+4,i},
  {"b-rec-m",i+2,3 i+5,i}, {"b-rec-i",i+3,3 i+5,i}}];
derivedZ = Factor /@ {Coefficient[nextZ,z0],nextZ /. z0->0};
printedZ = Lookup[paper,{"alpha","beta"}];
errorsZ = Together /@ (derivedZ - printedZ);
Print["(4.1)  {alpha,beta} from HolonomicFunctions: ",ToString[derivedZ,InputForm]];
Print["  manuscript: ",ToString[printedZ,InputForm]];
Print["  residuals {alpha,beta} = ",errorsZ];
check["(4.1) diagonal recurrence",Exponent[nextZ,z0] == 1 && errorsZ === {0,0}];
(* Read the Lean polynomials independently of the typeset formulas. *)
Do[With[{suffix=ToString[j],dir={"d","i","m"}[[j]]},
  check["Lean Q"<>suffix<>" and R"<>suffix,
    zeroQ[derived["b-rec-"<>dir] -
      (paper["lean-Q"<>suffix] b0 + paper["lean-R"<>suffix])]]],{j,1,3}];
check["Lean diagonalf2 and diagonalg2",
  AllTrue[derivedZ-Lookup[paper,{"diagonalf2","diagonalg2"}],zeroQ]];
Length[derived] == 6
