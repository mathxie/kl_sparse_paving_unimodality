(* Coefficients in ascending order, for actual matroid parameters.
   These functions evaluate formulas. They do not decide realizability. *)
uniform[m_Integer,d_Integer,i_Integer] := Which[
  i == 0, 1, i<0 || 2 i>=d || m==0, 0,
  True, Total[Table[v[h,m,d,i],{h,0,m-1}]]];
coefficients[m_Integer?NonNegative,d_Integer?NonNegative,lam_Integer?NonNegative] :=
  If[d<=2 || m==0, {1},
    With[{c = Table[
      uniform[m,d,i] - lam (uniform[1,d,i]-uniform[1,d-1,i]),
      {i,0,Floor[(d-1)/2]}]},
    Take[c,Length[c]-LengthWhile[Reverse[c],PossibleZeroQ]]]];
modes[m_,d_,lam_] := With[{c=coefficients[m,d,lam]},Flatten[Position[c,Max[c],{1}]]-1];

Module[{m,d,l,i,j,h,a,fixed,choose,t5,b5,diff,low3,low4,raw,blocks,valid,
        witt,brouwer,fano,johnson},
  (* Lemma 2.3 makes the sum length independent of m for fixed d. *)
  choose[x_,k_Integer] := Product[x-j,{j,0,k-1}]/k!;
  fixed[m_,d_,i_] := choose[m+d,i]/((i+m) (i-1)!) Total[
    Table[Product[m+j,{j,0,h-i}]/((h-i)(h-i+1)(h-2i)!),{h,2i,d-1}]];
  a[m_,d_,i_,l_] := fixed[m,d,i] - l (uniform[1,d,i]-uniform[1,d-1,i]);
  diff[m_,d_,i_] := a[m,d,i+1,l] - a[m,d,i,l];
  t5 = m(m+5)(m^2+m-18)/24;
  b5 = Product[m+j,{j,2,5}]/120;
  check["4. Rank five and the change of mode",
    zeroQ[a[m,5,1,l]-m(m+5)(m^2+9m+26)/24+4l] &&
    zeroQ[a[m,5,2,l]-m(m+1)(m+4)(m+5)/12+5l] &&
    zeroQ[diff[m,5,1]-(t5-l)] &&
    zeroQ[t5-b5-(m+5)(m-6)(m^2+5m+1)/30] &&
    Table[t5,{m,2,6}] === {-7,-6,3,25,66} && (b5/.m->6)===66];
  check["4. Ranks eight and eleven",
    zeroQ[diff[5,8,2] - (494-6l)] && zeroQ[diff[6,11,3] - (51680-55l)] &&
    Ceiling[{494/6,51680/55}]==={83,940} && AllTrue[{494/6,51680/55},!IntegerQ[#]&]];
  low3 = m(m+3)/2-2l;
  low4 = m(m+4)(m+5)/6-3l;
  check["4.3. Ranks three and four",
    zeroQ[a[m,3,1,l]-low3] && zeroQ[a[m,4,1,l]-low4] &&
    zeroQ[(low3/.l->(m+3)(m+2)/6)-(m-4)(m+3)/6] &&
    zeroQ[(low4/.l->(m+4)(m+3)(m+2)/24)-(m+4)(m^2+5m-18)/24] &&
    Resolve[ForAll[m,m>=5 \[Implies] (m-4)(m+3)>6],Reals] &&
    Resolve[ForAll[m,m>=3 \[Implies] (m+4)(m^2+5m-18)>=42],Reals] &&
    ({low3/.{m->2,l->2},low3/.{m->3,l->4},low3/.{m->4,l->7},low4/.{m->2,l->3}}
     === {1,1,0,5})];
  check["1.1. All five exceptional polynomials from the original sum",
    (coefficients@@@{{2,3,2},{3,3,4},{4,5,3},{5,5,25},{6,5,66}}) ===
      {{1,1},{1,1},{1,105,105},{1,100,100},{1,55,55}}];
  check["1.2. The two sides of the four thresholds as numerical parameters",
    (modes@@@{{4,5,3},{4,5,4},{5,5,25},{5,5,26},{5,8,82},{5,8,83},
      {6,11,939},{6,11,940}}) === {{1,2},{1},{1,2},{1},{3},{2},{4},{3}}];
  check["1.3. Actual degree in the Fano and corank-one examples",
    coefficients[4,3,7]==={1} && coefficients[1,3,1]==={1} &&
    coefficients[1,7,1]===coefficients[1,6,0]];

  (* Use exactly the same block families as Lean, without evaluating source code. *)
  raw = Import[FileNameJoin[{directory,"..","formalization","SparsePaving","BlockExamples.lean"}],"Text"];
  blocks[name_] := FromDigits[#,16]& /@ StringCases[
    First[StringSplit[Last[StringSplit[raw,"private def "<>name<>" : List ℕ :="]],"]"]],
    "0x" ~~ s:HexadecimalCharacter.. :> s];
  valid[words_,n_,w_,size_] := Length[words]===size && DuplicateFreeQ[words] &&
    AllTrue[words,0<=#<2^n && DigitCount[#,2,1]==w &] &&
    AllTrue[Subsets[words,{2}],DigitCount[BitXor@@#,2,1]>=4 &];
  fano = Union[Flatten[Table[2^(i-1)+2^(j-1)+2^(BitXor[i,j]-1),{i,1,6},{j,i+1,7}]]];
  witt = blocks["wittBlocks"]; brouwer = blocks["brouwerBlocks"];
  check["4. Fano subfamilies",valid[fano,7,3,7] &&
    valid[Select[fano,#<2^6&],6,3,4] && valid[Select[fano,#<2^5&],5,3,2]];
  check["4. Witt design and subfamilies",valid[witt,11,5,66] &&
    valid[Select[witt,#<2^10&],10,5,36] && valid[Select[witt,#<2^9&],9,5,18]];
  check["4. Brouwer words and complements",valid[brouwer,13,5,123] &&
    valid[2^13-1-brouwer,13,8,123]];
  johnson[n_,2] := Floor[n/2];
  johnson[n_,w_] := Floor[n johnson[n-1,w-1]/w];
  check["4. Johnson bounds", {johnson[9,4],johnson[10,5],johnson[16,5],johnson[17,6]}
    === {18,36,336,952}];
  (* The exclusion of equality uses the nonexistence of S(4,5,17).
     See SteinerBound.lean for the completion argument under this hypothesis. *)
  check["4. Arithmetic in the Steiner completion and final bound",
    336 Binomial[5,3] == 6 Binomial[16,3] && 13 - 6*2 == 1 && Floor[17*335/6] == 949]
];
True
