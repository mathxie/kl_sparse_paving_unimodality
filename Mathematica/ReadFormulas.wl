(* Read the mathematical content of the selected displays in Sections 2 and 4.
   Only the grammar below is accepted. No text is evaluated as WL code. *)
readFormulas[path_] := Module[
  {lines, rows, formulas = <||>, heads = <|"u" -> u0, "b" -> b0|>,
   parse, bad, name, lhs, rhs, expected, ids, head, index, value},
  bad[msg_] := Throw["Invalid formula in recurrences.txt: " <> msg, "source"];
  lines = Import[path, "Lines"];
  If[!ListQ[lines], bad["cannot open file"]];
  rows = StringSplit[#, {" ", "="}] & /@ lines;
  ids = {"v-def","u-shift-m","u-shift-d","u-shift-i","quartic-G",
    "H-compact","Kd-compact","Km-compact","Q1-compact","Q2-compact",
    "Q3-compact","R1-compact","R2-compact","R3-compact","b-rec-d","b-rec-m","b-rec-i","alpha","beta"};
  expected = {"v_h(m,d,i)","u(m+1,d,i)","u(m,d+1,i)","u(m,d,i+1)","G(d,i)",
    "H(m,d,i)","K_d(m,d,i)","K_m(m,d,i)","Q_1(m,d,i)","Q_2(m,d,i)","Q_3(m,d,i)",
    "R_1(m,d,i)","R_2(m,d,i)","R_3(m,d,i)","b(m,d+1,i)","b(m+1,d,i)","b(m,d,i+1)","\\alpha(i)","\\beta(i)"};
  If[Dimensions[rows] =!= {Length[ids],3} || rows[[All,1]] =!= ids ||
     rows[[All,2]] =!= expected, bad["check labels and left sides"]];

  parse[str_] := Module[{tokens, at = 1, peek, take, need, expr, product, atom,
      vars = <|"d"->d, "i"->i, "m"->m, "h"->h, "n"->m+d|>, answer},
    tokens = DeleteCases[StringCases[str, "\\frac" | "\\binom" | "K_d" | "K_m" |
      (("Q_"|"R_") ~~ DigitCharacter) | DigitCharacter.. | _],"*"];
    peek[] := If[at > Length[tokens], "end", tokens[[at]]];
    take[] := With[{item = peek[]}, at++; item];
    need[t_] := If[take[] =!= t, bad[name <> " expected " <> t]];
    expr[] := Module[{v = If[peek[] == "-", take[]; -1, 1] product[], sign},
      While[MemberQ[{"+","-"},peek[]],
        sign = If[take[] == "+", 1, -1]; v += sign product[]];
      v];
    product[] := Module[{v = 1, a, start = at},
      While[!MemberQ[{"+","-",")","}",",","end"},peek[]],
        a = atom[];
        If[peek[] == "^", need["^"];
          If[!StringMatchQ[peek[],DigitCharacter],bad[name <> " exponent"]];
          a = a^FromDigits[take[]]];
        v *= a];
      If[start == at, bad[name <> " empty term"]]; v];
    atom[] := Module[{tok = take[], a, b, args, indices},
      Which[
        KeyExistsQ[vars,tok], vars[tok],
        StringMatchQ[tok,DigitCharacter..], FromDigits[tok],
        MemberQ[{"(","{"},tok], a = expr[]; need[If[tok=="(",")","}"]]; a,
        MemberQ[{"\\frac","\\binom"},tok],
          a = atom[]; b = atom[]; If[tok == "\\frac", a/b, Binomial[a,b]],
        KeyExistsQ[heads,tok],
          need["("]; args = {expr[]};
          While[peek[] == ",", need[","]; AppendTo[args,expr[]]]; need[")"];
          indices = If[tok=="G",{d,i},{m,d,i}];
          If[Length[args] != Length[indices] ||
             (MemberQ[{"b","u"},tok] && args =!= indices), bad[name <> " arguments"]];
          heads[tok] /. Thread[indices -> args],
        True, bad[name <> " token " <> tok]]];
    answer = expr[]; need["end"]; answer];
  Do[
    {name,lhs,rhs} = rows[[index]];
    value = parse[rhs];
    AssociateTo[formulas,name->value];
    If[5 <= index <= 14,
      head = First[StringSplit[lhs,"("]];
      AssociateTo[heads,head->value]],
    {index,Length[rows]}];
  (* The generated Lean definitions contain ordinary polynomials
     in m,d,i and a single division for each rational function.
     Convert explicit products to implicit products in the printed grammar. *)
  Module[{sources,body,poly,frac,key,parts},
    sources = Flatten[Table[StringSplit[Import[FileNameJoin[
      {directory,"..","formalization","SparsePaving",file<>".lean"}],
      "Text",CharacterEncoding->"UTF8"],"\n\n"],
      {file,{"RecurrenceCoefficients","IndexRecurrenceData","DiagonalData"}}]];
    body[tag_] := Module[{found},
      found = Select[sources,StringStartsQ[#,"def "<>tag<>" "]&];
      If[Length[found] != 1,bad[tag]];
      StringTrim[Last[StringSplit[First[found],":="]]]];
    poly[str_] := Module[{clean = StringDelete[str,Whitespace]},
      If[!StringMatchQ[clean,RegularExpression["[0-9mdiq()+*^\\-]+"]],bad[str]];
      parse[StringReplace[clean,{"q"->"i"}]]];
    frac[tag_] := Module[{prefix = "recurrence"<>tag},
      If[StringSplit[body[prefix]] =!= {prefix<>"N","m","d","i","/",prefix<>"D","m","d","i"},
        bad[prefix]];
      poly[body[prefix<>"N"]]/poly[body[prefix<>"D"]]];
    Do[AssociateTo[formulas,("lean-"<>key)->frac[key]],
      {key,{"Q1","R1","Q2","R2","Q3","R3"}}];
    Do[parts = StringSplit[body[key],"/"];
       If[Length[parts]!=2,bad[key]];
       AssociateTo[formulas,key->(poly[First[parts]]/poly[Last[parts]])],
       {key,{"diagonalf2","diagonalg2"}}]];
  formulas
];
True
