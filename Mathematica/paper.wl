(* Evaluate this file in a fresh Mathematica kernel. *)
(* Version 1.7.3 may issue Abort[] at the end of initialization.
   Only loading is guarded. All six calls below must still succeed. *)
CheckAbort[Needs["RISC`HolonomicFunctions`"], Null];
If[!MemberQ[$ContextPath,"RISC`HolonomicFunctions`"] ||
    Names["RISC`HolonomicFunctions`Annihilator"] === {},
  Print["Install Christoph Koutschan's HolonomicFunctions package first."]; Return[False]];
Begin["SPKL`"];
directory = DirectoryName[ExpandFileName[$InputFileName]];
results = {};
check[name_String, result_] := (
  AppendTo[results, name -> TrueQ[result]];
  Print[If[TrueQ[result],"PASS  ","FAIL  "], name]; TrueQ[result]);
zeroQ[expr_] := TrueQ[Cancel[Together[expr]] === 0];

run[file_, number_] := Module[{before=Length[results],ok},
  ok = Check[Get[FileNameJoin[{directory,file}]],$Failed];
  check[file <> " completed",TrueQ[ok] && Length[results]-before == number]];
run["ReadFormulas.wl",0];
run["Recurrences.wl",12];
run["Sec2.wl",21];
run["Sec3.wl",17];
run["Sec4.wl",11];
run["Examples.wl",11];
run["Sec5.wl",7];
success = Length[results] == 86 && AllTrue[results,TrueQ[Last[#]]&];
Print[If[success,"PASS","FAIL"],"  ",Count[results,Rule[_,True]],"/",Length[results]," checks"];
End[];
SPKL`success
