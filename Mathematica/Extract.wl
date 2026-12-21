(* Optional source check for a copy of the matching spkl.tex.
   No input file is modified. Use in a fresh kernel, or pass an explicit path. *)
Begin["SPKLSource`"];
directory = DirectoryName[ExpandFileName[$InputFileName]];
extract[path_String] := Module[{tex, display, clean, ids, diagonal, rows},
  tex = Import[path,"Text",CharacterEncoding->"UTF8"];
  If[!StringQ[tex],Return[$Failed]];
  clean[x_String] := StringReplace[
    StringReplace[StringDelete[x,Whitespace],
      {"\\begin{aligned}"->"", "\\end{aligned}"->"", "\\\\[-2pt]"->"",
       "\\\\"->"", "\\notag"->"", "&"->"", "\\quad"->"", "\\qquad"->"",
       "\\,"->"", "\\times"->"", "\\bigl"->"", "\\bigr"->""}],
    {"={}"->"=", (","|".")~~EndOfString->""}];
  display[tag_] := Module[{parts, a, b, eq},
    parts = StringSplit[tex,"\\label{eq:"<>tag<>"}"];
    If[Length[parts] != 2,Throw[tag,"missing"]];
    {a,b} = parts;
    eq = If[StringEndsQ[a,"\\begin{equation}"],
      First[StringSplit[b,"\\end{equation}"]],
      Last[StringSplit[a, "\\begin{align}" |
        ("\\label{eq:" ~~ Shortest[Except["}"]..] ~~ "}\\\\")]]];
    tag<>" "<>clean[eq]];
  ids = {"v-def","u-shift-m","u-shift-d","u-shift-i","quartic-G",
    "H-compact","Kd-compact","Km-compact","Q1-compact","Q2-compact",
    "Q3-compact","R1-compact","R2-compact","R3-compact","b-rec-d","b-rec-m","b-rec-i"};
  rows = display /@ ids;
  diagonal = Last[StringSplit[tex,"\\label{eq:diagonal-affine}"]];
  diagonal = First[StringSplit[StringSplit[diagonal,"\\begin{align*}"][[2]],"\\end{align*}"]];
  Join[rows, MapThread[#1<>" "<>clean[#2]&,{{"alpha","beta"},StringSplit[diagonal,"\\\\"]}]]
];
matches[path_String] := Catch[extract[path],"missing"] ===
  Import[FileNameJoin[{directory,"recurrences.txt"}],"Lines"];
End[];
True
