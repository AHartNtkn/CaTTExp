(* The groups of tests, as an OCaml program. main.ml has the names of the groups *)
From CaTTExp.Tests Require Import Terms Structures OverStar NotionCases Refused.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Definition groups (_ : unit) : list (bool * (unit -> list test)) := [(true, fun _ => named tt); (true, fun _ => arrows tt); (true, fun _ => residuals tt); (true, fun _ => inverses tt); (true, fun _ => objects tt); (true, fun _ => structures tt);
  (true, fun _ => entries_over_star tt); (true, fun _ => cones tt); (true, fun _ => universes tt); (true, fun _ => morphisms_over_star tt); (true, fun _ => notions tt);
  (true, fun _ => map (fun s => J (j_side s)) accepted); (false, fun _ => map (fun s => J (j_side s)) refused)].
Definition slow_groups (_ : unit) : list (bool * (unit -> list test)) := [(true, fun _ => large tt); (true, fun _ => larger tt); (true, fun _ => arrow_morphisms tt);
  (true, fun _ => universe_morphisms tt)].
Set Warnings "-extraction".
Extraction "kernel.ml" groups slow_groups rule_tm side_b eqty eqtm.
