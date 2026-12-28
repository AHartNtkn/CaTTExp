(* The groups of tests, as an OCaml program. main.ml has the names of the groups *)
From CaTTExp.Tests Require Import Terms Structures OverStar NotionCases Refused.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Definition groups (_ : unit) : list (bool * (unit -> list test)) := [(true, fun _ => named tt); (true, fun _ => arrows tt); (true, fun _ => residuals tt); (true, fun _ => inverses tt); (true, fun _ => objects tt); (true, fun _ => structures tt);
  (true, fun _ => entries_over_star tt ++ value_maps tt); (true, fun _ => cones tt); (true, fun _ => universes tt); (true, fun _ => morphisms_over_star tt); (true, fun _ => notions tt);
  (true, fun _ => map (fun s => J (j_side s)) (accepted ++ equal_points) ++ map (fun C => J (j_natural [] nat_sg C)) natural_types ++ flat_map (wrap Cocart After) lies ++ theta_over ++ right_way ++ J (j_side (s_any (Sg First from_outside_ok))) :: cell_types_that true);
  (false, fun _ => map (fun s => J (j_side s)) refused ++ map (fun C => J (j_natural [] nat_sg C)) unnatural_types ++ map (fun es => signature_ok (Sg First es)) does_not_lie ++ theta_not_over ++ wrong_way ++ not_fibration ++ map (fun s => J (j_side s)) (parts_missing ++ other_gap ++ outside_refused ++ no_inverse) ++ wrong_inverse ++ not_moved ++ cell_types_that false)].
Definition slow_groups (_ : unit) : list (bool * (unit -> list test)) := [(true, fun _ => large tt); (true, fun _ => larger tt); (true, fun _ => arrow_morphisms tt);
  (true, fun _ => universe_morphisms tt)].
Set Warnings "-extraction".
Extraction "kernel.ml" groups slow_groups rule_tm side_b natural_ok eqty eqtm.
