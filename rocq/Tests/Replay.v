(* The table of rules as an OCaml program, for replay.ml, with the functions that name terms in the export of kcheck *)
From CaTTExp.Kernel Require Export Notions.
From CaTTExp.Checker Require Export Check.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Set Warnings "-extraction".
Extraction "kernel.ml" rule_tm default_fuel side_budget_short side_b_at natural_premises_at eqty eqtm eqentry record whisk view thenm at_arrow arr_part tensor_sg resid res_sg top_sg.
