(* Extract the kernel's table and side conditions to OCaml. They run the whole corpus fast, print what fails, and serve the comparison with the native checker (replay.ml). *)
From CaTTExp.Tests Require Import TestCorpus.
From CaTTExp.Tests Require Import Common.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Set Warnings "-extraction".
Extraction "kernel.ml" groups slow_groups rule_tm default_fuel side_budget_short side_b_at natural_premises_at eqty eqtm.
