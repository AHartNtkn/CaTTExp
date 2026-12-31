(* Extract the shared test corpus and the verified checker with diagnostics. *)
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus.
From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt.
Set Warnings "-extraction".
Extraction "kernel.ml" groups slow_groups verified_test eqty eqtm eqentry.
