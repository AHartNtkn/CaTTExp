From Corelib Require Import Extraction.
From Stdlib Require Import extraction.ExtrOcamlBasic.
From CaTTExp Require Import DagTable Pure GraySupport CattSide.

(* Keep naturals and positive identifiers in their inductive
   representations. The file reader constructs them without wrapping. *)
Definition check_reference := check_query pure gray_side.
Definition check_reference_catt := check_query pure catt_side.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "reference_checker.ml" check_reference check_reference_catt.
