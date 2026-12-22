From Corelib Require Import Extraction.
From Stdlib Require Import extraction.ExtrOcamlBasic.
From CaTTExp Require Import DagTable DagSchedule DagQueryEq DagMarks DagCatt DagGray Pure GraySupport GraySymbolicRule CattSide.
From CaTTExp Require Import DagOperations Kernel.Shared.

(* Keep naturals and positive identifiers in their inductive
   representations. The file reader constructs them without wrapping. *)
Definition check_reference := check_query pure gray_side.
Definition check_reference_catt := check_query pure catt_side.

Definition check_claims_gray := check_scheduled_gray.
Definition check_claims_catt := check_scheduled_catt.

Definition check_against_gray := check_external_gray.
Definition check_against_catt := check_external_catt.

Definition check_marks := check_marks_on_query pure.

Definition check_reference_symbolic := check_query pure symbolic_side.
Definition check_claims_symbolic := check_scheduled_symbolic.
Definition check_against_symbolic := check_external_symbolic.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "reference_checker.ml" check_reference check_reference_catt check_claims_gray check_claims_catt
  check_against_gray check_against_catt check_marks
  check_reference_symbolic check_claims_symbolic check_against_symbolic check_kernel_table check_shared shared_progress.
