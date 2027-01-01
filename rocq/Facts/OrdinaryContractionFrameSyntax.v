(* Construct contractions over their own generic frames. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import MorphismTelescopeFormation.
Import ListNotations.

Definition ordinary_contraction_in_frame E C p :=
  let width := tel_size E in let shift := shift_variables width in
  con (ordinary_motive (sub_tel shift E)) (sub_ty (up_sub width shift) C) (sub shift p) (vs 0 width).

Definition morphism_contraction_in_frame P sigma C p :=
  ordinary_contraction_in_frame (eMor P sigma) C p.
