(* Evaluate a checked morphism contraction at the variables of its own frame. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import MorphismTelescopeFormation OrdinaryMorphismFormation.
From CaTTExp.Derived Require Import OrdinaryContractionFrameComputation.
Import ListNotations.

Definition morphism_contraction_in_frame P sigma C p :=
  ordinary_contraction_in_frame (eMor P sigma) C p.

Theorem morphism_contraction_in_frame_typed Sigma Gamma P sigma C p :
  definitions_ok Sigma ->
  telescope_contracts Sigma Gamma (eMor P sigma) (morphism_frame P sigma) (morphism_point P sigma) ->
  derivable Sigma (j_ctx (morphism_frame P sigma ++ Gamma)) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (eMor P sigma)) C p)
    (eqT (C[^ morphism_point P sigma]) (con (ordinary_motive (eMor P sigma)) C p (morphism_point P sigma)) p)) ->
  derivable Sigma (j_tm (morphism_frame P sigma ++ Gamma) (morphism_contraction_in_frame P sigma C p) C).
Proof.
  exact (ordinary_contraction_in_frame_typed Sigma Gamma (eMor P sigma)
    (morphism_frame P sigma) (morphism_point P sigma) C p).
Qed.

Lemma instantiate_morphism_contraction_in_frame P sigma C p args :
  length args = sg_size P + sg_mor P ->
  (morphism_contraction_in_frame P sigma C p)[! args] =
  con (ordinary_motive (eMor P sigma)) C p args.
Proof. exact (instantiate_ordinary_contraction_in_frame (eMor P sigma) C p args). Qed.
