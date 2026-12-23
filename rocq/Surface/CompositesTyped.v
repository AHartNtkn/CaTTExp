From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst TypingWith GraySupport DerivedWithBase Surface.Words Surface.Composites Surface.CompositeSide.
Import ListNotations.

(* The composite of two typed cells that meet is typed, in every dimension: over every
   signature of constants. Core/Words.v has it for the kernel. *)
Theorem comp_wf (sig : Signature) (scoped : forall k, scoped_ty 0 (const_ty sig k))
  (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k)) G k c d :
  wf_ctx sig gray_side G -> composable k c d -> typed_cell (wf_tm sig gray_side) G c -> typed_cell (wf_tm sig gray_side) G d -> meet k c d ->
  wf_tm sig gray_side G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  apply (comp_typed gray_side (wf_ctx sig gray_side) (wf_ty sig gray_side) (wf_tm sig gray_side) (wf_sub sig gray_side)).
  - now apply pasting_wf.
  - apply wf_arr.
  - apply wf_var.
  - intros G' D A t u s ps ty side sub. apply wf_coh; auto. now apply pasting_wf.
  - apply wf_sub_empty.
  - apply wf_sub_extend.
  - exact composite_side.
Qed.

(* A typed term has a typed boundary, so [typed_cell] asks nothing more than that the cell is typed *)
Lemma wf_boundary (sig : Signature) (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k))
  (scoped : forall k, scoped_ty 0 (const_ty sig k)) G A : wf_ty sig gray_side G A -> typed_boundary (wf_tm sig gray_side) G A.
Proof. induction A as [|B IH t u]; intros d; [exact tt|]. inversion d; subst. cbn. repeat split; auto. apply IH. eapply tm_type_wf; eauto. Qed.
Lemma wf_cell (sig : Signature) (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k))
  (scoped : forall k, scoped_ty 0 (const_ty sig k)) G c : wf_tm sig gray_side G (snd c) (fst c) -> typed_cell (wf_tm sig gray_side) G c.
Proof. intros d. split; [|exact d]. apply wf_boundary; auto. eapply tm_type_wf; eauto. Qed.
