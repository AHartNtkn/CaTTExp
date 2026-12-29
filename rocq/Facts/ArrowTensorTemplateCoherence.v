(* Coherence for the arrow tensor at a placed slot, in every dimension. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowFuel ArrowTensorTemplate ArrowTensorTemplateCell
  ArrowTensorTemplateFree ArrowTensorTemplatePasting ArrowTensorTemplateTyping RenamingSyntax.

Theorem arrow_tensor_template_coherent left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  coherent (arrow_tensor_template_ctx H) (arrow_tensor_template_result H).
Proof.
  intro directed. cbn zeta.
  set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs).
  split.
  - rewrite arrow_tensor_template_result_local by discriminate.
    intro impossible. apply (f_equal levels) in impossible.
    rewrite tensor_hom_levels, at_arrow_dimension in impossible. cbn [levels] in impossible. lia.
  - split; [now apply arrow_tensor_template_free_context|].
    split; [now apply arrow_tensor_template_result_free|].
    exists (arrow_tensor_template_state H). split.
    + now apply arrow_tensor_template_ct.
    + unfold SC. cbn [arrow_tensor_template_state kappa]. rewrite sub_ty_identity by (intro i; reflexivity).
      pose proof (arrow_tensor_template_the_cell left X right Z fs directed) as cell.
      unfold arrow_tensor_template_cell_claim in cell. cbn zeta in cell.
      eexists. exact cell.
Qed.
