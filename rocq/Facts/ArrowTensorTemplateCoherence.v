(* Coherence for the arrow tensor at a placed slot, in every dimension. *)
From CaTTExp.Kernel Require Import Coherence Rules.
From CaTTExp.Facts Require Import ArrowFuel ArrowMoveScope ArrowTensorAmbient
  ArrowTensorArgumentsValue ArrowTensorBoundarySyntax ArrowTensorMapShape ArrowTensorRecursiveValue
  ArrowTensorTemplate ArrowTensorTemplateFree ArrowTensorTemplatePasting ArrowTensorTemplateTyping
  ArrowTensorTopCells CompositeScope CompositeTemplate CompositeTemplateChains ReflexivityTemplate
  RenamingSyntax.
Import ListNotations.

(* The unique tensor generator, with its source and target evaluations. *)

From Stdlib Require Import Arith.Wf_nat.

Definition arrow_tensor_template_cell_claim left X right Z fs :=
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let o := arrow_tensor_template_output H in
  the_cell (now (arrow_tensor_template_ctx H) (arrow_tensor_template_state H))
    (arrow_tensor_template_names H) (arrow_tensor_template_result H)
    [arrow_tensor_generator (arrow_map_left o (length left) (length right))
      (arrow_map_right o (length right)) 3 0].

Lemma tensor_hom_levels H : levels (ty_of H) = dim H.
Proof.
  destruct H as [base gap fs]. induction fs as [|[[k s] t] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; reflexivity.
  - change (levels (ty_of (with_face (Hom base gap fs) k s t)) = dim (with_face (Hom base gap fs) k s t)).
    rewrite reflexivity_type_add_face, with_face_dimension. cbn [levels]. now rewrite IH.
Qed.

Theorem arrow_tensor_template_the_cell left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  arrow_tensor_template_cell_claim left X right Z fs.
Proof.
  remember (length fs) as d eqn:width. revert left X right Z fs width.
  induction d as [d IH] using lt_wf_ind. intros left X right Z fs width directed.
  destruct d as [|d].
  - destruct fs; [apply arrow_tensor_zero_cell|discriminate].
  - unfold arrow_tensor_template_cell_claim. cbn zeta.
    set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs).
    set (K := arrow_tensor_template_local_hom H).
    set (J := arrow_tensor_template_local_slot H).
    set (o := arrow_tensor_template_output H).
    set (l := length left). set (r := length right).
    set (L := arrow_map_left o l r). set (R := arrow_map_right o r).
    set (D := now (arrow_tensor_template_ctx H) (arrow_tensor_template_state H)).
    set (ns := arrow_tensor_template_names H).
    assert (depth : dim H = S d) by exact (eq_sym width).
    assert (lookup : forall c, D c = arrow_tensor_template_look H c) by apply arrow_tensor_template_now.
    assert (main : 3 <= 3 < o) by (unfold o, arrow_tensor_template_output; lia).
    assert (previous : tensor_ambient_schema_below left X right Z fs).
    { unfold tensor_ambient_schema_below. intros left' X' right' Z' fs' less prev.
      apply (IH (length fs') ltac:(fold H in less; lia) left' X' right' Z' fs'); [reflexivity|exact prev]. }
    assert (lower : forall j x, j < dim H -> 3 <= x < o ->
      tensor_value D ns (L ++ R) o l (tensor_ambient_at_arrow left X right Z fs j x)
        [arrow_tensor_generator L R x 0]).
    { intros j x less vertex. eapply tensor_ambient_cylinders; eassumption. }
    pose proof (tensor_ambient_boundary_values left X right Z fs directed D lookup
      (dim H) 3 ltac:(fold H; lia) main lower) as packets.
    cbn zeta in packets. fold H o l r L R D ns in packets.
    set (p := term (at_end J false (Cel K (var 3)))).
    set (q := term (at_end J true (Cel K (var 3)))).
    assert (full : upto (dim H) K = K).
    { destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (_ & _ & K_dim).
      fold H K in K_dim. now rewrite <- K_dim, composite_upto_all. }
    assert (branch : tensor_ambient_cylinder_boundary left X right Z fs (dim H) 3 =
      arrow_tensor_boundary J K p q d).
    { unfold tensor_ambient_cylinder_boundary. fold H K J. rewrite !full. fold p q.
      now rewrite depth. }
    rewrite branch in packets.
    destruct (arrow_tensor_boundary J K p q d) as [s t] eqn:boundary.
    cbn zeta in packets. destruct packets as [source target].
    rewrite (tensor_actual_last_label H false) in source by lia.
    rewrite (tensor_actual_last_label H true) in target by lia.
    replace (pred (dim H)) with d in source, target by lia.
    destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (_ & _ & K_dim).
    fold H K in K_dim.
    pose proof (arrow_tensor_tens_step J K p q d ltac:(lia)) as last. rewrite boundary in last. cbn zeta in last.
    rewrite (arrow_tensor_template_result_local H) by discriminate.
    rewrite at_arrow_hom. cbn [hom_of]. fold K J p q. rewrite last, reflexivity_type_add_face.
    destruct source as [source_base source_gap _ _ source_value _].
    destruct target as [_ _ _ _ target_value _].
    rewrite source_gap.
    eapply one_cell; [now rewrite view_ty_of_base, source_base|exact source_value|exact target_value|].
    assert (source_dimension : dim (hom_of s) = dim H).
    { pose proof (tens_dimension J K p q) as dim_tens.
      rewrite last, with_face_dimension, K_dim in dim_tens. lia. }
    rewrite tensor_hom_levels, source_dimension.
    eapply composite_chain_reorder with (a := [arrow_tensor_generator L R 5 0;
        arrow_tensor_generator L R 3 (if Nat.odd (dim H) then 1 else 2)])
      (b := [arrow_tensor_generator L R 4 0;
        arrow_tensor_generator L R 3 (if Nat.odd (dim H) then 2 else 1)]).
    + assert (parity : Nat.odd (dim H) = Nat.even d) by now rewrite depth, Nat.odd_succ. now rewrite parity.
    + assert (parity : Nat.odd (dim H) = Nat.even d) by now rewrite depth, Nat.odd_succ.
      rewrite parity. apply perm_swap.
    + apply (arrow_tensor_template_top_exactly_one left X right Z fs ltac:(lia) directed D lookup).
Qed.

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
