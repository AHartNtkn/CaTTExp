(* Formation of the tensor, arrow rule and contraction telescope in every dimension. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointRules ArrowFuel ArrowIntervalFormation
  ArrowMapShape ArrowMoveHigher ArrowMoveTemplate ArrowMoveTemplateCoherence ArrowMoveTemplateTyping
  ArrowMoveZero ArrowTensorTemplate ArrowTensorTemplateCoherence ArrowTensorTyping CompositeScope Presupposition
  ReflexivityEquality WhiskScope.
Import ListNotations.

Theorem arrow_tensor_formation Σ Γ Xs Ys Z bs p q :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
  derivable Σ (j_ty Γ (ty_of (tens (the_I n) H p q))).
Proof.
  exact (Logic.proj1 (arrow_tensor_callbacks_from_coherence Σ arrow_tensor_template_coherent)
    Γ Xs Ys Z bs p q).
Qed.

Theorem arrow_at_arrow_typed Σ Γ Xs Ys Z bs c :
  let H := arr_hom Xs Ys Z bs in
  let value := at_arrow (the_I (length Xs)) (Cel H c) in
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ c (ty_of H)) ->
  derivable Σ (j_tm Γ (term value) (ty_of (hom_of value))).
Proof.
  exact (Logic.proj2 (arrow_tensor_callbacks_from_coherence Σ arrow_tensor_template_coherent)
    Γ Xs Ys Z bs c).
Qed.

Theorem arrow_higher_move_typed Σ Γ Xs Ys Z bs a b a' b' m k l :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let A := ty_of (arr_end n H false) in
  let B := ty_of (arr_end n H true) in
  definitions_ok Σ ->
  bs <> [] ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_ty Γ B) ->
  derivable Σ (j_tm Γ a A) ->
  derivable Σ (j_tm Γ b B) ->
  derivable Σ (j_tm Γ a' A) ->
  derivable Σ (j_tm Γ b' B) ->
  derivable Σ (j_tm Γ k (eqT A a a')) ->
  derivable Σ (j_tm Γ l (eqT B b b')) ->
  derivable Σ (j_tm Γ m (ty_of (tens (the_I n) H a b))) ->
  derivable Σ (j_tm Γ (mv n H a b a' b' m k l) (ty_of (tens (the_I n) H a' b'))).
Proof.
  intros n H A B checked.
  exact (arrow_move_higher_typed Σ Γ Xs Ys Z bs a b a' b' m k l
    checked (arrow_tensor_formation Σ)).
Qed.

Theorem arrow_move_typed Σ : arrow_moves_typed Σ.
Proof.
  intros Γ Xs Ys Z bs c p k0 q k1 n H I C A B checked formed typed source target eq0 eq1.
  destruct bs as [|face bs].
  - pose proof (arrow_at_arrow_typed Σ Γ Xs Ys Z [] c checked formed typed) as arrow.
    rewrite at_arrow_hom in arrow. cbn [hom_of] in arrow.
    pose proof (arrow_at_end_typed Σ Γ Xs Ys Z [] c false checked formed typed) as [_ left].
    pose proof (arrow_at_end_typed Σ Γ Xs Ys Z [] c true checked formed typed) as [_ right].
    pose proof (arrow_tensor_formation Σ Γ Xs Ys Z [] _ _ checked formed left right) as value.
    unfold A, B, arr_end in source, target, eq0, eq1.
    unfold H, I, n in source, target, eq0, eq1.
    rewrite !arrow_endpoint_map_shape in source, target, eq0, eq1.
    cbn [ty_of base_of faces gap_of base_ty fold_left set_gap eqT last_gap view inputs eq_] in
      source, target, eq0, eq1.
    unfold arrow_move. cbn [H arr_hom C hom_of faces map].
    apply arrow_move_zero_typed; try assumption;
      now rewrite <- arrow_tensor_map_shape.
  - set (fs := map (fun pair : tm * tm => (To, fst pair, snd pair)) (face :: bs)).
    assert (shape : H = Hom (Some (Xs ++ I_ob I :: Ys,Z)) (length Xs) fs) by reflexivity.
    assert (dir : Forall (fun row : kind * tm * tm => fst (fst row) = To) fs).
    { unfold fs. apply Forall_map, Forall_forall. intros; reflexivity. }
    assert (positive : fs <> []) by discriminate.
    assert (placement : I_at I = length Xs) by reflexivity.
    destruct (free_arrow_typed Σ Γ (type_context Σ _ _ formed)) as (_ & ends & edge).
    assert (slot : arrow_tensor_slot_typed Σ Γ I) by exact (conj (ends false) (conj (ends true) edge)).
    assert (gap : forall b, gap_of (move_end_hom I H b) = n).
    { intros b.
      assert (end_shape : move_end_hom I H b = nullary_end_hom Xs I_ Ys Z fs (Iend b))
        by exact (arrow_endpoint_nullary_shape Xs Ys Z fs b).
      rewrite end_shape. exact (Logic.proj2 (nullary_end_hom_shape Xs I_ Ys Z fs (Iend b))). }
    assert (hom : forall b, arr_end n H b = move_end_hom I H b).
    { intros b. unfold arr_end. fold I. change (set_gap n (move_end_hom I H b) = move_end_hom I H b).
      rewrite <- (gap b) at 1. now destruct (move_end_hom I H b). }
    assert (end_eq : forall b t u,
      eqT (ty_of (arr_end n H b)) t u =
      cell Eq n (ty_of (move_end_hom I H b)) t u).
    { intros b t u. rewrite hom.
      set (K := move_end_hom I H b).
      assert (depth : 0 < dim K).
      { unfold K, move_end_hom. rewrite end_hom_dimension. rewrite shape.
        destruct fs; [contradiction|apply Nat.lt_0_succ]. }
      rewrite ArrowMoveHigher.arrow_positive_eqT by exact depth.
      unfold eq_, K. now rewrite gap. }
    unfold A, B in source, target, eq0, eq1.
    rewrite !end_eq in eq0, eq1. rewrite !hom in source, target.
    assert (core : derivable Σ (j_ty (arrow_tensor_template_ctx H) (arrow_tensor_template_result H))).
    { rewrite shape.
      apply (arrow_move_core_result_formed Σ Γ Xs Ys Z fs I c checked placement dir slot);
        now rewrite <- shape. }
    unfold arrow_move. cbn [C H arr_hom hom_of faces map].
    change (derivable Σ (j_tm Γ (mv_higher I (Cel H c) p k0 q k1)
      (ty_of (tens I H p q)))).
    rewrite shape.
    apply (arrow_move_higher_from_template Σ Γ Xs Ys Z fs I c p k0 q k1 checked placement positive dir).
    + exact (arrow_move_template_coherent Σ Xs (I_ob I) Ys Z fs dir
        (eq_ind _ (fun K => derivable Σ (j_ty (arrow_tensor_template_ctx K) (arrow_tensor_template_result K))) core _ shape)).
    + now rewrite <- shape.
    + now rewrite <- shape.
    + exact slot.
    + now rewrite <- shape.
    + now rewrite <- shape.
    + now rewrite <- shape.
    + now rewrite <- shape.
Qed.

Theorem arrow_rule_formation Σ Γ Xs Ys Z bs p q r i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  derivable Σ (j_ty Γ A).
Proof.
  intros checked.
  exact (arrow_rule_formation_from_tensor Σ Γ Xs Ys Z bs p q r i A ps
    checked (arrow_tensor_formation Σ) (arrow_move_typed Σ)).
Qed.

Theorem arrow_telescope_formation Σ Γ Xs Ys Z bs p q r T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked.
  exact (arrow_telescope_formation_from_tensor Σ Γ Xs Ys Z bs p q r T δ
    checked (arrow_tensor_formation Σ) (arrow_move_typed Σ)).
Qed.
