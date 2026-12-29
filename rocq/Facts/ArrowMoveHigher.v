(* Higher arrow moves use two contractions along equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFuel ArrowRuleSubstitution ArrowRuleZero
  ArrowTelescopeContext CompositionSubstitution ConeSubstitution ContractionReflexivityTyping
  EqualityTelescopeFormation NamedTermSubstitution Presupposition ReflexivityEquality
  ReflexivityTemplate RenamingInduction RenamingSound RenamingSyntax SourceSubstitution
  SubstitutionJudgment TypedRenaming WhiskScope.
Import ListNotations.

Definition arrow_tensor_types_formed Σ :=
  forall Γ Xs Ys Z bs p q,
    let n := length Xs in
    let H := arr_hom Xs Ys Z bs in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
    derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
    derivable Σ (j_ty Γ (ty_of (tens (the_I n) H p q))).

Definition arrow_at_arrow_types_typed Σ :=
  forall Γ Xs Ys Z bs c,
    let H := arr_hom Xs Ys Z bs in
    let value := at_arrow (the_I (length Xs)) (Cel H c) in
    definitions_ok Σ ->
    derivable Σ (j_ty Γ (ty_of H)) ->
    derivable Σ (j_tm Γ c (ty_of H)) ->
    derivable Σ (j_tm Γ (term value) (ty_of (hom_of value))).

Local Definition arrow_left_equality_context g A u :=
  [cell Eq g (wk_ty 1 A) (wk 1 u) (var 0); A].

Local Definition arrow_left_equality_row Γ g A u :=
  Contraction [j_ty Γ A; j_tm Γ u A; j_side (s_gap Eq g A)]
    (arrow_left_equality_context g A u) [refl_at g A u; u] (fun C => j_side (s_cells C)).

Local Lemma arrow_left_equality_premises Σ Γ g A u :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ u A) ->
  side_holds (s_gap Eq g A) ->
  Forall (derivable Σ) (premises (arrow_left_equality_row Γ g A u)).
Proof.
  intros formed typed gap.
  assert (gap_typed : derivable Σ (j_side (s_gap Eq g A))) by
    (eapply derive; [now apply r_side|constructor]).
  now repeat constructor.
Qed.

Local Lemma arrow_left_equality_context_formed Σ Γ g A u :
  definitions_ok Σ -> derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ u A) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_ctx (arrow_left_equality_context g A u ++ Γ)).
Proof.
  intros checked formed typed gap.
  pose proof (telescope_contraction Σ Γ (ePt true g A u) (arrow_left_equality_row Γ g A u)
    eq_refl (arrow_left_equality_premises Σ Γ g A u formed typed gap)) as contracted.
  exact (Logic.proj1 (equality_telescope_formation Σ Γ true g A u _ _ checked contracted)).
Qed.

Local Lemma arrow_empty_arguments_type B : B[^ []] = B.
Proof.
  apply sub_ty_identity. intro i. unfold at_.
  rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
Qed.

Local Lemma arrow_left_equality_arguments Σ Γ g A u v c :
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm Γ v A) ->
  derivable Σ (j_tm Γ c (cell Eq g A u v)) ->
  derivable Σ (j_args Γ [c; v] (arrow_left_equality_context g A u)).
Proof.
  intros formed typed edge. unfold arrow_left_equality_context. apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_empty_iff. eapply type_context; exact formed.
    + now rewrite arrow_empty_arguments_type.
  - change (derivable Σ (j_tm Γ c
      (cell Eq g ((wk_ty (length [v]) A)[^ [v] ++ []]) ((wk (length [v]) u)[! [v]]) v))).
    rewrite reflexivity_substitute_outer, arrow_empty_arguments_type, SourceSubstitution.subst_args_cancel_wk.
    exact edge.
Qed.

Local Lemma arrow_left_equality_transport Σ Γ g A u v c C p :
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm Γ u A) ->
  derivable Σ (j_tm Γ v A) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm Γ c (cell Eq g A u v)) ->
  derivable Σ (j_ty (arrow_left_equality_context g A u ++ Γ) C) ->
  C <> star ->
  derivable Σ (j_tm Γ p (C[^ [refl_at g A u; u]])) ->
  derivable Σ (j_tm Γ (con (ePt true g A u) C p [c; v]) (C[^ [c; v]])).
Proof.
  intros formed left right gap edge motive nonstar instance.
  refine (derive Σ _ (premises (arrow_left_equality_row Γ g A u) ++
    [j_ty (arrow_left_equality_context g A u ++ Γ) C; j_side (s_cells C);
     j_tm Γ p (C[^ [refl_at g A u; u]]); j_args Γ [c; v] (arrow_left_equality_context g A u)]) _ _).
  - apply r_tm. reflexivity.
  - apply Forall_app. split; [now apply arrow_left_equality_premises|].
    assert (condition : derivable Σ (j_side (s_cells C))) by
      (eapply derive; [now apply r_side|constructor]).
    pose proof (arrow_left_equality_arguments Σ Γ g A u v c formed right edge) as args.
    now repeat constructor.
Qed.

Local Lemma arrow_positive_view H : 0 < dim H -> view (ty_of H) = H.
Proof.
  intros positive. pose proof (ReflexivityEquality.reflexivity_view_of H) as same.
  destruct (faces (view (ty_of H))) as [|f fs] eqn:shape; [|exact same].
  rewrite <- same in positive. unfold dim in positive. cbn [set_gap faces] in positive.
  rewrite shape in positive. cbn [length] in positive. lia.
Qed.

Local Lemma arrow_positive_eqT H u v : 0 < dim H -> eqT (ty_of H) u v = eq_ H u v.
Proof.
  intros positive. unfold eqT. rewrite arrow_positive_view by exact positive.
  unfold last_gap, dim in *. destruct (faces H); [cbn [length] in positive; lia|reflexivity].
Qed.

Local Lemma arrow_positive_hom_side H : 0 < dim H ->
  ty_of H <> star /\ side_holds (s_gap Eq (gap_of H) (ty_of H)).
Proof.
  intros positive. pose proof (arrow_positive_view H positive) as same.
  destruct (ty_of H) as [|Xs Z|k g B u v] eqn:shape.
  - rewrite <- same in positive. unfold dim in positive. cbn [view faces length] in positive. lia.
  - rewrite <- same in positive. unfold dim in positive. cbn [view faces length] in positive. lia.
  - split; [discriminate|]. cbn [side_holds]. split; [discriminate|].
    exact (eq_sym (f_equal gap_of same)).
Qed.

Local Lemma arrow_end_dimension n H b : dim (arr_end n H b) = dim H.
Proof. unfold arr_end. change (dim (end_hom (the_I n) b H) = dim H). apply end_hom_dimension. Qed.

Local Lemma arrow_motive_instance n H x y σ :
  base_of H <> None -> 0 < dim H -> length σ = 2 ->
  (ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) x y))[^ σ] =
  ty_of (tens (the_I n) H (x[! σ]) (y[! σ])).
Proof.
  intros based positive width.
  rewrite <- ty_of_substitution, tens_substitution by now apply ArrowRuleSubstitution.view_weakened_move_base.
  rewrite subst_the_I, <- view_substitution.
  replace 2 with (length σ) by exact width.
  pose proof (reflexivity_substitute_outer (ty_of H) σ []) as unshift.
  rewrite app_nil_r, arrow_empty_arguments_type in unshift.
  now rewrite unshift, arrow_positive_view.
Qed.

Local Lemma arrow_positive_dimension Xs Ys Z bs :
  bs <> [] -> 0 < dim (arr_hom Xs Ys Z bs).
Proof.
  intros nonempty. unfold dim, arr_hom. cbn [faces]. rewrite length_map.
  destruct bs; [contradiction|cbn [length]; lia].
Qed.

Local Lemma arrow_move_shifted_view n Xs Ys Z bs :
  bs <> [] -> view (wk_ty n (ty_of (arr_hom Xs Ys Z bs))) =
  arr_hom (wks n Xs) (wks n Ys) (wk n Z) (wkp n bs).
Proof.
  intros nonempty. unfold wk_ty.
  rewrite ren_ty_as_sub, view_substitution, arrow_positive_view by now apply arrow_positive_dimension.
  rewrite arr_hom_substitution.
  destruct (ArrowTelescopeContext.arrow_weakening_arguments n) as [inputs faces].
  now rewrite !inputs, faces, <- wk_as_sub.
Qed.

Local Lemma arrow_move_motive_formed Σ Γ Δ Xs Ys Z bs x y :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let w := length Δ in
  definitions_ok Σ ->
  arrow_tensor_types_formed Σ ->
  bs <> [] ->
  derivable Σ (j_ctx (Δ ++ Γ)) ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm (Δ ++ Γ) x (wk_ty w (ty_of (arr_end n H false)))) ->
  derivable Σ (j_tm (Δ ++ Γ) y (wk_ty w (ty_of (arr_end n H true)))) ->
  derivable Σ (j_ty (Δ ++ Γ) (ty_of (tens (the_I n) (view (wk_ty w (ty_of H))) x y))).
Proof.
  intros n H w checked tensor nonempty context formed left right.
  pose proof (derivable_renaming_aligned Σ checked _ formed Γ (Δ ++ Γ) []
    (Nat.add w) eq_refl (typed_renaming_weaken Σ Γ Δ context)) as shifted.
  change (derivable Σ (j_ty (Δ ++ Γ) (ren_ty (up_ren 0 (Nat.add w)) (ty_of H)))) in shifted.
  rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add w))) in shifted.
  change (derivable Σ (j_ty (Δ ++ Γ) (wk_ty w (ty_of H)))) in shifted.
  destruct (ArrowTelescopeContext.arrow_premise_weakened_types w Xs Ys Z bs x y)
    as (base & source & target & _).
  fold H n in base, source, target.
  rewrite base in shifted. rewrite source in left. rewrite target in right.
  unfold H at 1. rewrite arrow_move_shifted_view by exact nonempty.
  replace n with (length (wks w Xs)) by (unfold n, wks; apply length_map).
  now apply tensor.
Qed.

Local Definition arrow_endpoint_motive (finish : bool) n H w y :=
  ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H)))
    (if finish then wk 2 w else y) (if finish then y else wk 2 w)).

Local Definition arrow_endpoint_result (finish : bool) n H w y :=
  ty_of (tens (the_I n) H (if finish then w else y) (if finish then y else w)).

Local Lemma arrow_change_endpoint Σ Γ Xs Ys Z bs finish u v w p c :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let K := arr_end n H finish in
  let L := arr_end n H (negb finish) in
  definitions_ok Σ ->
  arrow_tensor_types_formed Σ ->
  bs <> [] ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of K)) ->
  derivable Σ (j_tm Γ u (ty_of K)) ->
  derivable Σ (j_tm Γ v (ty_of K)) ->
  derivable Σ (j_tm Γ w (ty_of L)) ->
  derivable Σ (j_tm Γ c (eqT (ty_of K) u v)) ->
  derivable Σ (j_tm Γ p (arrow_endpoint_result finish n H w u)) ->
  derivable Σ (j_tm Γ
    (con_eq K true u (arrow_endpoint_motive finish n H w) p v c)
    (arrow_endpoint_result finish n H w v)).
Proof.
  intros n H K L checked tensor nonempty formed formed_K u_typed v_typed w_typed equal p_typed.
  assert (positive : 0 < dim H) by now apply arrow_positive_dimension.
  assert (positive_K : 0 < dim K) by (unfold K; now rewrite arrow_end_dimension).
  destruct (arrow_positive_hom_side K positive_K) as [_ gap].
  rewrite arrow_positive_eqT in equal by exact positive_K.
  set (g := gap_of K). set (A := ty_of K).
  set (Δ := arrow_left_equality_context g A u).
  set (C := arrow_endpoint_motive finish n H w (var 1)).
  pose proof (arrow_left_equality_context_formed Σ Γ g A u checked formed_K u_typed gap) as context.
  fold Δ in context.
  pose proof (variable_derivable Σ (Δ ++ Γ) 1 A context eq_refl) as variable.
  pose proof (weaken_typed_term_aligned Σ Γ Δ w (ty_of L) checked context w_typed) as shifted_w.
  assert (motive : derivable Σ (j_ty (Δ ++ Γ) C)).
  { unfold C, arrow_endpoint_motive. destruct finish; cbn beta iota in *;
      eapply (arrow_move_motive_formed Σ Γ Δ Xs Ys Z bs); eassumption. }
  assert (instance : forall h z, C[^ [h; z]] = arrow_endpoint_result finish n H w z).
  { intros h z. unfold C, arrow_endpoint_motive, arrow_endpoint_result.
    rewrite arrow_motive_instance by (try exact positive; try discriminate; reflexivity).
    destruct finish; cbn beta iota; now rewrite SourceSubstitution.subst_args_cancel_wk. }
  assert (nonstar : C <> star).
  { unfold C, arrow_endpoint_motive.
    exact (Logic.proj1 (arrow_positive_hom_side _ ltac:(rewrite tens_dimension; lia))). }
  unfold con_eq. fold g A C.
  rewrite <- (instance c v).
  apply arrow_left_equality_transport; try assumption.
  now rewrite instance.
Qed.

Theorem arrow_move_higher_typed Σ Γ Xs Ys Z bs a b a' b' m k l :
  let n := length Xs in
  let H := arr_hom Xs Ys Z bs in
  let A := ty_of (arr_end n H false) in
  let B := ty_of (arr_end n H true) in
  definitions_ok Σ ->
  arrow_tensor_types_formed Σ ->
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
  intros n H A B checked tensor nonempty formed start finish a_typed b_typed a'_typed b'_typed
    equal_start equal_finish m_typed.
  pose proof (arrow_change_endpoint Σ Γ Xs Ys Z bs false a a' b m k checked tensor nonempty
    formed start a_typed a'_typed b_typed equal_start m_typed) as moved_start.
  pose proof (arrow_change_endpoint Σ Γ Xs Ys Z bs true b b' a' _ l checked tensor nonempty
    formed finish b_typed b'_typed a'_typed equal_finish moved_start) as moved.
  unfold mv. fold n H. destruct (faces H) eqn:depth.
  - assert (positive : 0 < dim H) by now apply arrow_positive_dimension.
    unfold dim in positive. rewrite depth in positive. cbn [length] in positive. lia.
  - exact moved.
Qed.

Theorem arrow_higher_comparison_formation Σ bs :
  bs <> [] ->
  arrow_tensor_types_formed Σ ->
  arrow_at_arrow_types_typed Σ ->
  arrow_comparison_types_formed Σ bs.
Proof.
  intros nonempty tensor at_arrow_typed Γ Xs Ys Z p q r c k0 k1 n H checked
    formed typed start finish eq_start eq_finish target.
  set (I := the_I n).
  set (a := term (at_end I false (Cel H c))).
  set (b := term (at_end I true (Cel H c))).
  set (m := term (at_arrow I (Cel H c))).
  set (T := tens I H p q).
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z bs c false checked formed typed) as [A a_typed].
  destruct (arrow_at_end_typed Σ Γ Xs Ys Z bs c true checked formed typed) as [B b_typed].
  pose proof (at_arrow_typed Γ Xs Ys Z bs c checked formed typed) as m_typed.
  rewrite at_arrow_hom in m_typed. cbn [hom_of] in m_typed. fold H I a b m in m_typed.
  pose proof (arrow_move_higher_typed Σ Γ Xs Ys Z bs a b p q m k0 k1
    checked tensor nonempty formed A B a_typed b_typed start finish eq_start eq_finish m_typed) as moved.
  assert (T_formed : derivable Σ (j_ty Γ (ty_of T))) by
    exact (tensor Γ Xs Ys Z bs p q checked formed start finish).
  assert (T_positive : 0 < dim T) by (unfold T; rewrite tens_dimension; lia).
  destruct (arrow_positive_hom_side T T_positive) as [_ gap].
  change (derivable Σ (j_ty Γ (eq_ T (mv n H a b p q m k0 k1) r))).
  unfold eq_. now apply reflexivity_cell_formation.
Qed.

Theorem arrow_comparison_formation_from_tensor Σ bs :
  arrow_tensor_types_formed Σ ->
  arrow_at_arrow_types_typed Σ ->
  arrow_comparison_types_formed Σ bs.
Proof.
  destruct bs as [|face bs]; intros tensor at_arrow_typed.
  - exact (arrow_map_comparison_formation Σ).
  - apply arrow_higher_comparison_formation; [discriminate|exact tensor|exact at_arrow_typed].
Qed.

Theorem arrow_rule_formation_from_tensor Σ Γ Xs Ys Z bs p q r i A ps :
  definitions_ok Σ ->
  arrow_tensor_types_formed Σ ->
  arrow_at_arrow_types_typed Σ ->
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  derivable Σ (j_ty Γ A).
Proof.
  intros checked tensor at_arrow_typed row premises.
  destruct (Nat.lt_ge_cases i 3) as [before|after].
  - exact (arrow_rule_formation_first_three Σ Γ Xs Ys Z bs p q r i A ps checked before row premises).
  - assert (i = 3) as ->.
    { cbn [rule_tm] in row. destruct (i <? 4) eqn:range; [|discriminate].
      apply Nat.ltb_lt in range. lia. }
    (* Project the row while keeping its tensor types folded. *)
    pose proof (f_equal (fun result => fst (match result with Some data => data | None => (ps,A) end)) row) as inputs.
    pose proof (f_equal (fun result => snd (match result with Some data => data | None => (ps,A) end)) row) as result.
    cbv beta iota zeta delta [rule_tm Nat.ltb Nat.leb fst snd] in inputs, result.
    subst ps A.
    set (H := arr_hom Xs Ys Z bs).
    set (c := arr Xs Ys Z bs p q r 0).
    set (k0 := arr Xs Ys Z bs p q r 1).
    set (k1 := arr Xs Ys Z bs p q r 2).
    pose proof (Forall_inv premises) as formed.
    pose proof (Forall_inv (Forall_inv_tail premises)) as start.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))) as finish.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))) as target.
    assert (typed : derivable Σ (j_tm Γ c (ty_of H))).
    { refine (derive Σ _ _ _ premises). apply r_tm. reflexivity. }
    assert (eq_start : derivable Σ (j_tm Γ k0 (arr_part Xs Ys Z bs p q r 1 c k0 k1))).
    { refine (derive Σ _ _ _ premises). apply r_tm. reflexivity. }
    assert (eq_finish : derivable Σ (j_tm Γ k1 (arr_part Xs Ys Z bs p q r 2 c k0 k1))).
    { refine (derive Σ _ _ _ premises). apply r_tm. reflexivity. }
    exact (arrow_comparison_formation_from_tensor Σ bs tensor at_arrow_typed Γ Xs Ys Z p q r c k0 k1
      checked formed typed start finish eq_start eq_finish target).
Qed.

Theorem arrow_telescope_formation_from_tensor Σ Γ Xs Ys Z bs p q r T δ :
  definitions_ok Σ ->
  arrow_tensor_types_formed Σ ->
  arrow_at_arrow_types_typed Σ ->
  telescope_contracts Σ Γ (eArr Xs Ys Z bs p q r) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked tensor at_arrow_typed.
  apply arrow_telescope_formation_from_comparison; [exact checked|].
  now apply arrow_comparison_formation_from_tensor.
Qed.
