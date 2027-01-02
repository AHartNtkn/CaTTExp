(* Transport dependent inverse fields together along a restricting-map equality. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveDelta ContractionReflexivityTyping
  EqualityPointElimination EqualityPointPairs EqualityPathTransport EqualityTelescopeFormation Presupposition ReflexivityEquality ReflexivityTemplate RenamingSound
  RenamingSyntax ResultTypeFormation RestrictedGroupoidObservation RestrictedGroupoidTransport SourceSubstitution
  TypedRenaming VerticalGroupoidDatum.
Import ListNotations.

Local Definition inverse_motive g k X W := wk_ty 1 (restricted_groupoid_inverse_motive g k X W).
Local Definition comparison_motive g k X W :=
  snd (restricted_groupoid_datum g k (wk 3 X) (wk 3 W) (var 2)) (var 0).

Definition restricted_groupoid_transport_pair left g k X W u v h e r :=
  equality_point_pair left 1 (maps [W] (cell_object g (S k) X)) u
    (inverse_motive g k X W) e (comparison_motive g k X W) r g v h.

Local Lemma inverse_motive_instance g k X W h v :
  g <= 1 ->
  (inverse_motive g k X W)[^ [h;v]] = fst (restricted_groupoid_datum g k X W v).
Proof.
  intro gap. unfold inverse_motive.
  change ((wk_ty (length [h]) (restricted_groupoid_inverse_motive g k X W))[^ [h]++[v]] =
    fst (restricted_groupoid_datum g k X W v)).
  rewrite reflexivity_substitute_outer.
  now apply RestrictedGroupoidTransport.restricted_groupoid_inverse_instance.
Qed.

Local Lemma comparison_motive_instance g k X W e h v :
  g <= 1 ->
  (comparison_motive g k X W)[^ [e;h;v]] = snd (restricted_groupoid_datum g k X W v) e.
Proof.
  intro gap. unfold comparison_motive.
  rewrite (Logic.proj2 (restricted_groupoid_datum_substitution
    (at_ [e;h;v]) g k (wk 3 X) (wk 3 W) (var 2) (var 0) gap)).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma inverse_motive_open g k X W :
  g <= 1 ->
  inverse_motive g k X W =
  fst (restricted_groupoid_datum g k (wk 2 X) (wk 2 W) (var 1)).
Proof.
  intro gap. unfold inverse_motive,restricted_groupoid_inverse_motive,wk_ty.
  rewrite ren_ty_as_sub.
  rewrite (Logic.proj1 (restricted_groupoid_datum_substitution
    (fun i => var (1+i)) g k (wk 1 X) (wk 1 W) (var 0) (var 0) gap)).
  rewrite <- !wk_as_sub. now rewrite !wk_add.
Qed.

Local Lemma restricted_groupoid_three_step_type g k X W :
  g <= 1 ->
  wk_ty 1 (inverse_motive g k X W) =
    fst (restricted_groupoid_datum g k (wk 3 X) (wk 3 W) (var 2)).
Proof.
  intro gap. rewrite inverse_motive_open by exact gap.
  unfold wk_ty. rewrite ren_ty_as_sub.
  rewrite (Logic.proj1 (restricted_groupoid_datum_substitution
    (fun i => var (1+i)) g k (wk 2 X) (wk 2 W) (var 1) (var 0) gap)).
  rewrite <- !wk_as_sub. now rewrite !wk_add.
Qed.

Local Lemma restriction_map_weaken g k X W n :
  wk_ty n (maps [W] (cell_object g (S k) X)) =
  maps [wk n W] (cell_object g (S k) (wk n X)).
Proof.
  change (maps [wk n W] (wk n (cell_object g (S k) X)) =
    maps [wk n W] (cell_object g (S k) (wk n X))).
  rewrite !wk_as_sub, AbsolutePositiveDelta.absolute_cell_object_substitution. reflexivity.
Qed.

Local Lemma inverse_motive_equality g k X W q x y :
  let C := fst (restricted_groupoid_datum g k X W q) in
  eqT C x y = cell Eq g C x y.
Proof.
  cbv zeta. unfold restricted_groupoid_datum. cbn [fst]. unfold inverse1,eq_.
  set (H := hom_of (restricted_evaluation g k X W q)).
  set (j := dim H-1).
  set (E := set_gap g (upto j H)).
  rewrite <- (reflexivity_type_add_face E Eq (src H j) (tgt H j)).
  set (K := with_face E Eq (src H j) (tgt H j)).
  assert (positive : 0 < dim K).
  { unfold K,dim. cbn [with_face faces]. rewrite length_app. cbn [length]. lia. }
  assert (top : last_gap K = K).
  { unfold last_gap,dim in *. destruct (faces K); [cbn [length] in positive; lia|reflexivity]. }
  unfold eqT. now rewrite positive_view_ty_of,top by exact positive.
Qed.

Theorem restricted_groupoid_transport_pair_typed Sigma Gamma (left : bool) g k X W u v h e r :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma W star) ->
  let A := maps [W] (cell_object g (S k) X) in
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq 1 A u v else cell Eq 1 A v u)) ->
  derivable Sigma (j_tm Gamma e (fst (restricted_groupoid_datum g k X W u))) ->
  derivable Sigma (j_tm Gamma r (snd (restricted_groupoid_datum g k X W u) e)) ->
  let '(f,s) := restricted_groupoid_transport_pair left g k X W u v h e r in
  derivable Sigma (j_tm Gamma f (fst (restricted_groupoid_datum g k X W v))) /\
  derivable Sigma (j_tm Gamma s (snd (restricted_groupoid_datum g k X W v) f)).
Proof.
  intros checked gap Xt Wt A ut vt ht et rt.
  set (F := [eq_point_type left 1 A u;A]).
  set (M := inverse_motive g k X W).
  set (R := comparison_motive g k X W).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  assert (map_gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. unfold A. split; [discriminate|exact (Nat.le_refl 1)]. }
  pose proof (equality_point_type_formed Sigma Gamma left 1 A u checked At map_gap ut) as path.
  pose proof (reflexivity_context_extend _ _ _ path) as frame.
  fold F in frame.
  assert (var1 : derivable Sigma (j_tm (F++Gamma) (var 1) (wk_ty 2 A))).
  { exact (variable_derivable Sigma (F++Gamma) 1 A frame eq_refl). }
  assert (map1 : derivable Sigma (j_tm (F++Gamma) (var 1)
    (maps [wk 2 W] (cell_object g (S k) (wk 2 X))))).
  { unfold A in var1. now rewrite restriction_map_weaken in var1. }
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Xt) as X2.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame Wt) as W2.
  change (length F) with 2 in X2,W2.
  assert (Mt : derivable Sigma (j_ty (F++Gamma) M)).
  { unfold M. rewrite inverse_motive_open by exact gap.
    exact (restricted_groupoid_inverse_formed Sigma (F++Gamma) g k (wk 2 X) (wk 2 W)
      (var 1) checked gap X2 W2 map1). }
  pose proof (reflexivity_context_extend _ _ _ Mt) as local_frame.
  assert (map2 : derivable Sigma (j_tm (M :: F++Gamma) (var 2)
    (maps [wk 3 W] (cell_object g (S k) (wk 3 X))))).
  { pose proof (variable_derivable Sigma (M::F++Gamma) 2 A local_frame eq_refl) as bound.
    change (derivable Sigma (j_tm (M::F++Gamma) (var 2) (wk_ty 3 A))) in bound.
    unfold A in bound. now rewrite restriction_map_weaken in bound. }
  pose proof (weaken_typed_term_aligned Sigma Gamma (M::F) _ _ checked local_frame Xt) as X3.
  pose proof (weaken_typed_term_aligned Sigma Gamma (M::F) _ _ checked local_frame Wt) as W3.
  change (length (M::F)) with 3 in X3,W3.
  assert (first0 : derivable Sigma (j_tm (M :: F++Gamma) (var 0)
    (fst (restricted_groupoid_datum g k (wk 3 X) (wk 3 W) (var 2))))).
  { rewrite <- restricted_groupoid_three_step_type by exact gap.
    exact (variable_derivable Sigma (M::F++Gamma) 0 M local_frame eq_refl). }
  assert (Rt : derivable Sigma (j_ty (M::F++Gamma) R)).
  { exact (restricted_groupoid_comparison_formed Sigma (M::F++Gamma) g k (wk 3 X) (wk 3 W)
      (var 2) (var 0) checked gap X3 W3 map2 first0). }
  assert (M_cells : derivable Sigma (j_side (s_cells M))).
  { eapply derive; [apply r_side|constructor]. unfold M,inverse_motive,restricted_groupoid_inverse_motive,
      restricted_groupoid_datum,inverse1,eq_,wk_ty. discriminate. }
  assert (R_cells : R <> star) by (unfold R,comparison_motive,restricted_groupoid_datum,inverse2,eq_; discriminate).
  assert (point_M : M[^ eq_point_data 1 A u] = fst (restricted_groupoid_datum g k X W u)).
  { unfold M,eq_point_data. now apply inverse_motive_instance. }
  assert (point_R : R[^ e :: eq_point_data 1 A u] = snd (restricted_groupoid_datum g k X W u) e).
  { unfold R,eq_point_data. now apply comparison_motive_instance. }
  assert (shape : forall x y, eqT (M[^ eq_point_data 1 A u]) x y =
      cell Eq g (M[^ eq_point_data 1 A u]) x y).
  { intros x y. rewrite point_M. apply inverse_motive_equality. }
  assert (point_gap : derivable Sigma (j_side (s_gap Eq g (M[^ eq_point_data 1 A u])))).
  { eapply derive; [apply r_side|constructor].
    rewrite point_M,restricted_groupoid_inverse_boundary by exact gap.
    split; [discriminate|reflexivity]. }
  rewrite <- point_M in et. rewrite <- point_R in rt.
  pose proof (equality_point_pair_typed left 1 A u M e R r Sigma Gamma v h g
    checked At ut map_gap vt ht Mt M_cells Rt R_cells et rt point_gap shape) as result.
  unfold restricted_groupoid_transport_pair. fold A M R.
  cbn zeta in result |- *. destruct result as [first second]. split.
  - unfold M in first. now rewrite inverse_motive_instance in first by exact gap.
  - unfold R in second. now rewrite comparison_motive_instance in second by exact gap.
Qed.
