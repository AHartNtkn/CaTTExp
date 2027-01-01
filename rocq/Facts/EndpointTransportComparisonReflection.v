(* With the left actions aligned, the transported-field action reflects
   equality of the right actions. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultActionReflection ConstantResultPathChange ContractionReflexivityTyping
  EqualityDifferenceReadback EqualityEndpointTransport EqualityEndpointTransportCoherentRight EqualityPathDifferenceOpen
  EqualityPathTransport EqualityTargetTransportLaws Presupposition RenamingInduction RenamingSound RenamingSyntax
  ResultTypeFormation SimultaneousWhiskDiskTyping SourceSubstitution TypedRenaming.
Import ListNotations.

Section Reflection.
Context (g : nat) (A0 : ty) (a b u v x y field l l' r r' lc lc' rc rc' left_cap path_cap : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition L := cell Eq g A x u.
Local Definition R := cell Eq g A y v.
Local Definition C := cell Eq g A x y.
Local Definition moved lp rp := equality_endpoint_transport g A u v x y field lp rp.
Local Definition from := moved l r.
Local Definition midway := moved l' r.
Local Definition to := moved l' r'.
Local Definition left_path := equality_endpoint_transport_change true g A u v x y field r l l'.
Local Definition right_path := equality_endpoint_transport_change false g A u v x y field l' r r'.
Local Definition left_body := EqualityEndpointTransport.body true g A u v x y field r.
Local Definition left_change := constant_result_path_change g L C l l' left_body lc lc' left_cap.
Local Definition span := cell Eq g C from to.
Local Definition align := target_transport_path_change g C from midway to (right_path rc') (left_path lc) (left_path lc') left_change.
Local Definition via c1 c2 :=
  equality_endpoint_transport_comparison g A0 a b u v x y field l l' r r' c1 c2.
Local Definition normalized_cap :=
  equality_path_rebase false g span (via lc rc) (via lc' rc') (via lc rc') path_cap align.
Local Definition right_cap :=
  fixed_endpoint_transport_cancel false false g C midway from to (left_path lc) (right_path rc) (right_path rc') normalized_cap.
Local Definition shifted := target_transport g A x u v l' field.
Local Definition F := difference_body g A x v y shifted.
Local Definition G := difference_inverse_body g A x v y shifted.
Local Definition eta := difference_normalize_source_body g A x v y shifted.
Definition endpoint_transport_comparison_reflect_right :=
  constant_result_action_reflection g A A y v x y F G eta r r' rc rc' right_cap.

Theorem endpoint_transport_comparison_reflect_right_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma field (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma l L) ->
  derivable Sigma (j_tm Gamma l' L) ->
  derivable Sigma (j_tm Gamma r R) ->
  derivable Sigma (j_tm Gamma r' R) ->
  derivable Sigma (j_tm Gamma lc (cell Eq g L l l')) ->
  derivable Sigma (j_tm Gamma lc' (cell Eq g L l l')) ->
  derivable Sigma (j_tm Gamma rc (cell Eq g R r r')) ->
  derivable Sigma (j_tm Gamma rc' (cell Eq g R r r')) ->
  derivable Sigma (j_tm Gamma left_cap (eqT (cell Eq g L l l') lc lc')) ->
  derivable Sigma (j_tm Gamma path_cap (eqT span (via lc rc) (via lc' rc'))) ->
  derivable Sigma (j_tm Gamma endpoint_transport_comparison_reflect_right (eqT (cell Eq g R r r') rc rc')).
Proof.
  intros checked At ut vt xt yt field_t lt lt' rt rt' lct lct' rct rct' left_cap_t cap_t.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (L_gap : derivable Sigma (j_side (s_gap Eq g L)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as L_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as R_type.
  assert (L_shape : forall s t, eqT L s t = cell Eq g L s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ L_type). }
  assert (R_shape : forall s t, eqT R s t = cell Eq g R s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ R_type). }
  assert (left_t : forall t, derivable Sigma (j_tm Gamma t (cell Eq g L l l')) ->
    derivable Sigma (j_tm Gamma (left_path t) (cell Eq g C from midway))).
  { intros t tt. rewrite <- L_shape in tt.
    pose proof (equality_endpoint_transport_change_typed true g A u v x y field r Sigma Gamma l l' t
      checked At A_gap ut vt xt yt field_t rt lt lt' tt) as change_t.
    pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y field l r
      checked At A_gap ut vt xt yt field_t lt rt) as moved_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_t)) as Ct.
    rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct) in change_t. exact change_t. }
  assert (right_t : forall t, derivable Sigma (j_tm Gamma t (cell Eq g R r r')) ->
    derivable Sigma (j_tm Gamma (right_path t) (cell Eq g C midway to))).
  { intros t tt. rewrite <- R_shape in tt.
    pose proof (equality_endpoint_transport_change_typed false g A u v x y field l' Sigma Gamma r r' t
      checked At A_gap ut vt xt yt field_t lt' rt rt' tt) as change_t.
    pose proof (equality_endpoint_transport_typed Sigma Gamma g A u v x y field l' r
      checked At A_gap ut vt xt yt field_t lt' rt) as moved_t.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_t)) as Ct.
    rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct) in change_t. exact change_t. }
  pose proof (left_t lc lct) as left1.
  pose proof (left_t lc' lct') as left2.
  pose proof (right_t rc rct) as right1.
  pose proof (right_t rc' rct') as right2.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked left1))) as [from_t mid_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked right1))) as [_ to_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked from_t)) as Ct.
  assert (C_gap : derivable Sigma (j_side (s_gap Eq g C)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (reflexivity_context_extend _ _ _ L_type) as frame.
  pose proof (fun t U typed => weaken_typed_term_aligned Sigma Gamma [L] t U checked frame typed) as shift.
  pose proof (shift _ _ ut) as u'.
  pose proof (shift _ _ vt) as v'.
  pose proof (shift _ _ xt) as x'.
  pose proof (shift _ _ yt) as y'.
  pose proof (shift _ _ field_t) as field'.
  pose proof (shift _ _ rt) as r_open.
  pose proof (variable_derivable Sigma (L :: Gamma) 0 L frame eq_refl) as variable.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as A_open.
  assert (gap_open : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap.
    exact (derivable_side_holds _ _ A_gap). }
  assert (C_open_shape : wk_ty 1 C = cell Eq g (wk_ty 1 A) (wk 1 x) (wk 1 y)).
  { unfold C, wk_ty. rewrite !ren_ty_as_sub, !wk_as_sub. reflexivity. }
  assert (body_t : derivable Sigma (j_tm (L :: Gamma) left_body (wk_ty 1 C))).
  { unfold left_body, EqualityEndpointTransport.body. rewrite C_open_shape.
    exact (equality_endpoint_transport_typed Sigma (L :: Gamma) g (wk_ty 1 A) (wk 1 u) (wk 1 v)
      (wk 1 x) (wk 1 y) (wk 1 field) (var 0) (wk 1 r)
      checked A_open gap_open u' v' x' y' field' variable r_open). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left1)) as left_span_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lct)) as left_input_type.
  pose proof (reflexivity_context_extend _ _ _ left_input_type) as path_frame.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [cell Eq g L l l'] C
    checked path_frame Ct) as C_open.
  change (derivable Sigma (j_ty (cell Eq g L l l' :: Gamma) (wk_ty 1 C))) in C_open.
  rewrite C_open_shape in C_open.
  assert (left_body_at : forall t, left_body[! [t]] = moved t r).
  { intro t. exact (EqualityEndpointTransport.body_at true g A u v x y field r t). }
  pose proof (constant_result_path_change_typed g L C l l' left_body Sigma Gamma lc lc' left_cap
    checked L_type Ct L_gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Ct)
    ltac:(rewrite C_open_shape; intros t tt; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t C_open tt))
    ltac:(unfold ConstantResultPathChange.R; rewrite !left_body_at;
      rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct);
      intros t tt; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t left_span_t tt))
    body_t lt lt' lct lct' left_cap_t) as outer_left.
  unfold ConstantResultPathChange.R in outer_left. rewrite !left_body_at in outer_left.
  fold left_change left_path from midway in outer_left.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct) in outer_left.
  pose proof (target_transport_path_change_typed g C from midway to (right_path rc') Sigma Gamma
    (left_path lc) (left_path lc') left_change checked Ct C_gap from_t mid_t to_t right2 left1 left2 outer_left)
    as align_t.
  assert (via_t : forall cr dr, derivable Sigma (j_tm Gamma cr (cell Eq g L l l')) ->
    derivable Sigma (j_tm Gamma dr (cell Eq g R r r')) -> derivable Sigma (j_tm Gamma (via cr dr) span)).
  { intros cr dr crt drt. unfold via. rewrite equality_endpoint_transport_comparison_expansion.
    exact (target_transport_typed Sigma Gamma g C from midway to (left_path cr) (right_path dr)
      checked Ct C_gap from_t mid_t to_t (left_t _ crt) (right_t _ drt)). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (via_t _ _ lct rct))) as span_t.
  assert (span_shape : forall s t, eqT span s t = cell Eq g span s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_t). }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (aligned : derivable Sigma (j_tm Gamma align (eqT span (via lc rc') (via lc' rc')))).
  { unfold via. rewrite !equality_endpoint_transport_comparison_expansion. exact align_t. }
  rewrite span_shape in aligned, cap_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (via lc rc) (via lc' rc') (via lc rc')
    path_cap align checked span_t span_gap (via_t _ _ lct rct) (via_t _ _ lct' rct')
    (via_t _ _ lct rct') cap_t aligned) as normalized_t.
  rewrite <- span_shape in normalized_t.
  fold normalized_cap in normalized_t.
  unfold via in normalized_t. rewrite !equality_endpoint_transport_comparison_expansion in normalized_t.
  pose proof (fixed_endpoint_transport_cancel_typed false false g C midway from to (left_path lc) Sigma Gamma
    (right_path rc) (right_path rc') normalized_cap checked Ct C_gap mid_t from_t to_t left1 right1 right2 normalized_t)
    as right_cap_t.
  pose proof (target_transport_typed Sigma Gamma g A x u v l' field
    checked At A_gap xt ut vt lt' field_t) as shifted_t.
  destruct (difference_open_functions_typed g A x v y shifted Sigma Gamma
    checked At A_gap xt vt yt shifted_t) as (Ft & Gt & eta_t & _).
  unfold EqualityTargetTransportLaws.start_span, fixed_endpoint_at in right_cap_t.
  assert (Midway_shape : eqT C midway to = cell Eq g C midway to).
  { exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct). }
  rewrite <- Midway_shape in right_cap_t.
  assert (at_r : F[! [r]] = midway) by (unfold F; rewrite difference_body_at; reflexivity).
  assert (at_r' : F[! [r']] = to) by (unfold F; rewrite difference_body_at; reflexivity).
  assert (F_shape : F = EqualityEndpointTransport.body false g A u v x y field l').
  { unfold F, difference_body, EqualityEndpointTransport.body, equality_endpoint_transport, shifted.
    assert (shifted_at : wk 1 (target_transport g A x u v l' field) =
      target_transport g (wk_ty 1 A) (wk 1 x) (wk 1 u) (wk 1 v) (wk 1 l') (wk 1 field)).
    { unfold wk_ty. rewrite wk_as_sub, ren_ty_as_sub, target_transport_substitution.
      now rewrite <- !wk_as_sub. }
    now rewrite shifted_at. }
  pose proof (constant_result_action_reflection_typed g A A y v x y F G eta r r' rc rc' right_cap
    Sigma Gamma checked R_type Ct Ft Gt eta_t rt rt' rct rct'
    ltac:(unfold ConstantResultActionReflection.fx, ConstantResultActionReflection.action; rewrite at_r, at_r', F_shape; exact right_cap_t)) as found.
  exact found.
Qed.
End Reflection.
