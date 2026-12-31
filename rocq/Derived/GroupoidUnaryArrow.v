(* The universal groupoid datum gives invertibility of the supplied arrow. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping ResidualFormation
  HigherArrowTyping LiftRenaming PasteSubstitution Presupposition ProductProjectionTyping
  PullbackMorphismFormation SourceSubstitution TermFormation.
From CaTTExp.Facts Require Import UnaryArrowTransport.
From CaTTExp.Derived Require Import FibrationCommaTyping GroupoidArrowRestriction UnaryCellConeComparisons
  UnaryConeArrowNaturality UnaryDirectedTransport UnaryInverseTransport.
Import ListNotations.

Local Abbreviation v := var.
Local Abbreviation first_type := UnaryConeArrowNaturality.first_type.
Local Abbreviation second_type := UnaryConeArrowNaturality.second_type.

Local Lemma unary_whisk_result_type g W C X k t s ev :
  g <= 1 -> ty_of (hom_of (pre W k (Cel (view (unary_arrow g C X t s)) ev))) =
  unary_arrow g W X (thenm W C X k t) (thenm W C X k s).
Proof. intro gap. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. Qed.

Section Universal.
Context (g : nat) (X W a b r : tm).
Let P := cell_sg g 1 X.
Let σ := [r; b; a; W].
Let D1 := part_at P σ 1.
Let D2 := part_at P σ 2.
Let C := gen P 0.
Let t := gen P 1.
Let s := gen P 2.
Let ev := gen P 3.
Let k := lft P σ 0.
Let h1 := lft P σ 1.
Let h2 := lft P σ 2.
Let A := thenm W C X k t.
Let B := thenm W C X k s.
Let A1 := mapT (v 0) (wk 1 X).
Let A2 := mapT (v 1) (wk 2 X).
Let A3 := unary_arrow g (v 2) (wk 3 X) (v 1) (v 0).
Let field_of A := field A [Some 1].
Let es1 := [carrier].
Let es2 := [field_of A1; carrier].
Let es3 := [field_of A2; field_of A1; carrier].

Local Lemma P_shape : Sg Last (field_of A3 :: es3) = P.
Proof. unfold P. now rewrite FibrationCommaTyping.unary_cell_signature_shape. Qed.

Local Lemma first_lift_type : lift_result_type P σ 1 = first_type g X W a b r C t k.
Proof.
  pose proof (carrier_cone_morphism_comparison [field_of A3; field_of A2] [r; b] [] A1 (wk 1 X)
    a [W] t [C] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as compare.
  etransitivity; [exact compare|].
  cbv beta iota zeta.
  assert (image : A1[^ [C]] = mapT C X).
  { change (mapT C ((wk (length [C]) X)[! [C]]) = mapT C X). now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Local Lemma second_lift_type : lift_result_type P σ 2 = second_type g X W a b r C t s k h1.
Proof.
  pose proof (carrier_cone_field [] A1 (wk 1 X) carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [field_of A3] [r] [field_of A1] A2 (wk 2 X)
    b [a; W] s [t; C] [h1; k] eq_refl first eq_refl eq_refl eq_refl) as compare.
  etransitivity; [exact compare|].
  cbv beta iota zeta.
  assert (image : A2[^ [t; C]] = mapT C X).
  { change (mapT C ((wk (length [t; C]) X)[! [t; C]]) = mapT C X). now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Local Definition l := map_span W X (carried_ D1 [k; C]) A a h1 (drop_ D1 [k; C]).
Local Definition e := map_span W X (carried_ D2 [h1; k; t; C]) B b h2 (drop_ D2 [h1; k; t; C]).
Local Definition moved := move_unary_arrow g W X a b A B l e r.
Local Definition restricted := GroupoidArrowRestriction.under To g W C X k t s ev.
Local Definition carried_arrow := carried_ (part_at P σ 3) [h2; h1; k; s; t; C].

Local Lemma first_beta_is_span : cone_beta P σ 1 = l.
Proof.
  assert (shape : type_ D1 = mH W X).
  { unfold D1, P. rewrite FibrationCommaTyping.unary_cell_signature_shape.
    change (last_gap (view (mapT W ((wk (length [W]) X)[! [W]]))) = mH W X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold cone_beta. cbv zeta. fold D1. rewrite shape. reflexivity.
Qed.
Local Lemma second_beta_is_span : cone_beta P σ 2 = e.
Proof.
  assert (shape : type_ D2 = mH W X).
  { unfold D2, P. rewrite FibrationCommaTyping.unary_cell_signature_shape.
    change (last_gap (view (mapT W ((wk (length [a; W]) X)[! [a; W]]))) = mH W X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold cone_beta. cbv zeta. fold D2. rewrite shape. reflexivity.
Qed.

Local Lemma universal_unary_cone_typed Σ Γ :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ C star) /\ derivable Σ (j_tm Γ t (mapT C X)) /\
  derivable Σ (j_tm Γ s (mapT C X)) /\ derivable Σ (j_tm Γ ev (unary_arrow g C X t s)) /\
  derivable Σ (j_tm Γ k (mapT W C)) /\
  derivable Σ (j_tm Γ A (mapT W X)) /\ derivable Σ (j_tm Γ B (mapT W X)) /\
  derivable Σ (j_tm Γ l (eqm W X A a)) /\ derivable Σ (j_tm Γ e (eqm W X B b)) /\
  derivable Σ (j_tm Γ restricted (unary_arrow g W X A B)) /\
  derivable Σ (j_tm Γ moved (unary_arrow g W X A B)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed.
  destruct (unary_cell_generators_typed Σ Γ g X checked gap X_typed) as (C_typed & t_typed & s_typed & ev_typed).
  pose proof (unary_cell_cone_lift_typed Σ Γ g X W a b r checked gap X_typed W_typed a_typed b_typed r_typed) as k_typed.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed C_typed X_typed k_typed t_typed) as A_typed.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed C_typed X_typed k_typed s_typed) as B_typed.
  assert (l_typed : derivable Σ (j_tm Γ l (eqm W X A a))).
  { rewrite <- first_beta_is_span.
    exact (unary_cell_lift_end_comparison_typed Σ Γ g X W a b r true checked gap X_typed W_typed a_typed b_typed r_typed). }
  assert (e_typed : derivable Σ (j_tm Γ e (eqm W X B b))).
  { rewrite <- second_beta_is_span.
    exact (unary_cell_lift_end_comparison_typed Σ Γ g X W a b r false checked gap X_typed W_typed a_typed b_typed r_typed). }
  repeat split; try assumption.
  - exact (GroupoidArrowRestriction.pre_unary_typed Σ Γ To g W C X k t s ev checked gap W_typed C_typed X_typed
      k_typed t_typed s_typed ev_typed).
  - exact (move_unary_arrow_typed Σ Γ g W X a b A B l e r gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed e_typed r_typed).
Qed.

Definition unary_cell_lift_supplied_comparison :=
  unary_arrow_two g false W X A B restricted carried_arrow moved
    (lft P σ 3) (natural_cone_moved_arrow g X W a b r C t s k h1 h2).

Theorem unary_cell_lift_matches_supplied_arrow Σ Γ :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ unary_cell_lift_supplied_comparison
    (unary_arrow_eq g W X A B restricted moved)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed.
  destruct (universal_unary_cone_typed Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed)
    as (C_typed & t_typed & s_typed & _ & k_typed & A_typed & B_typed & _ & _ & restricted_typed & moved_typed).
  pose proof (UnaryCellConeComparisons.lifted_component_typed g X W a b r Σ Γ 1 k_typed ltac:(lia)) as h1_typed.
  pose proof (UnaryCellConeComparisons.lifted_component_typed g X W a b r Σ Γ 2 k_typed ltac:(lia)) as h2_typed.
  change (derivable Σ (j_tm Γ h1 (lift_result_type P σ 1))) in h1_typed.
  change (derivable Σ (j_tm Γ h2 (lift_result_type P σ 2))) in h2_typed.
  rewrite first_lift_type in h1_typed. rewrite second_lift_type in h2_typed.
  pose proof (natural_cone_moved_arrow_typed Σ Γ g X W a b r C t s k h1 h2 checked gap X_typed W_typed
    a_typed b_typed r_typed C_typed t_typed s_typed k_typed h1_typed h2_typed) as nat.
  assert (nat_type : cone_moved_arrow_type g X W a b r C t s k h1 h2 = unary_arrow_eq g W X A B carried_arrow moved) by reflexivity.
  rewrite nat_type in nat.
  assert (carried_typed : derivable Σ (j_tm Γ carried_arrow (unary_arrow g W X A B))).
  { pose proof nat as proof. unfold natural_cone_moved_arrow in proof.
    apply term_derivation_iff in proof as (ps & row & premises).
    exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises))). }
  pose proof (unary_cell_lift_directed_comparison_typed g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed) as lift_comparison.
  assert (lift_typed : derivable Σ (j_tm Γ (lft P σ 3) (unary_arrow_eq g W X A B carried_arrow restricted))).
  { cbv zeta in lift_comparison.
    change (derivable Σ (j_tm Γ (lft P σ 3)
      (eqT (ty_of (hom_of (pre W k (Cel (view (unary_arrow g C X t s)) ev)))) carried_arrow restricted))) in lift_comparison.
    rewrite unary_whisk_result_type in lift_comparison by exact gap. exact lift_comparison. }
  exact (unary_arrow_two_typed Σ Γ g false W X A B restricted carried_arrow moved (lft P σ 3) _
    gap W_typed X_typed A_typed B_typed restricted_typed carried_typed moved_typed lift_typed nat).
Qed.

Definition groupoid_unary_arrow_inverse c :=
  original_unary_inverse g W X a b A B l e
    (GroupoidArrowRestriction.under Eq g W C X k t s c).

Definition groupoid_unary_arrow_inverse_comparison c c' :=
  let u := GroupoidArrowRestriction.under Eq g W C X k t s c in
  let ar := arrow_of (Hom (Some ([W], X)) g []) A B u in
  let transported_comparison := unary_arrow_two g true W X A B ar restricted moved
    (restrict_unary_inverse g W C X k t s c ev c') unary_cell_lift_supplied_comparison in
  original_unary_inverse_comparison g W X a b A B l e u r transported_comparison.
End Universal.

Theorem groupoid_unary_arrow_invertible_typed Σ Γ g X W a b r c c' :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  let e := groupoid_unary_arrow_inverse g X W a b r c in
  derivable Σ (j_tm Γ e (eqm W X a b)) /\
  derivable Σ (j_tm Γ (groupoid_unary_arrow_inverse_comparison g X W a b r c c')
    (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) r)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed c_typed c'_typed.
  set (P := cell_sg g 1 X). set (σ := [r; b; a; W]).
  set (C := gen P 0). set (t := gen P 1). set (s := gen P 2). set (ev := gen P 3).
  set (k := lft P σ 0). set (A := thenm W C X k t). set (B := thenm W C X k s).
  set (e1 := l g X W a b r). set (e2 := e g X W a b r).
  set (restricted := GroupoidArrowRestriction.under To g W C X k t s ev).
  set (u := GroupoidArrowRestriction.under Eq g W C X k t s c).
  set (moved_input := move_unary_arrow g W X a b A B e1 e2 r).
  set (arr := arrow_of (Hom (Some ([W], X)) g []) A B u).
  destruct (universal_unary_cone_typed g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed)
    as (C_typed & t_typed & s_typed & ev_typed & k_typed & A_typed & B_typed & e1_typed & e2_typed &
        restricted_typed & moved_typed).
  destruct (restrict_unary_inverse_typed Σ Γ g W C X k t s c ev c' checked gap W_typed C_typed X_typed
    k_typed t_typed s_typed c_typed ev_typed c'_typed) as [u_typed restricted_inverse].
  assert (irr : derivable Σ (j_ty Γ (unary_arrow g W X A B))).
  { apply reflexivity_cell_formation; [|exact A_typed|exact B_typed|exact (conj (fun _ => I) gap)].
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|]. split; [exact X_typed|now constructor]. }
  pose proof (higher_arrow_typed Σ Γ g (mapT W X) A B u ltac:(discriminate) irr u_typed) as arr_typed.
  pose proof (unary_cell_lift_matches_supplied_arrow g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed) as comparison.
  pose proof (unary_arrow_two_typed Σ Γ g true W X A B arr restricted moved_input _ _
    gap W_typed X_typed A_typed B_typed arr_typed restricted_typed moved_typed restricted_inverse comparison) as moved_inverse.
  split.
  - exact (original_unary_inverse_typed Σ Γ g W X a b A B e1 e2 u gap W_typed X_typed a_typed b_typed A_typed B_typed e1_typed e2_typed u_typed).
  - exact (original_unary_inverse_comparison_typed Σ Γ g W X a b A B e1 e2 u r _ gap W_typed X_typed a_typed b_typed A_typed B_typed
      e1_typed e2_typed u_typed r_typed moved_inverse).
Qed.

Corollary every_groupoid_unary_arrow_invertible Σ Γ g X W a b r c c' :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  exists e h, derivable Σ (j_tm Γ e (eqm W X a b)) /\
    derivable Σ (j_tm Γ h (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) r)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed c_typed c'_typed.
  exists (groupoid_unary_arrow_inverse g X W a b r c),
    (groupoid_unary_arrow_inverse_comparison g X W a b r c c').
  exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W a b r c c' checked gap X_typed W_typed
    a_typed b_typed r_typed c_typed c'_typed).
Qed.

Section CommaArrow.
Context (sign : sign) (side : side) (E X p : tm).
Let g := gap_at side.
Let T := comma sign side E X p.
Let W := T 0.
Let x := thenm W E X (T 1) p.
Let y := T 2.
Let a := match sign with Cocart => x | Cart => y end.
Let b := match sign with Cocart => y | Cart => x end.

Definition groupoid_lax_comma_inverse c := groupoid_unary_arrow_inverse g X W a b (T 3) c.
Definition groupoid_lax_comma_inverse_comparison c c' :=
  groupoid_unary_arrow_inverse_comparison g X W a b (T 3) c c'.
End CommaArrow.

Theorem groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let g := gap_at side in let T := comma sign side E X p in let W := T 0 in
  let x := thenm W E X (T 1) p in let y := T 2 in
  let a := match sign with Cocart => x | Cart => y end in
  let b := match sign with Cocart => y | Cart => x end in
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  let e := groupoid_lax_comma_inverse sign side E X p c in
  derivable Σ (j_tm Γ e (eqm W X a b)) /\
  derivable Σ (j_tm Γ (groupoid_lax_comma_inverse_comparison sign side E X p c c')
    (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) (T 3))).
Proof.
  intros checked E_typed X_typed p_typed g T W x y a b c_typed c'_typed.
  assert (gap : g <= 1) by (unfold g; destruct side; cbn; lia).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & projection & y_typed & phi_typed).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed E_typed X_typed projection p_typed) as x_typed.
  destruct sign.
  - exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W x y (T 3) c c' checked gap X_typed W_typed
      x_typed y_typed phi_typed c_typed c'_typed).
  - exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W y x (T 3) c c' checked gap X_typed W_typed
      y_typed x_typed phi_typed c_typed c'_typed).
Qed.

Corollary groupoid_lax_comma_arrow_invertible Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let g := gap_at side in let T := comma sign side E X p in let W := T 0 in
  let x := thenm W E X (T 1) p in let y := T 2 in
  let a := match sign with Cocart => x | Cart => y end in
  let b := match sign with Cocart => y | Cart => x end in
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  exists e h, derivable Σ (j_tm Γ e (eqm W X a b)) /\
    derivable Σ (j_tm Γ h (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) (T 3))).
Proof.
  intros checked E_typed X_typed p_typed g T W x y a b c_typed c'_typed.
  exists (groupoid_lax_comma_inverse sign side E X p c),
    (groupoid_lax_comma_inverse_comparison sign side E X p c c').
  exact (groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed).
Qed.
