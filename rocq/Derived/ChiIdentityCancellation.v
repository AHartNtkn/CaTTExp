(* The two identity cancellations inside χ, on its source and over the base. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping
  FibrationSubstitution JudgmentPresentations NamedTermSubstitution PasteSubstitution
  PostcompositionSubstitution Presupposition ProductProjectionTyping RunSound Substitution
  SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import UnaryArrowTransport.
From CaTTExp.Derived Require Import GroupoidArrowRestriction InvertibleUnaryLift
  UnaryInverseTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac prove_template sign side :=
  match goal with |- derivable ?Σ (j_tm ?Γ (coh ?D ?C ?s) (sub_ty (at_ ?s) ?C)) =>
    let H := fresh "formed" in
    assert (H : derivable Σ (j_ty D C)) by
      (change Σ with ([] ++ Σ); apply derivable_registry_extension; apply (run_sound [] 25 [] _ empty_context);
        destruct sign, side; vm_compute; reflexivity);
    apply reflexivity_apply_coherence;
      [exact H|apply (coherent_b_sound 16); destruct sign, side; vm_compute; reflexivity|
       apply substitution_iff; split; [exact (type_context _ _ _ H)|]]
  end.

Local Definition unit_whisk sign side W T E t u :=
  term (pre W t (celv sign side T E u u (identity_lift_arrow side T E u))).
Local Definition whisk_type sign side W T E t u :=
  let a := thenm W T E t u in
  unary_arrow_eq (gap_at side) W E a a (unit_whisk sign side W T E t u) (identity_lift_arrow side W E a).
Local Definition whisk_identity sign side W T E t u :=
  gencoh [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2)]
    (whisk_type sign side (v 0) (v 1) (v 2) (v 3) (v 4)) [W; T; E; t; u].

Local Lemma whisk_type_substitution f sign side W T E t u :
  sub_ty f (whisk_type sign side W T E t u) =
  whisk_type sign side (sub f W) (sub f T) (sub f E) (sub f t) (sub f u).
Proof.
  unfold whisk_type, unary_arrow_eq. rewrite ConeSubstitution.subst_eqT. unfold identity_lift_arrow.
  rewrite subst_idt.
  assert (unit_sub : sub f (unit_whisk sign side W T E t u) =
    unit_whisk sign side (sub f W) (sub f T) (sub f E) (sub f t) (sub f u)).
  { unfold unit_whisk, identity_lift_arrow.
    change (term (sub_cel f (pre W t (celv sign side T E u u (idt (Hom (Some ([T], E)) (gap_at side) []) u)))) =
      term (pre (sub f W) (sub f t) (celv sign side (sub f T) (sub f E) (sub f u) (sub f u)
        (idt (Hom (Some ([sub f T], sub f E)) (gap_at side) []) (sub f u))))).
    now rewrite pre_celv_substitution, subst_idt. }
  rewrite unit_sub. unfold unary_arrow. cbn [sub_ty tr_ty]. fold sub. now rewrite !subst_thenm.
Qed.

Lemma whisk_identity_typed Σ Γ sign side W T E t u :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ t (mapT W T)) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ (whisk_identity sign side W T E t u) (whisk_type sign side W T E t u)).
Proof.
  intros W_typed T_typed E_typed t_typed u_typed.
  set (D := [mapT (v 2) (v 1); mapT (v 2) (v 1); star; star; star]).
  set (C := whisk_type sign side (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (s := [u; t; E; T; W]).
  assert (lowered : lower_ty 5 (whisk_type sign side (v 0) (v 1) (v 2) (v 3) (v 4)) = C).
  { unfold lower_ty. rewrite ren_ty_as_sub, whisk_type_substitution. reflexivity. }
  unfold whisk_identity, gencoh.
  change (length [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2)]) with 5.
  rewrite lowered. fold D s.
  replace (whisk_type sign side W T E t u) with (C[^ s])
    by (unfold C; rewrite whisk_type_substitution; reflexivity).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  prove_template sign side. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Definition unit_action_type sign side W X a b i r :=
  let x := InvertibleUnaryLift.source_end sign a b in let y := InvertibleUnaryLift.target_end sign a b in
  unary_arrow_eq (gap_at side) W X x y
    (term (thenv sign (celv sign side W X a a i) (celv sign side W X a b r))) r.

Definition cancel_identity_action sign side W X a b i e r :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); cellT side (v 0) (v 1) (v 2) (v 2);
    unary_arrow_eq (gap_at side) (v 0) (v 1) (v 2) (v 2) (v 4) (identity_lift_arrow side (v 0) (v 1) (v 2));
    arrv sign side (v 0) (v 1) (v 2) (v 3)]
    (unit_action_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6)) [W; X; a; b; i; e; r].

Local Lemma unit_action_type_substitution f sign side W X a b i r :
  sub_ty f (unit_action_type sign side W X a b i r) =
  unit_action_type sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f r).
Proof.
  unfold unit_action_type, unary_arrow_eq. rewrite ConeSubstitution.subst_eqT.
  assert (action_sub : sub f (term (thenv sign (celv sign side W X a a i) (celv sign side W X a b r))) =
    term (thenv sign (celv sign side (sub f W) (sub f X) (sub f a) (sub f a) (sub f i))
      (celv sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f r)))).
  { change (term (sub_cel f (thenv sign (celv sign side W X a a i) (celv sign side W X a b r))) =
    term (thenv sign (celv sign side (sub f W) (sub f X) (sub f a) (sub f a) (sub f i))
      (celv sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f r)))).
    destruct sign; cbn [thenv]; rewrite seqc_one_substitution by apply celv_dimension;
      now rewrite !celv_substitution. }
  rewrite action_sub. now destruct sign.
Qed.

Theorem cancel_identity_action_typed Σ Γ sign side W X a b i e r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (cellT side W X a a)) ->
  derivable Σ (j_tm Γ e (unary_arrow_eq (gap_at side) W X a a i (identity_lift_arrow side W X a))) ->
  derivable Σ (j_tm Γ r (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ (cancel_identity_action sign side W X a b i e r) (unit_action_type sign side W X a b i r)).
Proof.
  intros W_typed X_typed a_typed b_typed i_typed e_typed r_typed.
  set (D := match cancel_identity_action sign side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) with
    | coh domain _ _ => domain | _ => [] end).
  set (C := unit_action_type sign side (v 6) (v 5) (v 4) (v 3) (v 2) (v 0)).
  set (args := [r; e; i; b; a; X; W]).
  assert (lowered : lower_ty 7 (unit_action_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6)) = C).
  { unfold lower_ty. rewrite ren_ty_as_sub, unit_action_type_substitution. reflexivity. }
  unfold cancel_identity_action, gencoh.
  change (derivable Σ (j_tm Γ (coh D (lower_ty 7 (unit_action_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 6))) args)
    (unit_action_type sign side W X a b i r))).
  rewrite lowered.
  replace (unit_action_type sign side W X a b i r) with (C[^ args])
    by (unfold C; rewrite unit_action_type_substitution; reflexivity).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  prove_template sign side. unfold D, args, cancel_identity_action, gencoh.
  destruct sign, side; cbn beta iota zeta; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed).
Qed.

Definition chi_source_unit sign side W T E t u z m :=
  cancel_identity_action sign side W E (thenm W T E t u) z (unit_whisk sign side W T E t u)
    (whisk_identity sign side W T E t u) m.

Theorem chi_source_unit_typed Σ Γ sign side W T E t u z m :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ t (mapT W T)) -> derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv sign side W E (thenm W T E t u) z)) ->
  derivable Σ (j_tm Γ (chi_source_unit sign side W T E t u z m)
    (unit_action_type sign side W E (thenm W T E t u) z (unit_whisk sign side W T E t u) m)).
Proof.
  intros checked W_typed T_typed E_typed t_typed u_typed z_typed m_typed.
  assert (gap : gap_at side <= 1) by (destruct side; cbn; lia).
  pose proof (identity_lift_arrow_typed Σ Γ side T E u T_typed E_typed u_typed) as identity.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed T_typed E_typed t_typed u_typed) as composite.
  pose proof (whisk_identity_typed Σ Γ sign side W T E t u W_typed T_typed E_typed t_typed u_typed) as compared.
  pose proof (GroupoidArrowRestriction.pre_unary_typed Σ Γ To (gap_at side) W T E t u u
    (identity_lift_arrow side T E u) checked gap W_typed T_typed E_typed t_typed u_typed u_typed identity) as whisked.
  assert (unit_typed : derivable Σ (j_tm Γ (unit_whisk sign side W T E t u)
    (cellT side W E (thenm W T E t u) (thenm W T E t u)))) by now destruct sign.
  exact (cancel_identity_action_typed Σ Γ sign side W E (thenm W T E t u) z (unit_whisk sign side W T E t u)
    (whisk_identity sign side W T E t u) m W_typed E_typed composite z_typed unit_typed compared m_typed).
Qed.

Local Definition base_whisk sign side W T E X t u p :=
  postc (pre W t (celv sign side T E u u (identity_lift_arrow side T E u))) X p.
Lemma post_pre_celv_substitution f sign side W T E X t u u' a p :
  sub_cel f (postc (pre W t (celv sign side T E u u' a)) X p) =
  postc (pre (sub f W) (sub f t)
    (celv sign side (sub f T) (sub f E) (sub f u) (sub f u') (sub f a))) (sub f X) (sub f p).
Proof.
  assert (post_sub : forall c L q, base_of (hom_of c) <> None ->
    sub_cel f (postc c L q) = postc (sub_cel f c) (sub f L) (sub f q)).
  { intros [H r] L q based. exact (postc_substitution f H r L q based). }
  rewrite post_sub by (destruct sign; discriminate).
  now rewrite pre_celv_substitution.
Qed.

Local Lemma identity_lift_arrow_substitution f side W X a :
  sub f (identity_lift_arrow side W X a) =
  identity_lift_arrow side (sub f W) (sub f X) (sub f a).
Proof. unfold identity_lift_arrow. now rewrite subst_idt. Qed.

Lemma base_whisk_substitution f sign side W T E X t u p :
  sub_cel f (base_whisk sign side W T E X t u p) =
  base_whisk sign side (sub f W) (sub f T) (sub f E) (sub f X) (sub f t) (sub f u) (sub f p).
Proof.
  unfold base_whisk. now rewrite post_pre_celv_substitution, identity_lift_arrow_substitution.
Qed.

Local Definition base_whisk_type sign side W T E X t u p :=
  let a := thenm W E X (thenm W T E t u) p in
  unary_arrow_eq (gap_at side) W X a a (term (base_whisk sign side W T E X t u p))
    (identity_lift_arrow side W X a).
Local Definition base_whisk_identity sign side W T E X t u p :=
  gencoh [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3)]
    (base_whisk_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; T; E; X; t; u; p].

Local Lemma base_whisk_type_substitution f sign side W T E X t u p :
  sub_ty f (base_whisk_type sign side W T E X t u p) =
  base_whisk_type sign side (sub f W) (sub f T) (sub f E) (sub f X) (sub f t) (sub f u) (sub f p).
Proof.
  unfold base_whisk_type, unary_arrow_eq. rewrite ConeSubstitution.subst_eqT.
  assert (action : forall c, sub f (term c) = term (sub_cel f c)) by (intros []; reflexivity).
  assert (unary_substitution : forall g Y Z x y,
    sub_ty f (unary_arrow g Y Z x y) =
      unary_arrow g (sub f Y) (sub f Z) (sub f x) (sub f y)) by reflexivity.
  rewrite unary_substitution, action, base_whisk_substitution, identity_lift_arrow_substitution.
  now rewrite !subst_thenm.
Qed.

Local Lemma base_whisk_identity_typed Σ Γ sign side W T E X t u p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (base_whisk_identity sign side W T E X t u p) (base_whisk_type sign side W T E X t u p)).
Proof.
  intros W_typed T_typed E_typed X_typed t_typed u_typed p_typed.
  set (D := [mapT (v 3) (v 2); mapT (v 3) (v 2); mapT (v 3) (v 2); star; star; star; star]).
  set (C := base_whisk_type sign side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p; u; t; X; E; T; W]).
  assert (lowered : lower_ty 7 (base_whisk_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) = C).
  { unfold lower_ty. rewrite ren_ty_as_sub, base_whisk_type_substitution. reflexivity. }
  unfold base_whisk_identity, gencoh.
  change (length [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3)]) with 7.
  rewrite lowered. fold D args.
  replace (base_whisk_type sign side W T E X t u p) with (C[^ args])
    by (unfold C; rewrite base_whisk_type_substitution; reflexivity).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  prove_template sign side. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Definition chi_base_unit sign side W T E X t u p z k :=
  let a := thenm W E X (thenm W T E t u) p in
  let b := thenm W E X z p in
  cancel_identity_action sign side W X a b (term (base_whisk sign side W T E X t u p))
    (base_whisk_identity sign side W T E X t u p) k.

Local Definition weighted_base_arrow sign side W T E X t u p z k :=
  let a := thenm W E X (thenm W T E t u) p in
  let b := thenm W E X z p in
  thenv sign (base_whisk sign side W T E X t u p) (celv sign side W X a b k).

Local Lemma cel_of_hom (c : cel) H :
  hom_of c = H -> c = Cel H (term c).
Proof. destruct c; cbn. now intros ->. Qed.

Local Lemma base_whisk_as_cell sign side W T E X t u p :
  let a := thenm W E X (thenm W T E t u) p in
  base_whisk sign side W T E X t u p =
  celv sign side W X a a (term (base_whisk sign side W T E X t u p)).
Proof. cbv zeta. unfold celv at 1. apply cel_of_hom. destruct sign, side; reflexivity. Qed.

Local Lemma eqc_unit_action sign side W X a b i k :
  eqc (thenv sign (celv sign side W X a a i) (celv sign side W X a b k)) (celv sign side W X a b k) =
  unit_action_type sign side W X a b i k.
Proof. destruct sign, side; reflexivity. Qed.

Theorem chi_base_unit_typed Σ Γ sign side W T E X t u p z k :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  let a := thenm W E X (thenm W T E t u) p in
  let b := thenm W E X z p in
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ (chi_base_unit sign side W T E X t u p z k)
    (eqc (weighted_base_arrow sign side W T E X t u p z k) (celv sign side W X a b k))).
Proof.
  intros checked W_typed T_typed E_typed X_typed t_typed u_typed p_typed z_typed a b k_typed.
  pose proof (base_whisk_identity_typed Σ Γ sign side W T E X t u p W_typed T_typed E_typed X_typed
    t_typed u_typed p_typed) as compared.
  assert (a_typed : derivable Σ (j_tm Γ a (mapT W X))) by (unfold a; apply thenm_typed; try assumption; now apply thenm_typed).
  assert (b_typed : derivable Σ (j_tm Γ b (mapT W X))) by (unfold b; now apply thenm_typed).
  assert (whisked : derivable Σ (j_tm Γ (term (base_whisk sign side W T E X t u p)) (cellT side W X a a))).
  { assert (formed : derivable Σ (j_ty Γ (base_whisk_type sign side W T E X t u p))).
    { unfold base_whisk_identity, gencoh in compared.
      apply term_derivation_iff in compared as (ps & row & premises).
      exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
    unfold base_whisk_type, unary_arrow_eq, eqT in formed.
    exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ formed)). }
  pose proof (cancel_identity_action_typed Σ Γ sign side W X a b (term (base_whisk sign side W T E X t u p))
    (base_whisk_identity sign side W T E X t u p) k W_typed X_typed a_typed b_typed whisked compared k_typed) as H.
  unfold weighted_base_arrow. fold a b. rewrite (base_whisk_as_cell sign side W T E X t u p) at 1.
  rewrite eqc_unit_action. exact H.
Qed.

Local Lemma post_arrv_hom sign side W E X a b m p :
  hom_of (postc (celv sign side W E a b m) X p) =
  view (arrv sign side W X (thenm W E X a p) (thenm W E X b p)).
Proof. destruct sign, side; reflexivity. Qed.

Local Lemma eqc_from_unary sign side W X a b c d :
  hom_of c = view (arrv sign side W X a b) ->
  eqc c d = unary_arrow_eq (gap_at side) W X (InvertibleUnaryLift.source_end sign a b)
    (InvertibleUnaryLift.target_end sign a b) (term c) (term d).
Proof. intro hom. unfold eqc. rewrite hom. destruct sign, side; reflexivity. Qed.

Definition normalized_chi_base sign side W T E X t u p z m k r :=
  let a := thenm W E X (thenm W T E t u) p in let b := thenm W E X z p in
  unary_arrow_two (gap_at side) true W X (InvertibleUnaryLift.source_end sign a b) (InvertibleUnaryLift.target_end sign a b)
    (term (postc (celv sign side W E (thenm W T E t u) z m) X p))
    (term (weighted_base_arrow sign side W T E X t u p z k)) k r (chi_base_unit sign side W T E X t u p z k).

Theorem normalized_chi_base_typed Σ Γ sign side W T E X t u p z m k r :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  let a := thenm W E X (thenm W T E t u) p in let b := thenm W E X z p in
  let mp := postc (celv sign side W E (thenm W T E t u) z m) X p in
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) ->
  derivable Σ (j_ty Γ (eqc mp (weighted_base_arrow sign side W T E X t u p z k))) ->
  derivable Σ (j_tm Γ r (eqc mp (weighted_base_arrow sign side W T E X t u p z k))) ->
  derivable Σ (j_tm Γ (normalized_chi_base sign side W T E X t u p z m k r) (eqc mp (celv sign side W X a b k))).
Proof.
  intros checked W_typed T_typed E_typed X_typed t_typed u_typed p_typed z_typed a b mp k_typed r_formed r_typed.
  pose proof (chi_base_unit_typed Σ Γ sign side W T E X t u p z k checked W_typed T_typed E_typed X_typed t_typed u_typed
    p_typed z_typed k_typed) as right_unit.
  assert (a_typed : derivable Σ (j_tm Γ a (mapT W X))) by (unfold a; apply thenm_typed; try assumption; now apply thenm_typed).
  assert (b_typed : derivable Σ (j_tm Γ b (mapT W X))) by (unfold b; now apply thenm_typed).
  assert (gap : gap_at side <= 1) by (destruct side; cbn; lia).
  assert (head : hom_of mp = view (arrv sign side W X a b)) by (unfold mp, a, b; apply post_arrv_hom).
  rewrite (eqc_from_unary sign side W X a b mp (weighted_base_arrow sign side W T E X t u p z k) head)
    in r_formed, r_typed.
  rewrite (eqc_from_unary sign side W X a b mp (celv sign side W X a b k) head).
  assert (weight_hom : hom_of (weighted_base_arrow sign side W T E X t u p z k) =
    view (arrv sign side W X a b)).
  { unfold weighted_base_arrow. fold a b. rewrite (base_whisk_as_cell sign side W T E X t u p) at 1.
    generalize (term (base_whisk sign side W T E X t u p)). intro i. destruct sign, side; reflexivity. }
  rewrite (eqc_from_unary sign side W X a b _ _ weight_hom) in right_unit.
  assert (ends : derivable Σ (j_tm Γ (term mp) (arrv sign side W X a b)) /\
    derivable Σ (j_tm Γ (term (weighted_base_arrow sign side W T E X t u p z k)) (arrv sign side W X a b))).
  { unfold unary_arrow_eq, eqT in r_formed.
    destruct sign, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ r_formed). }
  destruct ends as [head_typed tail_typed].
  destruct sign; refine (unary_arrow_two_typed Σ Γ (gap_at side) true W X _ _ (term mp)
    (term (weighted_base_arrow _ side W T E X t u p z k)) k r _ gap W_typed X_typed _ _ head_typed tail_typed
    k_typed r_typed right_unit); assumption.
Qed.
