(* Nested elimination on independent equality telescopes. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivity
  ContractionReflexivityTyping DependentEqualityFields EqualityActionComputation EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
  NamedTermSubstitution Presupposition RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ReflexivityTemplate ResultTypeFormation
  SignatureContextSubstitution SourceSubstitution SubstitutionContractions SubstitutionInduction TermFormation TypedRenaming.
Import ListNotations.

Local Lemma formed_last_gap_roundtrip Sigma Gamma T :
  derivable Sigma (j_ty Gamma T) -> ty_of (last_gap (view T)) = T.
Proof.
  destruct T as [|Xs Z|k g T u v]; intros formed; try reflexivity.
  change (ty_of (last_gap (with_face (set_gap g (view T)) k u v)) = cell k g T u v).
  assert (positive : last_gap (with_face (set_gap g (view T)) k u v) = with_face (set_gap g (view T)) k u v).
  { unfold last_gap,with_face,set_gap. destruct (view T) as [? ? [|face faces]]; reflexivity. }
  rewrite positive, reflexivity_type_add_face.
  now rewrite (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
Qed.

Local Lemma drop_two x e t : sub (at_ [e;x]) (wk 2 t) = t.
Proof. exact (SourceSubstitution.subst_args_cancel_wk [e;x] t). Qed.

Local Lemma drop_two_ty x e C : (wk_ty 2 C)[^ [e;x]] = C.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub.
  transitivity (sub_ty var C).
  - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [e;x] (var i)).
  - apply sub_ty_identity. intro i. reflexivity.
Qed.

Section Independent.
Context (left right : bool) (g h : nat) (A B : ty) (a b : tm) (M : ty) (center : tm).
Local Definition F := [eq_point_type left g A a;A].
Local Definition G := [eq_point_type right h B b;B].
Definition second_point_frame := [eq_point_type right h (wk_ty 2 B) (wk 2 b); wk_ty 2 B].
Local Definition point_lift := eq_point_data h (wk_ty 2 B) (wk 2 b).
Definition independent_center_type := (M[^ point_lift])[^ eq_point_data g A a].
Local Definition partial_at_a x e := sub_ty (up_sub 2 (at_ [e;x])) M.

Definition equality_independent_points x e y f :=
  let first := con (ordinary_motive (ePt left g A a)) (M[^ point_lift]) center [e;x] in
  con (ordinary_motive (ePt right h B b)) (partial_at_a x e) first [f;y].

Local Lemma specialized_frame x e :
  sub_ctx (at_ [e;x]) second_point_frame = G.
Proof.
  unfold second_point_frame,G.
  change ([sub_ty (up_sub 1 (at_ [e;x])) (eq_point_type right h (wk_ty 2 B) (wk 2 b));
     sub_ty (up_sub 0 (at_ [e;x])) (wk_ty 2 B)] = [eq_point_type right h B b;B]).
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (at_ [e;x]))).
  rewrite drop_two_ty, eq_point_type_substitution, drop_two_ty.
  now rewrite drop_two.
Qed.

Local Lemma at_first_then_second x e y f :
  (partial_at_a x e)[^ [f;y]] = M[^ [f;y;e;x]].
Proof.
  unfold partial_at_a.
  rewrite (sub_ty_comp M _ _ (at_ [f;y;e;x])); [reflexivity|].
  intros [|[|i]]; [reflexivity|reflexivity|].
  change (sub (at_ [f;y]) (up_sub 2 (at_ [e;x]) (2 + i)) = at_ [f;y;e;x] (2 + i)).
  rewrite up_sub_shift.
  exact (SourceSubstitution.subst_args_cancel_wk [f;y] (at_ [e;x] i)).
Qed.

Local Lemma at_second_center_then_first x e :
  (M[^ point_lift])[^ [e;x]] = (partial_at_a x e)[^ eq_point_data h B b].
Proof.
  unfold partial_at_a.
  assert (point : forall j, sub (at_ [e;x]) (at_ point_lift j) =
    sub (at_ (eq_point_data h B b)) (up_sub 2 (at_ [e;x]) j)).
  { intros [|[|i]].
    - change (sub (at_ [e;x]) (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b)) = refl (inverse_hom h B) b).
      now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom, drop_two_ty,
        drop_two.
    - exact (drop_two x e b).
    - assert (skip : at_ point_lift (S (S i)) = var i).
      { unfold point_lift,eq_point_data,at_. cbn [length nth].
        replace (S (S i) - 2) with i by lia. now destruct i. }
      rewrite skip.
      change (at_ [e;x] i =
        sub (at_ (eq_point_data h B b)) (up_sub 2 (at_ [e;x]) (2 + i))).
      rewrite up_sub_shift. symmetry.
      exact (SourceSubstitution.subst_args_cancel_wk (eq_point_data h B b) (at_ [e;x] i)). }
  transitivity (sub_ty (fun i => sub (at_ [e;x]) (at_ point_lift i)) M).
  - apply sub_ty_comp. reflexivity.
  - symmetry. apply sub_ty_comp. intro i. symmetry. exact (point i).
Qed.

Lemma independent_center_type_arguments :
  independent_center_type = M[^ eq_point_data h B b ++ eq_point_data g A a].
Proof.
  unfold independent_center_type,eq_point_data at 1.
  rewrite at_second_center_then_first.
  unfold eq_point_data at 1.
  apply at_first_then_second.
Qed.

Theorem equality_independent_points_typed Sigma Gamma x e y f :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm Gamma a A) ->
  derivable Sigma (j_tm Gamma b B) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_side (s_gap Eq h B)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y B) ->
  derivable Sigma (j_tm Gamma e (if left then cell Eq g A a x else cell Eq g A x a)) ->
  derivable Sigma (j_tm Gamma f (if right then cell Eq h B b y else cell Eq h B y b)) ->
  derivable Sigma (j_ty (second_point_frame ++ F ++ Gamma) M) ->
  M <> star ->
  derivable Sigma (j_tm Gamma center independent_center_type) ->
  derivable Sigma (j_tm Gamma (equality_independent_points x e y f) (M[^ [f;y;e;x]])).
Proof.
  intros checked A_type B_type a_type b_type gap_a gap_b x_type y_type e_type f_type motive_type M_cell center_type.
  pose proof (equality_point_argument_action Sigma Gamma left g A a x e
    checked A_type a_type gap_a x_type e_type) as action.
  pose proof (Logic.proj1 action) as frame.
  change (derivable Sigma (j_ctx (F ++ Gamma))) in frame.
  change (typed_substitution_action Sigma (F ++ Gamma) Gamma (at_ [e;x])) in action.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 b) (wk_ty 2 B))) in b'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked b')) as B'.
  assert (gap_b' : derivable Sigma (j_side (s_gap Eq h (wk_ty 2 B)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap_b. }
  assert (reflexive : derivable Sigma (j_tm (F ++ Gamma) (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b))
    (cell Eq h (wk_ty 2 B) (wk 2 b) (wk 2 b)))).
  { apply (refl_at_typed Sigma (F ++ Gamma) h (wk_ty 2 B) (wk 2 b) (wk 2 b)).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap_b'. }
  assert (point_path : derivable Sigma (j_tm (F ++ Gamma) (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b))
    (if right then cell Eq h (wk_ty 2 B) (wk 2 b) (wk 2 b) else cell Eq h (wk_ty 2 B) (wk 2 b) (wk 2 b)))).
  { destruct right; exact reflexive. }
  pose proof (equality_point_argument_action Sigma (F ++ Gamma) right h (wk_ty 2 B) (wk 2 b) (wk 2 b)
    (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b)) checked B' b' gap_b' b' point_path) as specialize_b.
  change (typed_substitution_action Sigma (second_point_frame ++ F ++ Gamma) (F ++ Gamma) (at_ point_lift)) in specialize_b.
  pose proof (derivable_substitution_aligned Sigma checked _ motive_type
    (second_point_frame ++ F ++ Gamma) (F ++ Gamma) [] (at_ point_lift) eq_refl specialize_b) as first_type.
  change (derivable Sigma (j_ty (F ++ Gamma) (sub_ty (up_sub 0 (at_ point_lift)) M))) in first_type.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (at_ point_lift))) in first_type.
  pose proof (derivable_substitution_aligned Sigma checked _ motive_type
    (F ++ Gamma) Gamma second_point_frame (at_ [e;x]) eq_refl action) as second_type.
  change (derivable Sigma (j_ty (sub_ctx (at_ [e;x]) second_point_frame ++ Gamma) (partial_at_a x e))) in second_type.
  rewrite specialized_frame in second_type.
  assert (first_guard : derivable Sigma (j_side (s_cells (M[^ point_lift])))).
  { destruct M; try contradiction.
    all: eapply derive; [apply r_side|constructor]; discriminate. }
  assert (second_guard : derivable Sigma (j_side (s_cells (partial_at_a x e)))).
  { unfold partial_at_a. destruct M; try contradiction.
    all: eapply derive; [apply r_side|constructor]; discriminate. }
  pose proof (equality_point_elimination_typed Sigma Gamma left g A a x e (M[^ point_lift]) center
    A_type a_type gap_a first_type first_guard center_type x_type e_type) as first.
  rewrite at_second_center_then_first in first.
  unfold equality_independent_points. rewrite <- at_first_then_second.
  now apply equality_point_elimination_typed.
Qed.

Local Definition identity_a := refl (inverse_hom g A) a.
Local Definition identity_b := refl (inverse_hom h B) b.
Local Definition first_at_a :=
  con (ordinary_motive (ePt left g A a)) (M[^ point_lift]) center [identity_a;a].
Definition independent_first_beta :=
  conb (ordinary_motive (ePt left g A a)) (M[^ point_lift]) center.
Definition independent_second_beta :=
  conb (ordinary_motive (ePt right h B b)) (partial_at_a a identity_a) first_at_a.

Theorem equality_independent_points_beta_from_application Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma (equality_independent_points a identity_a b identity_b) independent_center_type) ->
  derivable Sigma (j_tm Gamma independent_first_beta (eqT independent_center_type first_at_a center)) /\
  derivable Sigma (j_tm Gamma independent_second_beta
    (eqT independent_center_type (equality_independent_points a identity_a b identity_b) first_at_a)).
Proof.
  intros checked application.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked application)) as formed.
  unfold equality_independent_points in application. cbn zeta in application.
  pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ application) as outer.
  assert (shape : (partial_at_a a identity_a)[^ eq_point_data h B b] = independent_center_type).
  { change ((partial_at_a a identity_a)[^ eq_point_data h B b] = (M[^ point_lift])[^ [identity_a;a]]).
    symmetry. apply at_second_center_then_first. }
  rewrite shape in outer.
  assert (first_type : derivable Sigma (j_tm Gamma first_at_a independent_center_type)).
  { pose proof (Logic.proj2 (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked outer)))) as endpoint.
    now rewrite (formed_last_gap_roundtrip _ _ _ formed) in endpoint. }
  unfold first_at_a,independent_center_type in first_type.
  pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ first_type) as inner.
  exact (conj inner outer).
Qed.
Definition independent_beta_chain k :=
  equality_path_rebase true k independent_center_type
    (equality_independent_points a identity_a b identity_b) first_at_a center
    independent_second_beta independent_first_beta.

Theorem independent_beta_chain_typed Sigma Gamma k :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma (equality_independent_points a identity_a b identity_b) independent_center_type) ->
  derivable Sigma (j_side (s_gap Eq k independent_center_type)) ->
  (forall u v, eqT independent_center_type u v = cell Eq k independent_center_type u v) ->
  derivable Sigma (j_tm Gamma (independent_beta_chain k)
    (eqT independent_center_type (equality_independent_points a identity_a b identity_b) center)).
Proof.
  intros checked application gap shape.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked application)) as T_type.
  destruct (equality_independent_points_beta_from_application Sigma Gamma checked application) as [inner outer].
  rewrite shape in inner,outer |- *.
  destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked inner))) as [first_type center_type].
  unfold independent_beta_chain. eapply equality_path_rebase_typed; eassumption.
Qed.
End Independent.

Theorem equality_independent_points_context_typed Sigma Gamma left right g h A B a b :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm Gamma a A) ->
  derivable Sigma (j_tm Gamma b B) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_side (s_gap Eq h B)) ->
  derivable Sigma (j_ctx (second_point_frame right h B b ++ [eq_point_type left g A a;A] ++ Gamma)).
Proof.
  intros checked A_type B_type a_type b_type gap_a gap_b.
  assert (identity_a : derivable Sigma (j_tm Gamma (refl (inverse_hom g A) a)
    (if left then cell Eq g A a a else cell Eq g A a a))).
  { destruct left; apply (refl_at_typed Sigma Gamma g A a a); apply reflexivity_cell_formation;
      try assumption; now apply derivable_side_holds in gap_a. }
  destruct (equality_point_argument_action Sigma Gamma left g A a a (refl (inverse_hom g A) a)
    checked A_type a_type gap_a a_type identity_a) as [inner _].
  set (F := [eq_point_type left g A a;A]).
  change (derivable Sigma (j_ctx (F ++ Gamma))) in inner.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked inner b_type) as b'.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 b) (wk_ty 2 B))) in b'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked b')) as B'.
  assert (gap_b' : derivable Sigma (j_side (s_gap Eq h (wk_ty 2 B)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap_b. }
  assert (identity_b : derivable Sigma (j_tm (F ++ Gamma) (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b))
    (if right then cell Eq h (wk_ty 2 B) (wk 2 b) (wk 2 b) else cell Eq h (wk_ty 2 B) (wk 2 b) (wk 2 b)))).
  { destruct right; apply (refl_at_typed Sigma (F ++ Gamma) h (wk_ty 2 B) (wk 2 b) (wk 2 b));
      apply reflexivity_cell_formation; try assumption; now apply derivable_side_holds in gap_b'. }
  exact (Logic.proj1 (equality_point_argument_action Sigma (F ++ Gamma) right h (wk_ty 2 B) (wk 2 b) (wk 2 b)
    (refl (inverse_hom h (wk_ty 2 B)) (wk 2 b)) checked B' b' gap_b' b' identity_b)).
Qed.

Local Lemma instantiate_shifted_twice rho args M :
  sub_ty (up_sub 2 rho) (sub_ty (up_sub 2 (at_ args)) M) =
  sub_ty (up_sub 2 (at_ (sub_args rho args))) (sub_ty (up_sub 2 (up_sub (length args) rho)) M).
Proof.
  set (f := fun i => sub rho (at_ args i)).
  rewrite (sub_ty_comp M _ _ (up_sub 2 f)).
  - symmetry. apply sub_ty_comp, up_sub_comp. intro i. symmetry.
    exact (subst_instantiated_source rho args (var i)).
  - apply up_sub_comp. reflexivity.
Qed.

Lemma equality_independent_points_substitution rho left right g h A B a b M center x e y f :
  sub rho (equality_independent_points left right g h A B a b M center x e y f) =
  equality_independent_points left right g h (sub_ty rho A) (sub_ty rho B) (sub rho a) (sub rho b)
    (sub_ty (up_sub 2 (up_sub 2 rho)) M) (sub rho center) (sub rho x) (sub rho e) (sub rho y) (sub rho f).
Proof.
  unfold equality_independent_points. cbn zeta.
  rewrite !SubstitutionContractions.substitute_con_syntax.
  change (sub_motive rho (ordinary_motive (ePt left g A a))) with
    (ordinary_motive (ePt left g (sub_ty rho A) (sub rho a))).
  change (sub_motive rho (ordinary_motive (ePt right h B b))) with
    (ordinary_motive (ePt right h (sub_ty rho B) (sub rho b))).
  cbn [motive_tel tel_size sub_args map].
  unfold partial_at_a.
  rewrite instantiate_shifted_twice.
  rewrite DependentEqualityFields.instantiate_type_action.
  unfold point_lift,eq_point_data. cbn [sub_args map].
  now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom, subst_wk_ty, sub_wk_ambient.
Qed.
