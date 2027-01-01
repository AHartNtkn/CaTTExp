(* Transport both level-zero fields when the input path is identified. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping
  ConeSubstitution DependentEqualityFields DiagonalIdentityComparison EqualityPointElimination
  EqualityTelescopeFormation PasteSubstitution PostUnaryEqComparison Presupposition
  PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroOverSubstitution
  RelativeZeroSignature RenamingSound RenamingSubstitution ResultTypeFormation SourceSubstitution
  SubstitutionContractions TypedRenaming.
From CaTTExp.Facts Require Import StructureSourceSubstitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.
Local Opaque relative_zero_first_path relative_zero_second_path relative_zero_base_comparison post_unary_eq_comparison.

Definition relative_zero_over_type W X B p a b z e :=
  let h := relative_zero_first_path W X B p a b z in
  let k := relative_zero_second_path W X B p a b z in
  let projected := post_unary_eq_comparison W X B a b h k e p in
  eqT (ty_of (hom_of projected)) (term projected) (relative_zero_base_comparison W X B p a b z).

Lemma relative_zero_over_type_substitution rho W X B p a b z e :
  sub_ty rho (relative_zero_over_type W X B p a b z e) =
  relative_zero_over_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z) (sub rho e).
Proof.
  unfold relative_zero_over_type. cbv zeta. rewrite subst_eqT, <- ty_of_substitution.
  change (sub rho (term (post_unary_eq_comparison W X B a b
    (relative_zero_first_path W X B p a b z) (relative_zero_second_path W X B p a b z) e p))) with
    (term (sub_cel rho (post_unary_eq_comparison W X B a b
      (relative_zero_first_path W X B p a b z) (relative_zero_second_path W X B p a b z) e p))).
  rewrite !post_unary_eq_comparison_substitution, relative_zero_base_comparison_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z true) as first.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z false) as second.
  cbv iota in first, second.
  set (M := fun h k =>
     let c := post_unary_eq_comparison (sub rho W) (sub rho X) (sub rho B)
       (sub rho a) (sub rho b) h k (sub rho e) (sub rho p) in
     eqT (ty_of (hom_of c)) (term c)
       (relative_zero_base_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho p)
         (sub rho a) (sub rho b) (sub rho z))).
  exact (f_equal2 M first second).
Qed.

Theorem relative_zero_over_motive_formed Sigma Gamma W X B p a b z :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  let D := pull X X B p p in let d := diagonal X B p in
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_ty (relative_zero_field_type W X B p a b z :: Gamma)
    (relative_zero_over_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z) (var 0))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type D d z_type.
  destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type) as [l [r base]].
  assert (formed : derivable Sigma (j_ty Gamma (relative_zero_field_type W X B p a b z))).
  { unfold relative_zero_field_type. eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked l)).
    - exact l.
    - exact r. }
  pose proof (RelativeZeroSignature.relative_path_over_formed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type formed base) as over.
  unfold relative_zero_over_type.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (fun i => var (1 + i))
    W X B p a b z true) as left.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution (fun i => var (1 + i))
    W X B p a b z false) as right.
  cbv iota in left, right. rewrite <- !wk_as_sub in left, right.
  pose proof (relative_zero_base_comparison_substitution (fun i => var (1 + i)) W X B p a b z) as comparison.
  rewrite <- !wk_as_sub in comparison.
  now rewrite <- left, <- right, <- comparison.
Qed.

Lemma relative_zero_field_transport_substitution rho W X B p a b z' z e base :
  sub rho (relative_zero_field_transport W X B p a b z' z e base) =
  relative_zero_field_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho z) (sub rho e) (sub rho base).
Proof.
  unfold relative_zero_field_transport.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  unfold RelativeZeroFieldTransport.family, RelativeZeroFieldTransport.A, RelativeZeroFieldTransport.D,
    RelativeZeroFieldTransport.d.
  rewrite relative_zero_field_type_substitution.
  rewrite !sub_wk_ambient.
  cbn [up_sub].
  unfold sub_motive, sub_tel. cbn [tr_motive tr_tel].
  now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Section Both.
Context (W X B p a b z' : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition F := [eq_point_type true 1 A z';A].
Local Definition C := RelativeZeroFieldTransport.family W X B p a b.
Local Definition R := relative_zero_over_type (wk 1 (wk 2 W)) (wk 1 (wk 2 X)) (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (wk 1 (wk 2 a)) (wk 1 (wk 2 b)) (var 2) (var 0).
Local Definition chosen e0 := relative_zero_field_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (wk 2 z') (var 1) (var 0) (wk 2 e0).

Local Lemma chosen_instance z h e0 :
  sub (at_ [h;z]) (chosen e0) = relative_zero_field_transport W X B p a b z' z h e0.
Proof.
  unfold chosen. rewrite relative_zero_field_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;z]).
Qed.

Local Lemma over_instance z h e0 :
  R[^ [e0;h;z]] = relative_zero_over_type W X B p a b z e0.
Proof.
  unfold R. rewrite !wk_add, relative_zero_over_type_substitution.
  cbn [Nat.add]. now rewrite !(SourceSubstitution.subst_args_cancel_wk [e0;h;z]).
Qed.

Definition relative_zero_transported_fields z h e0 r0 : tm * tm :=
  let beta := conb (ordinary_motive (ePt true 1 A z')) C e0 in
  (sub (at_ [h;z]) (chosen e0),
    dependent_equality_second true 1 A z' C R (chosen e0) 1 e0 beta r0 z h).

Local Lemma relative_zero_transport_context_formed Sigma Gamma z h e0 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma h (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_ty Gamma A) /\
  derivable Sigma (j_side (s_gap Eq 1 A)) /\
  derivable Sigma (j_ty (F ++ Gamma) C) /\
  derivable Sigma (j_ty (C :: F ++ Gamma) R) /\
  derivable Sigma (j_tm (F ++ Gamma) (chosen e0) C).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z'_type z_type h_type e0_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z'_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor].
    split; [discriminate|reflexivity]. }
  pose proof (equality_point_argument_action Sigma Gamma true 1 A z' z h
    checked A_type z'_type gap z_type h_type) as action.
  destruct action as [frame _]. fold F in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame z'_type) as z''.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e0_type) as e0'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as local_z.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 (eq_point_type true 1 A z') frame eq_refl) as local_h.
  unfold eq_point_type at 1 in local_h.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 z')) (var 1)))) in local_h.
  rewrite wk_ty_plus, wk_add in local_h.
  cbn [F length] in W', X', B', p', a', b', z'', e0'.
  assert (shifted_A : wk_ty 2 A =
    eqm (wk 2 W) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))
      (thenm (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))
        (wk 2 a) (diagonal (wk 2 X) (wk 2 B) (wk 2 p)))
      (thenm (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))
        (wk 2 b) (diagonal (wk 2 X) (wk 2 B) (wk 2 p)))).
  { unfold A, D, d, wk_ty. rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution,
      !pull_substitution, <- !wk_as_sub. reflexivity. }
  rewrite shifted_A in z'', local_z.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 A) (wk 2 z') (var 1)))) in local_h.
  rewrite shifted_A in local_h.
  unfold wk_ty in e0'.
  rewrite ren_ty_as_sub, relative_zero_field_type_substitution, <- !wk_as_sub in e0'.
  pose proof (relative_zero_field_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) Sigma (F ++ Gamma) (wk 2 z') (var 1) (var 0) (wk 2 e0)
      checked W' X' B' p' a' b' z'' local_z local_h e0') as chosen_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked chosen_type)) as C_type.
  pose proof (relative_zero_over_motive_formed _ _ _ _ _ _ _ _ _
    checked W' X' B' p' a' b' local_z) as R_type.
  change (derivable Sigma (j_ty (C :: F ++ Gamma) R)) in R_type.
  repeat split; assumption.
Qed.

Theorem relative_zero_transported_fields_typed Sigma Gamma z h e0 r0 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma h (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a b z' e0)) ->
  let (e,r) := relative_zero_transported_fields z h e0 r0 in derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z'_type z_type h_type e0_type r0_type.
  destruct (relative_zero_transport_context_formed Sigma Gamma z h e0 checked
    W_type X_type B_type p_type a_type b_type z'_type z_type h_type e0_type)
    as [A_type [gap [C_type [R_type chosen_type]]]].
  pose proof (equality_point_elimination_beta_typed Sigma Gamma true 1 A z' C e0
    A_type z'_type gap C_type) as beta.
  assert (C_cell : derivable Sigma (j_side (s_cells C))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  specialize (beta C_cell).
  unfold eq_point_data, C in beta.
  rewrite RelativeZeroFieldTransport.specialize_field in beta.
  specialize (beta e0_type).
  set (point := refl (inverse_hom 1 A) z') in *.
  assert (C0_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [point;z']])))).
  { unfold C; rewrite RelativeZeroFieldTransport.specialize_field.
    eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (e0_at : derivable Sigma (j_tm Gamma e0 (C[^ [point;z']]))).
  { unfold C; rewrite RelativeZeroFieldTransport.specialize_field. exact e0_type. }
  assert (beta_at : derivable Sigma
    (j_tm Gamma (conb (ordinary_motive (ePt true 1 A z')) C e0)
      (cell Eq 1 (C[^ [point;z']]) (sub (at_ [point;z']) (chosen e0)) e0))).
  { unfold C; rewrite RelativeZeroFieldTransport.specialize_field, chosen_instance. exact beta. }
  assert (r0_at : derivable Sigma (j_tm Gamma r0 (R[^ [e0;point;z']]))).
  { rewrite over_instance. exact r0_type. }
  set (proof_beta := conb (ordinary_motive (ePt true 1 A z')) C e0) in *.
  destruct (dependent_equality_fields_typed true 1 A z' C R (chosen e0)
    Sigma Gamma z h 1 e0 proof_beta r0 checked A_type z'_type gap z_type h_type C_type R_type
    ltac:(discriminate) chosen_type C0_gap e0_at beta_at r0_at) as [first second].
  unfold relative_zero_transported_fields. cbv zeta.
  split.
  - rewrite <- (RelativeZeroFieldTransport.specialize_field W X B p a b h z). exact first.
  - rewrite <- (over_instance z h (sub (at_ [h;z]) (chosen e0))). exact second.
Qed.
Theorem relative_zero_fields_transport_typed Sigma Gamma z h e0 r0 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma h (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a b z' e0)) ->
  exists e r, derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros. destruct (relative_zero_transported_fields z h e0 r0) as [e r] eqn:fields.
  exists e,r.
  pose proof (relative_zero_transported_fields_typed Sigma Gamma z h e0 r0
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as typed.
  now rewrite fields in typed.
Qed.
Local Definition transport_center_first e0 :=
  relative_zero_field_transport W X B p a b z' z' (reflT A z') e0.

Definition relative_zero_transport_with_center z h e0 branch :=
  con (ordinary_motive (ePt true 1 A z')) (R[^ [chosen e0]]) branch [h;z].

Definition relative_zero_transport_with_center_beta e0 branch :=
  conb (ordinary_motive (ePt true 1 A z')) (R[^ [chosen e0]]) branch.

Theorem relative_zero_transport_with_center_typed Sigma Gamma z h e0 branch :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma h (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_tm Gamma branch (relative_zero_over_type W X B p a b z' (transport_center_first e0))) ->
  derivable Sigma (j_tm Gamma (relative_zero_transport_with_center z h e0 branch)
    (relative_zero_over_type W X B p a b z (relative_zero_field_transport W X B p a b z' z h e0))) /\
  derivable Sigma (j_tm Gamma (relative_zero_transport_with_center_beta e0 branch)
    (eqT (relative_zero_over_type W X B p a b z' (transport_center_first e0))
      (relative_zero_transport_with_center z' (reflT A z') e0 branch) branch)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z'_type z_type h_type e0_type branch_type.
  destruct (relative_zero_transport_context_formed Sigma Gamma z h e0 checked
    W_type X_type B_type p_type a_type b_type z'_type z_type h_type e0_type)
    as [A_type [gap [C_type [R_type chosen_type]]]].
  assert (motive_type : derivable Sigma (j_ty (F ++ Gamma) (R[^ [chosen e0]]))).
  { eapply equality_dependent_field_instantiation; eassumption. }
  assert (motive_cells : derivable Sigma (j_side (s_cells (R[^ [chosen e0]])))).
  { eapply derive; [apply r_side|constructor]. unfold R, relative_zero_over_type. discriminate. }
  assert (instance : forall v q, (R[^ [chosen e0]])[^ [q;v]] =
    relative_zero_over_type W X B p a b v (relative_zero_field_transport W X B p a b z' v q e0)).
  { intros. rewrite substitute_dependent_field_instantiation, over_instance, chosen_instance. reflexivity. }
  assert (branch_at : derivable Sigma (j_tm Gamma branch ((R[^ [chosen e0]])[^ eq_point_data 1 A z']))).
  { unfold eq_point_data. now rewrite instance. }
  split.
  - unfold relative_zero_transport_with_center. rewrite <- instance.
    apply equality_point_elimination_typed; assumption.
  - pose proof (equality_point_elimination_beta_typed Sigma Gamma true 1 A z' (R[^ [chosen e0]]) branch
      A_type z'_type gap motive_type motive_cells branch_at) as beta.
    unfold eq_point_data in beta. rewrite instance in beta. exact beta.
Qed.
End Both.

Local Lemma chosen_action rho W X B p a b z' e0 :
  sub (up_sub 2 rho) (chosen W X B p a b z' e0) =
    chosen (sub rho W) (sub rho X) (sub rho B) (sub rho p)
      (sub rho a) (sub rho b) (sub rho z') (sub rho e0).
Proof.
  unfold chosen. rewrite relative_zero_field_transport_substitution, !sub_wk_ambient.
    reflexivity.
Qed.

Local Lemma base_action rho W X B p a b :
  sub_ty rho (A W X B p a b) = A (sub rho W) (sub rho X)
    (sub rho B) (sub rho p) (sub rho a) (sub rho b).
Proof.
  unfold A, D, d. now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Local Lemma first_action rho W X B p a b :
  sub_ty (up_sub 2 rho) (C W X B p a b) =
    C (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b).
Proof.
  unfold C, RelativeZeroFieldTransport.family. rewrite relative_zero_field_type_substitution, !sub_wk_ambient.
    reflexivity.
Qed.

Local Lemma second_action rho W X B p a b :
  sub_ty (up_sub 1 (up_sub 2 rho)) (R W X B p a b) =
    R (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b).
Proof.
  rewrite (sub_ty_ext _ _ (up_sub 3 rho)) by (intro j; apply up_sub_nested).
    unfold R. rewrite !wk_add, relative_zero_over_type_substitution, !sub_wk_ambient, <- !wk_add.
    reflexivity.
Qed.

Local Lemma beta_action rho W X B p a b z' e0 :
    sub rho (conb (ordinary_motive (ePt true 1 (A W X B p a b) z')) (C W X B p a b) e0) =
    conb (ordinary_motive (ePt true 1 (A (sub rho W) (sub rho X) (sub rho B)
      (sub rho p) (sub rho a) (sub rho b)) (sub rho z')))
      (C (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)) (sub rho e0).
Proof.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  change (conb (ordinary_motive (ePt true 1 (sub_ty rho (A W X B p a b)) (sub rho z')))
    (sub_ty (up_sub 2 rho) (C W X B p a b)) (sub rho e0) =
    conb (ordinary_motive (ePt true 1 (A (sub rho W) (sub rho X) (sub rho B)
      (sub rho p) (sub rho a) (sub rho b)) (sub rho z')))
      (C (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)) (sub rho e0)).
  now rewrite base_action, first_action.
Qed.

Lemma relative_zero_transported_fields_substitution rho W X B p a b z' z h e0 r0 :
  let before := relative_zero_transported_fields W X B p a b z' z h e0 r0 in
  (sub rho (fst before), sub rho (snd before)) =
  relative_zero_transported_fields (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho z) (sub rho h) (sub rho e0) (sub rho r0).
Proof.
  unfold relative_zero_transported_fields. cbv zeta. cbn [fst snd].
  rewrite (subst_instantiated_source rho [h;z]), dependent_equality_second_substitution.
  rewrite chosen_action.
  rewrite base_action, first_action, second_action.
  cbn [length sub_args map]. now rewrite beta_action, chosen_action.
Qed.


Lemma relative_zero_transport_beta_substitution rho W X B p a b z' e0 :
  sub rho (relative_zero_field_transport_beta W X B p a b z' e0) =
  relative_zero_field_transport_beta (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho e0).
Proof.
  exact (beta_action rho W X B p a b z' e0).
Qed.

Lemma relative_zero_transport_with_center_substitution rho W X B p a b z' z h e0 branch :
  sub rho (relative_zero_transport_with_center W X B p a b z' z h e0 branch) =
  relative_zero_transport_with_center (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z') (sub rho z) (sub rho h) (sub rho e0) (sub rho branch).
Proof.
  unfold relative_zero_transport_with_center.
  rewrite SubstitutionContractions.substitute_con_syntax.
  change (sub_motive rho (ordinary_motive (ePt true 1 (A W X B p a b) z'))) with
    (ordinary_motive (ePt true 1 (sub_ty rho (A W X B p a b)) (sub rho z'))).
  cbn [motive_tel tel_size].
  rewrite DependentEqualityFields.instantiate_type_action.
  cbn [length sub_args map].
  now rewrite base_action, second_action, chosen_action.
Qed.
