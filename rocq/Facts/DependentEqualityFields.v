(* Eliminate a point equality for a second field depending on a chosen first field. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivity
  ContractionReflexivityTyping EqualityPointElimination Presupposition RenamingSound
  RenamingSyntax RenamingInduction ResultTypeFormation SignatureContextSubstitution SourceSubstitution SubstitutionInduction TermFormation.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution StructureSourceSubstitution SubstitutionContractions.
Import ListNotations.

Local Lemma dependent_field_at_arguments s e C :
  (sub_ty (up_sub 1 (at_ s)) C)[^ [e]] = C[^ e :: s].
Proof.
  rewrite (sub_ty_comp C _ _ (at_ (e :: s))); [reflexivity|].
  intros [|i]; [reflexivity|].
  change (sub (at_ [e]) (up_sub 1 (at_ s) (1 + i)) = at_ (e :: s) (S i)).
  rewrite up_sub_shift.
  exact (SourceSubstitution.subst_args_cancel_wk [e] (at_ s i)).
Qed.

Local Lemma substitute_context_type Sigma Theta Gamma f T :
  definitions_ok Sigma -> typed_substitution_action Sigma Theta Gamma f ->
  derivable Sigma (j_ty Theta T) -> derivable Sigma (j_ty Gamma (sub_ty f T)).
Proof.
  intros checked action T_type.
  pose proof (derivable_substitution_aligned Sigma checked _ T_type Theta Gamma [] f eq_refl action) as image.
  change (derivable Sigma (j_ty Gamma (sub_ty (up_sub 0 f) T))) in image.
  now rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero f)) in image.
Qed.

Local Lemma substitute_dependent_type Sigma Theta Gamma f C R :
  definitions_ok Sigma -> typed_substitution_action Sigma Theta Gamma f ->
  derivable Sigma (j_ty Theta C) -> derivable Sigma (j_ty Gamma (sub_ty f C)) ->
  derivable Sigma (j_ty (C :: Theta) R) ->
  derivable Sigma (j_ty (sub_ty f C :: Gamma) (sub_ty (up_sub 1 f) R)).
Proof.
  intros checked action C_type C'_type R_type.
  pose proof (typed_substitution_action_extend _ _ _ _ _ checked action C_type C'_type) as extended.
  exact (substitute_context_type Sigma _ _ _ _ checked extended R_type).
Qed.

Section Transport.
Context (left : bool) (g : nat) (A : ty) (u : tm) (C R : ty) (first : tm).
Local Definition shape := [eq_point_type left g A u;A].
Local Definition delta := eq_point_data g A u.
Local Definition C0 := C[^ delta].
Local Definition R0 := sub_ty (up_sub 1 (at_ delta)) R.
Local Definition first0 := sub (at_ delta) first.

Definition dependent_equality_center g0 e0 beta r0 :=
  equality_point_transport false g0 C0 e0 first0 beta R0 r0.

Definition dependent_equality_second g0 e0 beta r0 v h :=
  con (ordinary_motive (ePt left g A u)) (R[^ [first]])
    (dependent_equality_center g0 e0 beta r0) [h;v].

Definition dependent_equality_second_beta g0 e0 beta r0 :=
  conb (ordinary_motive (ePt left g A u)) (R[^ [first]])
    (dependent_equality_center g0 e0 beta r0).

Theorem dependent_equality_fields_with_beta_typed Sigma Gamma v h g0 e0 beta r0 :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_ty (shape ++ Gamma) C) ->
  derivable Sigma (j_ty (C :: shape ++ Gamma) R) ->
  R <> star ->
  derivable Sigma (j_tm (shape ++ Gamma) first C) ->
  derivable Sigma (j_side (s_gap Eq g0 C0)) ->
  derivable Sigma (j_tm Gamma e0 C0) ->
  derivable Sigma (j_tm Gamma beta (cell Eq g0 C0 first0 e0)) ->
  derivable Sigma (j_tm Gamma r0 (R[^ e0 :: delta])) ->
  derivable Sigma (j_tm Gamma (sub (at_ [h;v]) first) (C[^ [h;v]])) /\
  derivable Sigma (j_tm Gamma (dependent_equality_second g0 e0 beta r0 v h)
    (R[^ sub (at_ [h;v]) first :: h :: v :: []])) /\
  derivable Sigma (j_tm Gamma (dependent_equality_second_beta g0 e0 beta r0)
    (eqT (R[^ first0 :: delta])
      (dependent_equality_second g0 e0 beta r0 u (refl (inverse_hom g A) u))
      (dependent_equality_center g0 e0 beta r0))).
Proof.
  intros checked A_type u_type gap v_type h_type C_type R_type R_cell first_type gap0 e0_type beta_type r0_type.
  pose proof (equality_point_argument_action Sigma Gamma left g A u v h
    checked A_type u_type gap v_type h_type) as action.
  assert (point_path : derivable Sigma (j_tm Gamma (refl (inverse_hom g A) u)
    (if left then cell Eq g A u u else cell Eq g A u u))).
  { destruct left; apply (refl_at_typed Sigma Gamma g A u u);
    apply reflexivity_cell_formation; try assumption; now apply derivable_side_holds in gap. }
  pose proof (equality_point_argument_action Sigma Gamma left g A u u (refl (inverse_hom g A) u)
    checked A_type u_type gap u_type point_path) as point_action.
  pose proof (substitute_context_type Sigma _ _ _ _ checked point_action C_type) as C0_type.
  pose proof (substitute_dependent_type Sigma _ _ _ _ _ checked point_action C_type C0_type R_type) as R0_type.
  pose proof (derivable_substitution_aligned Sigma checked _ first_type
    (shape ++ Gamma) Gamma [] (at_ [h;v]) eq_refl action) as actual_first.
  pose proof (derivable_substitution_aligned Sigma checked _ first_type
    (shape ++ Gamma) Gamma [] (at_ delta) eq_refl point_action) as center_first.
  cbn [substitution_preserves_at substitute_under app length] in actual_first, center_first.
  rewrite (SourceSubstitution.sub_agree first _ _ (SignatureContextSubstitution.up_sub_zero (at_ [h;v]))),
    (RenamingSyntax.sub_ty_ext C _ _ (SignatureContextSubstitution.up_sub_zero (at_ [h;v]))) in actual_first.
  rewrite (SourceSubstitution.sub_agree first _ _ (SignatureContextSubstitution.up_sub_zero (at_ delta))),
    (RenamingSyntax.sub_ty_ext C _ _ (SignatureContextSubstitution.up_sub_zero (at_ delta))) in center_first.
  split; [exact actual_first|].
  assert (cell_R0 : derivable Sigma (j_side (s_cells (wk_ty 1 R0)))).
  { eapply derive; [apply r_side|constructor]. unfold R0, wk_ty; destruct R; [contradiction|discriminate|discriminate]. }
  assert (cell_R_first : derivable Sigma (j_side (s_cells (R[^ [first]])))).
  { eapply derive; [apply r_side|constructor]. destruct R; [contradiction|discriminate|discriminate]. }
  assert (r0' : derivable Sigma (j_tm Gamma r0 (R0[^ [e0]]))).
  { unfold R0. rewrite dependent_field_at_arguments. exact r0_type. }
  pose proof (equality_point_transport_typed Sigma Gamma false g0 C0 e0 first0 beta R0 r0
    checked C0_type e0_type gap0 R0_type cell_R0 r0' center_first beta_type) as center_second.
  pose proof (equality_dependent_field_instantiation _ _ _ _ _ checked R_type first_type) as R_first_type.
  assert (center : derivable Sigma (j_tm Gamma (dependent_equality_center g0 e0 beta r0)
    ((R[^ [first]])[^ delta]))).
  { rewrite substitute_dependent_field_instantiation.
    unfold dependent_equality_center, R0 in *. now rewrite dependent_field_at_arguments in center_second. }
  split.
  - unfold dependent_equality_second.
    rewrite <- (substitute_dependent_field_instantiation [h;v] first R).
    apply equality_point_elimination_typed; assumption.
  - pose proof (equality_point_elimination_beta_typed Sigma Gamma left g A u (R[^ [first]])
      (dependent_equality_center g0 e0 beta r0) A_type u_type gap R_first_type cell_R_first center) as beta_center.
    fold delta in beta_center. rewrite substitute_dependent_field_instantiation in beta_center.
    exact beta_center.
Qed.

Theorem dependent_equality_fields_typed Sigma Gamma v h g0 e0 beta r0 :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_ty (shape ++ Gamma) C) ->
  derivable Sigma (j_ty (C :: shape ++ Gamma) R) ->
  R <> star ->
  derivable Sigma (j_tm (shape ++ Gamma) first C) ->
  derivable Sigma (j_side (s_gap Eq g0 C0)) ->
  derivable Sigma (j_tm Gamma e0 C0) ->
  derivable Sigma (j_tm Gamma beta (cell Eq g0 C0 first0 e0)) ->
  derivable Sigma (j_tm Gamma r0 (R[^ e0 :: delta])) ->
  derivable Sigma (j_tm Gamma (sub (at_ [h;v]) first) (C[^ [h;v]])) /\
  derivable Sigma (j_tm Gamma (dependent_equality_second g0 e0 beta r0 v h)
    (R[^ sub (at_ [h;v]) first :: h :: v :: []])).
Proof.
  intros.
  enough (derivable Sigma (j_tm Gamma (sub (at_ [h;v]) first) (C[^ [h;v]])) /\
    derivable Sigma (j_tm Gamma (dependent_equality_second g0 e0 beta r0 v h)
      (R[^ sub (at_ [h;v]) first :: h :: v :: []])) /\
    derivable Sigma (j_tm Gamma (dependent_equality_second_beta g0 e0 beta r0)
      (eqT (R[^ first0 :: delta])
        (dependent_equality_second g0 e0 beta r0 u (refl (inverse_hom g A) u))
        (dependent_equality_center g0 e0 beta r0)))) by tauto.
  now apply dependent_equality_fields_with_beta_typed.
Qed.
End Transport.

Local Lemma instantiate_action rho args i :
  sub rho (at_ args i) = sub (at_ (sub_args rho args)) (up_sub (length args) rho i).
Proof. exact (subst_instantiated_source rho args (var i)). Qed.

Local Lemma instantiate_type_action rho args T :
  sub_ty rho (T[^ args]) = (sub_ty (up_sub (length args) rho) T)[^ sub_args rho args].
Proof.
  rewrite (sub_ty_comp T (at_ args) rho (fun i => sub rho (at_ args i))) by reflexivity.
  symmetry. apply sub_ty_comp. intro i. symmetry. apply instantiate_action.
Qed.

Local Lemma instantiate_under_field_action rho args T :
  sub_ty (up_sub 1 rho) (sub_ty (up_sub 1 (at_ args)) T) =
  sub_ty (up_sub 1 (at_ (sub_args rho args))) (sub_ty (up_sub 1 (up_sub (length args) rho)) T).
Proof.
  set (g := fun i => sub rho (at_ args i)).
  rewrite (sub_ty_comp T (up_sub 1 (at_ args)) (up_sub 1 rho) (up_sub 1 g)).
  - symmetry. apply sub_ty_comp, up_sub_comp. intro i. symmetry. apply instantiate_action.
  - apply up_sub_comp. reflexivity.
Qed.

Local Lemma equality_point_data_substitution rho g A u :
  sub_args rho (eq_point_data g A u) = eq_point_data g (sub_ty rho A) (sub rho u).
Proof.
  unfold eq_point_data. cbn [sub_args map].
  now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom.
Qed.

Lemma dependent_equality_second_substitution rho left g A u C R first g0 e0 beta r0 v h :
  sub rho (dependent_equality_second left g A u C R first g0 e0 beta r0 v h) =
  dependent_equality_second left g (sub_ty rho A) (sub rho u) (sub_ty (up_sub 2 rho) C)
    (sub_ty (up_sub 1 (up_sub 2 rho)) R) (sub (up_sub 2 rho) first)
    g0 (sub rho e0) (sub rho beta) (sub rho r0) (sub rho v) (sub rho h).
Proof.
  unfold dependent_equality_second, dependent_equality_center, equality_point_transport.
  rewrite !SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive tr_motive sub_tel tr_tel].
  rewrite (sub_ty_ext (wk_ty 1 (R0 g A u R)) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro i; symmetry; apply up_sub_nested).
  rewrite subst_wk_ty.
  unfold C0, R0, first0, delta.
  rewrite instantiate_type_action, instantiate_under_field_action, instantiate_type_action,
    subst_instantiated_source.
  change (length (eq_point_data g A u)) with 2.
  rewrite !equality_point_data_substitution.
  reflexivity.
Qed.
