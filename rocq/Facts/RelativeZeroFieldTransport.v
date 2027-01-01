(* The level-zero comparison field is stable under an equality of input paths. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CommonStartReflexiveComparison ConeSubstitution DiagonalPathSubstitution
  DiagonalRestrictedLegs EqualityPointElimination EqualityTelescopeFormation PasteSubstitution
  Presupposition ProductProjectionTyping SphereBridgeTyping PullbackFormation RelativeZeroBaseComparison
  RenamingSound RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Definition relative_zero_field_type W X B p a b z :=
  eqq W X a b (relative_zero_first_path W X B p a b z) (relative_zero_second_path W X B p a b z).

Local Lemma relative_zero_path_substitution rho W X B p a b z (first : bool) :
  sub rho (if first then relative_zero_first_path W X B p a b z else relative_zero_second_path W X B p a b z) =
  if first then relative_zero_first_path (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z)
  else relative_zero_second_path (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z).
Proof.
  destruct first; unfold relative_zero_first_path, relative_zero_second_path;
    rewrite CommonStartReflexiveComparison.sub_common_start;
    unfold RelativeZeroBaseComparison.la, RelativeZeroBaseComparison.lb,
      RelativeZeroBaseComparison.ra, RelativeZeroBaseComparison.rb;
    rewrite ?diagonal_restricted_first_substitution, ?diagonal_restricted_second_substitution;
    unfold RelativeZeroBaseComparison.u, RelativeZeroBaseComparison.w,
      RelativeZeroBaseComparison.reflx, RelativeZeroBaseComparison.x,
      RelativeZeroBaseComparison.d, RelativeZeroBaseComparison.q0,
      RelativeZeroBaseComparison.q1, RelativeZeroBaseComparison.D, RelativeZeroBaseComparison.P;
    rewrite !subst_reflT, !subst_thenm, !diagonal_substitution;
    change (sub_ty rho (mapT W (gen (pull_sg X X B p p) 0)))
      with (mapT (sub rho W) (sub rho (gen (pull_sg X X B p p) 0)));
    rewrite !subst_pull_part; reflexivity.
Qed.

Lemma relative_zero_field_type_substitution rho W X B p a b z :
  sub_ty rho (relative_zero_field_type W X B p a b z) =
  relative_zero_field_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z).
Proof.
  unfold relative_zero_field_type. rewrite subst_eqq.
  pose proof (relative_zero_path_substitution rho W X B p a b z true) as first.
  pose proof (relative_zero_path_substitution rho W X B p a b z false) as second.
  cbv iota in first, second. now rewrite first, second.
Qed.

Section Transport.
Context (W X B p a b : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition family := relative_zero_field_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (wk 2 b) (var 1).

Definition relative_zero_field_transport z' z e base :=
  con (ordinary_motive (ePt true 1 A z')) family base [e;z].

Local Lemma specialize_field e z :
  family[^ [e;z]] = relative_zero_field_type W X B p a b z.
Proof.
  unfold family.
  rewrite relative_zero_field_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [e;z]).
Qed.

Local Lemma relative_zero_field_transport_family_formed Sigma Gamma z' :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) ->
  derivable Sigma (j_ty ([eq_point_type true 1 A z';A] ++ Gamma) family).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z'_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z'_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor].
    split; [discriminate|reflexivity]. }
  assert (contracted : telescope_contracts Sigma Gamma (ePt true 1 A z')
    [eq_point_type true 1 A z';A] (eq_point_data 1 A z')).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma z' A;j_side (s_gap Eq 1 A)]
        [eq_point_type true 1 A z';A] (eq_point_data 1 A z') (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  set (Gamma' := [eq_point_type true 1 A z';A] ++ Gamma) in *.
  assert (family_type : derivable Sigma (j_ty Gamma' family)).
  { pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame W_type) as W'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame X_type) as X'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame B_type) as B'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame p_type) as p'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame a_type) as a'.
    pose proof (weaken_typed_term_aligned _ _ [eq_point_type true 1 A z';A] _ _ checked frame b_type) as b'.
    pose proof (variable_derivable Sigma Gamma' 1 A frame eq_refl) as internal_z.
    unfold A, D, d, wk_ty in internal_z.
    rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
      <- !wk_as_sub in internal_z.
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
      checked W' X' B' p' a' b' internal_z) as [l [r _]].
    unfold family, relative_zero_field_type.
    eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked l)).
    - exact l.
    - exact r. }
  exact family_type.
Qed.

Theorem relative_zero_field_transport_typed Sigma Gamma z' z e base :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z' A) -> derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma e (eqT A z' z)) ->
  derivable Sigma (j_tm Gamma base (relative_zero_field_type W X B p a b z')) ->
  derivable Sigma (j_tm Gamma (relative_zero_field_transport z' z e base)
    (relative_zero_field_type W X B p a b z)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z'_type z_type e_type base_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z'_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  pose proof (relative_zero_field_transport_family_formed Sigma Gamma z'
    checked W_type X_type B_type p_type a_type b_type z'_type) as family_type.
  unfold relative_zero_field_transport. rewrite <- (specialize_field e z).
  apply equality_point_elimination_typed; try assumption.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - unfold eq_point_data. now rewrite specialize_field.
Qed.
Definition relative_zero_field_transport_beta z base :=
  conb (ordinary_motive (ePt true 1 A z)) family base.

Theorem relative_zero_field_transport_beta_typed Sigma Gamma z base :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma base (relative_zero_field_type W X B p a b z)) ->
  derivable Sigma (j_tm Gamma (relative_zero_field_transport_beta z base)
    (eqT (relative_zero_field_type W X B p a b z)
      (relative_zero_field_transport z z (reflT A z) base) base)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type base_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z_type)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  pose proof (relative_zero_field_transport_family_formed Sigma Gamma z
    checked W_type X_type B_type p_type a_type b_type z_type) as family_type.
  assert (cells : derivable Sigma (j_side (s_cells family))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (base_at : derivable Sigma (j_tm Gamma base (family[^ eq_point_data 1 A z]))).
  { unfold eq_point_data. now rewrite specialize_field. }
  pose proof (equality_point_elimination_beta_typed Sigma Gamma true 1 A z family base
    A_type z_type gap family_type cells base_at) as beta.
  unfold eq_point_data in beta.
  rewrite specialize_field in beta.
  exact beta.
Qed.
End Transport.

Section FromPath.
Context (W X B p a : tm).
Local Definition D' := pull X X B p p.
Local Definition d' := diagonal X B p.
Local Definition start := thenm W X D' a d'.
Local Definition Bpath := mapT W X.
Local Definition pm := DiagonalRetractionPasting.post.
Local Definition transport_motive :=
  relative_zero_field_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (var 1)
    (pm (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p)) (wk 2 a) (var 1)
      (diagonal (wk 2 X) (wk 2 B) (wk 2 p)) (var 0)).

Lemma relative_zero_transport_motive_substitution rho :
  sub_ty (up_sub 2 rho) transport_motive =
  relative_zero_field_type (wk 2 (sub rho W)) (wk 2 (sub rho X)) (wk 2 (sub rho B))
    (wk 2 (sub rho p)) (wk 2 (sub rho a)) (var 1)
    (pm (wk 2 (sub rho W)) (wk 2 (sub rho X))
      (pull (wk 2 (sub rho X)) (wk 2 (sub rho X)) (wk 2 (sub rho B))
        (wk 2 (sub rho p)) (wk 2 (sub rho p))) (wk 2 (sub rho a)) (var 1)
      (diagonal (wk 2 (sub rho X)) (wk 2 (sub rho B)) (wk 2 (sub rho p))) (var 0)).
Proof.
  unfold transport_motive, pm. rewrite relative_zero_field_type_substitution.
  unfold DiagonalRetractionPasting.post at 1.
  rewrite DiagonalPathSubstitution.post_equation_substitution, pull_substitution, diagonal_substitution.
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma path_motive_specialize h b :
  transport_motive[^ [h;b]] =
    relative_zero_field_type W X B p a b (pm W X D' a b d' h).
Proof.
  unfold transport_motive, pm. rewrite relative_zero_field_type_substitution.
  unfold DiagonalRetractionPasting.post at 1.
  rewrite DiagonalPathSubstitution.post_equation_substitution.
  rewrite pull_substitution, diagonal_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;b]).
Qed.

Definition relative_zero_first_field_eliminator b h base :=
  con (ordinary_motive (ePt true 1 Bpath a)) transport_motive base [h;b].

Theorem relative_zero_first_field_eliminator_typed Sigma Gamma b h base :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma base
    (relative_zero_field_type W X B p a a (pm W X D' a a d' (reflT (mapT W X) a)))) ->
  derivable Sigma (j_tm Gamma (relative_zero_first_field_eliminator b h base)
    (relative_zero_field_type W X B p a b (pm W X D' a b d' h))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type base_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as Bpath_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D' in D_type. fold D' d' in d_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 Bpath))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  assert (contracted : telescope_contracts Sigma Gamma (ePt true 1 Bpath a)
    [eq_point_type true 1 Bpath a;Bpath] (eq_point_data 1 Bpath a)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma Bpath;j_tm Gamma a Bpath;j_side (s_gap Eq 1 Bpath)]
        [eq_point_type true 1 Bpath a;Bpath] (eq_point_data 1 Bpath a) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  set (F := [eq_point_type true 1 Bpath a;Bpath]).
  set (Gamma' := F ++ Gamma).
  fold F Gamma' in frame.
  assert (motive_type : derivable Sigma (j_ty Gamma' transport_motive)).
  { pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame D_type) as D''.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame d_type) as d''.
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
    pose proof (variable_derivable Sigma Gamma' 1 Bpath frame eq_refl) as b'.
    pose proof (variable_derivable Sigma Gamma' 0 (eq_point_type true 1 Bpath a) frame eq_refl) as h'.
    unfold eq_point_type at 1 in h'.
    change (derivable Sigma (j_tm Gamma' (var 0)
      (cell Eq 1 (wk_ty 1 (wk_ty 1 Bpath)) (wk 1 (wk 1 a)) (var 1)))) in h'.
    rewrite wk_ty_plus, wk_add in h'.
    pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' D'' a' b' h' d'') as z'.
    cbn [F length] in z'.
    rewrite (wk_as_sub 2 D'), (wk_as_sub 2 d') in z'.
    unfold D', d' in z'.
    rewrite pull_substitution, diagonal_substitution, <- !wk_as_sub in z'.
    cbn [F length] in W', X', B', p', a', b'.
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
      checked W' X' B' p' a' b' z') as [l [r _]].
    unfold transport_motive, relative_zero_field_type.
    eapply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked l)).
    - exact l.
    - exact r. }
  unfold relative_zero_first_field_eliminator.
  rewrite <- (path_motive_specialize h b).
  apply (equality_point_elimination_typed Sigma Gamma true 1 Bpath a b h transport_motive); try assumption.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - unfold eq_point_data. rewrite path_motive_specialize. exact base_type.
Qed.
End FromPath.
