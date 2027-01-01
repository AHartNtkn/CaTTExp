(* Normalize transport of a carrier comparison by moving its projected boundaries. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalRetractionPasting EqualityEndpointTransport EqualityEndpointTransportPointCenter
  EqualityActionComputation EqualityEndpointTransportActions EqualityPathTransport SquareResultCongruence ContractionReflexivityTyping EqualityPointElimination EqualityTelescopeFormation PasteSubstitution
  PullbackFormation RelativeZeroFieldTransport RelativeZeroOverTransport RelativeZeroProjectionBeta
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Normalize.
Context (W X B p a b z0 field : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition A := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition U := eqm W X a b.
Local Definition leg first := normalized_projection first W X B p a b.
Local Definition leg_id first := reflT U (leg first z0).

Definition normalized_leg_change first z lambda :=
  normalized_projection_transport first W X B p a b (leg first z0) z0 z lambda (leg_id first).

Definition normalized_leg_beta first :=
  normalized_projection_transport_beta first W X B p a b (leg first z0) z0 (leg_id first).

Lemma normalized_leg_change_with_beta Sigma Gamma first z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma lambda (eqT A z0 z)) ->
  derivable Sigma (j_tm Gamma (normalized_leg_change first z lambda)
    (eqq W X a b (leg first z) (leg first z0))) /\
  derivable Sigma (j_tm Gamma (normalized_leg_beta first)
    (eqT (eqq W X a b (leg first z0) (leg first z0))
      (normalized_leg_change first z0 (reflT A z0)) (leg_id first))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type.
  pose proof (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma first W X B p a b z0
    checked W_type X_type B_type p_type a_type b_type z0_type) as leg_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked leg_type)) as U_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type leg_type) as identity_type.
  exact (normalized_projection_transport_with_beta_typed first W X B p a b (leg first z0) Sigma Gamma
    z0 z lambda (leg_id first) checked W_type X_type B_type p_type a_type b_type leg_type
    z0_type z_type lambda_type identity_type).
Qed.

Definition normalized_field_transport z lambda :=
  equality_endpoint_transport 1 U (leg true z0) (leg false z0) (leg true z) (leg false z) field
    (normalized_leg_change true z lambda) (normalized_leg_change false z lambda).

Lemma normalized_field_transport_typed Sigma Gamma z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma lambda (eqT A z0 z)) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma (normalized_field_transport z lambda) (relative_zero_field_type W X B p a b z)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type.
  assert (leg_type : forall which q, derivable Sigma (j_tm Gamma q A) ->
    derivable Sigma (j_tm Gamma (leg which q) U)).
  { intros which q q_type. exact (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b q
      checked W_type X_type B_type p_type a_type b_type q_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (leg_type true z0 z0_type))) as U_type.
  assert (gap_U : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (normalized_leg_change_with_beta Sigma Gamma true z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as [left _].
  destruct (normalized_leg_change_with_beta Sigma Gamma false z lambda
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type) as [right _].
  exact (equality_endpoint_transport_typed Sigma Gamma 1 U (leg true z0) (leg false z0) (leg true z) (leg false z)
    field (normalized_leg_change true z lambda) (normalized_leg_change false z lambda)
    checked U_type gap_U (leg_type true z0 z0_type) (leg_type false z0 z0_type)
    (leg_type true z z_type) (leg_type false z z_type) field_type left right).
Qed.

Local Definition refl_z := reflT A z0.
Local Definition l0 := leg true z0.
Local Definition r0 := leg false z0.
Local Definition change_l := normalized_leg_change true z0 refl_z.
Local Definition change_r := normalized_leg_change false z0 refl_z.
Local Definition S := relative_zero_field_type W X B p a b z0.
Local Definition move := equality_endpoint_transport 1 U l0 r0 l0 r0 field.
Local Definition before := relative_zero_field_transport W X B p a b z0 z0 refl_z field.
Definition normalized_field_transport_reflexivity :=
  equality_endpoint_transport_point_center 1 U l0 r0 field change_l change_r
    (normalized_leg_beta true) (normalized_leg_beta false).
Local Definition normalize_center :=
  equality_path_rebase false 1 S before field (move change_l change_r)
    (relative_zero_field_transport_beta W X B p a b z0 field) normalized_field_transport_reflexivity.

Theorem normalized_field_transport_reflexivity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  derivable Sigma (j_tm Gamma field S) ->
  derivable Sigma (j_tm Gamma normalized_field_transport_reflexivity (eqT S (move change_l change_r) field)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type field_type.
  assert (leg_type : forall which, derivable Sigma (j_tm Gamma (leg which z0) U)).
  { intro which. exact (RelativeZeroProjectionBeta.normalized_projection_typed Sigma Gamma which W X B p a b z0
      checked W_type X_type B_type p_type a_type b_type z0_type). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (leg_type true))) as U_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as A_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type z0_type) as z_refl.
  destruct (normalized_leg_change_with_beta Sigma Gamma true z0 refl_z
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type z_refl) as [left left_beta].
  destruct (normalized_leg_change_with_beta Sigma Gamma false z0 refl_z
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type z_refl) as [right right_beta].
  exact (equality_endpoint_transport_point_center_typed 1 U l0 r0 field Sigma Gamma change_l change_r
    (normalized_leg_beta true) (normalized_leg_beta false)
    checked U_type U_gap (leg_type true) (leg_type false) field_type left right left_beta right_beta).
Qed.

Local Lemma normalize_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 A) ->
  derivable Sigma (j_tm Gamma field S) ->
  derivable Sigma (j_tm Gamma normalize_center (eqT S before (move change_l change_r))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type field_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as A_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked field_type)) as S_type.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 S)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type z0_type) as z_refl.
  pose proof (relative_zero_field_transport_typed W X B p a b Sigma Gamma z0 z0 refl_z field
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type z_refl field_type) as source.
  pose proof (relative_zero_field_transport_beta_typed W X B p a b Sigma Gamma z0 field
    checked W_type X_type B_type p_type a_type b_type z0_type field_type) as source_beta.
  pose proof (normalized_field_transport_reflexivity_typed Sigma Gamma checked
    W_type X_type B_type p_type a_type b_type z0_type field_type) as beta_type.
  pose proof (normalized_field_transport_typed Sigma Gamma z0 refl_z
    checked W_type X_type B_type p_type a_type b_type z0_type z0_type z_refl field_type) as target.
  assert (shape : forall l r, eqT S l r = cell Eq 1 S l r) by reflexivity.
  rewrite shape in source_beta,beta_type |- *.
  exact (equality_path_rebase_typed Sigma Gamma false 1 S before field (move change_l change_r)
    (relative_zero_field_transport_beta W X B p a b z0 field) normalized_field_transport_reflexivity checked
    S_type S_gap source field_type target source_beta beta_type).
Qed.
End Normalize.

Lemma normalized_leg_change_substitution rho first W X B p a b z0 z lambda :
  sub rho (normalized_leg_change W X B p a b z0 first z lambda) =
  normalized_leg_change (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) first (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_leg_change, leg_id, leg, U.
  now rewrite normalized_projection_transport_substitution, normalized_projection_substitution,
    subst_reflT, subst_eqm, normalized_projection_substitution.
Qed.

Lemma normalized_field_transport_substitution rho W X B p a b z0 field z lambda :
  sub rho (normalized_field_transport W X B p a b z0 field z lambda) =
  normalized_field_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho field) (sub rho z) (sub rho lambda).
Proof.
  unfold normalized_field_transport, leg, U.
  now rewrite equality_endpoint_transport_substitution, subst_eqm, !normalized_projection_substitution,
    !normalized_leg_change_substitution.
Qed.

Section PathContext.
Context (W X B p a b z0 : tm).
Local Definition Z0 := pull X X B p p.
Local Definition d0 := diagonal X B p.
Local Definition Z2 := pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p).
Local Definition d2 := diagonal (wk 2 X) (wk 2 B) (wk 2 p).
Local Definition AZ := eqm W Z0 (thenm W X Z0 a d0) (thenm W X Z0 b d0).
Local Definition open_AZ := eqm (wk 2 W) Z2 (thenm (wk 2 W) (wk 2 X) Z2 (wk 2 a) d2)
  (thenm (wk 2 W) (wk 2 X) Z2 (wk 2 b) d2).
Definition diagonal_path_equality_context := [eq_point_type true 1 AZ z0;AZ].

Lemma diagonal_path_equality_context_arguments Sigma Gamma :
  definitions_ok Sigma ->
  let F := diagonal_path_equality_context ++ Gamma in
  derivable Sigma (j_ctx F) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 AZ) ->
  derivable Sigma (j_tm F (wk 2 W) star) /\
  derivable Sigma (j_tm F (wk 2 X) star) /\
  derivable Sigma (j_tm F (wk 2 B) star) /\
  derivable Sigma (j_tm F (wk 2 p) (mapT (wk 2 X) (wk 2 B))) /\
  derivable Sigma (j_tm F (wk 2 a) (mapT (wk 2 W) (wk 2 X))) /\
  derivable Sigma (j_tm F (wk 2 b) (mapT (wk 2 W) (wk 2 X))) /\
  derivable Sigma (j_tm F (wk 2 z0) open_AZ) /\
  derivable Sigma (j_tm F (var 1) open_AZ) /\
  derivable Sigma (j_tm F (var 0) (eqT open_AZ (wk 2 z0) (var 1))).
Proof.
  intros checked F frame W_type X_type B_type p_type a_type b_type z0_type.
  Local Abbreviation E0 := diagonal_path_equality_context.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ E0 _ _ checked frame z0_type) as z0'.
  pose proof (variable_derivable Sigma F 1 AZ frame eq_refl) as z'.
  pose proof (variable_derivable Sigma F 0 _ frame eq_refl) as lambda'.
  change (derivable Sigma (j_tm F (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 AZ)) (wk 1 (wk 1 z0)) (var 1)))) in lambda'.
  rewrite wk_ty_plus, wk_add in lambda'.
  cbn [E0 length] in W',X',B',p',a',b',z0'.
  unfold AZ,Z0,d0,wk_ty in z0',z',lambda'.
  rewrite !ren_ty_as_sub, !subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    <- !wk_as_sub in z0',z',lambda'.
  unfold wk_ty in p',a',b'.
  rewrite !ren_ty_as_sub in p',a',b'.
  assert (map_action : forall x y,
    sub_ty (fun i => var (2+i)) (mapT x y) = mapT (wk 2 x) (wk 2 y)).
  { intros x y. change (mapT (sub (fun i => var (2+i)) x) (sub (fun i => var (2+i)) y) = mapT (wk 2 x) (wk 2 y)).
    now rewrite <- !wk_as_sub. }
  rewrite map_action in p',a',b'.
  repeat split; assumption.
Qed.
End PathContext.

Section Comparison.
Context (W X B p a b z0 field : tm).
Local Definition Z := pull X X B p p.
Local Definition dz := diagonal X B p.
Local Definition T := eqm W Z (thenm W X Z a dz) (thenm W X Z b dz).
Local Definition E := [eq_point_type true 1 T z0;T].
Local Definition result z lambda :=
  eqT (relative_zero_field_type W X B p a b z)
    (relative_zero_field_transport W X B p a b z0 z lambda field)
    (normalized_field_transport W X B p a b z0 field z lambda).
Local Definition motive :=
  eqT (relative_zero_field_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (var 1))
    (relative_zero_field_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
      (wk 2 z0) (var 1) (var 0) (wk 2 field))
    (normalized_field_transport (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
      (wk 2 z0) (wk 2 field) (var 1) (var 0)).

Definition relative_zero_transport_normalization z lambda :=
  con (ordinary_motive (ePt true 1 T z0)) motive (normalize_center W X B p a b z0 field) [lambda;z].

Local Lemma motive_at z lambda : motive[^ [lambda;z]] = result z lambda.
Proof.
  unfold motive,result.
  rewrite subst_eqT, relative_zero_field_type_substitution, relative_zero_field_transport_substitution,
    normalized_field_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [lambda;z]).
Qed.

Theorem relative_zero_transport_normalization_typed Sigma Gamma z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma (relative_zero_transport_normalization z lambda) (result z lambda)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type field_type.
  assert (T_type : derivable Sigma (j_ty Gamma T))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true 1 T z0 z lambda
    checked T_type z0_type gap z_type lambda_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  destruct (diagonal_path_equality_context_arguments W X B p a b z0 Sigma Gamma
    checked frame W_type X_type B_type p_type a_type b_type z0_type)
    as (W' & X' & B' & p' & a' & b' & z0' & z' & lambda').
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame field_type) as field'.
  cbn [E length] in field'. unfold wk_ty in field'.
  rewrite ren_ty_as_sub, relative_zero_field_type_substitution, <- !wk_as_sub in field'.
  pose proof (relative_zero_field_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
    Sigma (E ++ Gamma) (wk 2 z0) (var 1) (var 0) (wk 2 field)
    checked W' X' B' p' a' b' z0' z' lambda' field') as actual.
  pose proof (normalized_field_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)
    (wk 2 z0) (wk 2 field) Sigma (E ++ Gamma) (var 1) (var 0)
    checked W' X' B' p' a' b' z0' z' lambda' field') as normalized.
  assert (motive_type : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap; [|exact actual|exact normalized].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked actual)). }
  assert (motive_cells : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (center : derivable Sigma (j_tm Gamma (normalize_center W X B p a b z0 field)
    (motive[^ eq_point_data 1 T z0]))).
  { unfold eq_point_data. rewrite motive_at.
    exact (normalize_center_typed W X B p a b z0 field Sigma Gamma checked
      W_type X_type B_type p_type a_type b_type z0_type field_type). }
  unfold relative_zero_transport_normalization. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
Definition relative_zero_transport_normalization_beta :=
  conb (ordinary_motive (ePt true 1 T z0)) motive (normalize_center W X B p a b z0 field).

Lemma relative_zero_transport_normalization_beta_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  let refl0 := reflT T z0 in
  derivable Sigma (j_tm Gamma relative_zero_transport_normalization_beta
    (eqT (result z0 refl0) (relative_zero_transport_normalization z0 refl0) (normalize_center W X B p a b z0 field))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type field_type refl0.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0_type)) as T_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type z0_type) as refl_type.
  pose proof (relative_zero_transport_normalization_typed Sigma Gamma z0 refl0 checked
    W_type X_type B_type p_type a_type b_type z0_type z0_type refl_type field_type) as actual.
  unfold relative_zero_transport_normalization in actual.
  pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ actual) as beta_typed.
  unfold eq_point_data in beta_typed. rewrite motive_at in beta_typed. exact beta_typed.
Qed.
End Comparison.

Lemma normalized_field_transport_reflexivity_substitution rho W X B p a b z0 field :
  sub rho (normalized_field_transport_reflexivity W X B p a b z0 field) =
  normalized_field_transport_reflexivity (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho field).
Proof.
  unfold normalized_field_transport_reflexivity, normalized_leg_beta, change_l, change_r, U, l0, r0, leg_id, leg,refl_z,A,D,d.
  rewrite equality_endpoint_transport_point_center_substitution.
  rewrite !normalized_projection_transport_beta_substitution, !normalized_leg_change_substitution.
  now rewrite !subst_reflT, !subst_eqm, !normalized_projection_substitution, !subst_thenm,
    !diagonal_substitution, !pull_substitution.
Qed.

Lemma relative_zero_transport_normalization_substitution rho W X B p a b z0 field z lambda :
  sub rho (relative_zero_transport_normalization W X B p a b z0 field z lambda) =
  relative_zero_transport_normalization (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)
    (sub rho b) (sub rho z0) (sub rho field) (sub rho z) (sub rho lambda).
Proof.
  unfold relative_zero_transport_normalization.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  change (sub_motive rho (ordinary_motive (ePt true 1 (T W X B p a b) z0))) with
    (ordinary_motive (ePt true 1 (sub_ty rho (T W X B p a b)) (sub rho z0))).
  unfold motive, T,D,d.
  rewrite subst_eqT, relative_zero_field_type_substitution, relative_zero_field_transport_substitution,
    normalized_field_transport_substitution, !sub_wk_ambient.
  unfold normalize_center,S,before,move,change_l,change_r,U,l0,r0,leg,refl_z,A,D,d.
  rewrite equality_path_rebase_substitution, EqualityEndpointTransport.equality_endpoint_transport_substitution.
  rewrite normalized_field_transport_reflexivity_substitution, relative_zero_transport_beta_substitution.
  rewrite relative_zero_field_type_substitution,
    !relative_zero_field_transport_substitution, !normalized_leg_change_substitution, !subst_reflT,
    !subst_eqm, !normalized_projection_substitution, !subst_thenm, !diagonal_substitution, !pull_substitution.
  f_equal.
  unfold Z. now rewrite pull_substitution.
Qed.

Lemma normalized_leg_beta_substitution rho W X B p a b z0 which :
  sub rho (normalized_leg_beta W X B p a b z0 which) =
  normalized_leg_beta (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) which.
Proof.
  unfold normalized_leg_beta,leg_id,U,leg.
  now rewrite normalized_projection_transport_beta_substitution, subst_reflT, subst_eqm, !normalized_projection_substitution.
Qed.

Section MoveCongruence.
Context (W X B p a b z0 z : tm) (which : bool).
Local Definition C := T W X B p a b.
Local Definition U0 := eqm W X a b.
Local Definition domain := eqT C z0 z.
Local Definition range := eqq W X a b
  (normalized_projection which W X B p a b z) (normalized_projection which W X B p a b z0).
Local Definition leg_move := normalized_leg_change W X B p a b z0 which z.
Local Definition lifted_move :=
  normalized_leg_change (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z0) which (wk 1 z) (var 0).

Definition normalized_leg_change_congruence f h c :=
  square_result_congruence 1 domain range lifted_move f h c.

Local Lemma lifted_move_at q : lifted_move[! [q]] = leg_move q.
Proof.
  unfold lifted_move,leg_move. rewrite normalized_leg_change_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
Qed.

Theorem normalized_leg_change_congruence_typed Sigma Gamma f h c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 C) ->
  derivable Sigma (j_tm Gamma z C) ->
  derivable Sigma (j_tm Gamma f domain) ->
  derivable Sigma (j_tm Gamma h domain) ->
  derivable Sigma (j_tm Gamma c (eqT domain f h)) ->
  derivable Sigma (j_tm Gamma (normalized_leg_change_congruence f h c) (eqT range (leg_move f) (leg_move h))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z0_type z_type f_type h_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as domain_type.
  assert (frame : derivable Sigma (j_ctx (domain :: Gamma))) by now apply reflexivity_context_extend.
  assert (domain_gap : derivable Sigma (j_side (s_gap Eq 1 domain)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame b_type) as b'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame z0_type) as z0'.
  pose proof (weaken_typed_term_aligned _ _ [domain] _ _ checked frame z_type) as z'.
  pose proof (variable_derivable Sigma (domain :: Gamma) 0 domain frame eq_refl) as path'.
  cbn [length] in z0',z',path'.
  change (derivable Sigma (j_tm (domain :: Gamma) (var 0) (wk_ty 1 domain))) in path'.
  unfold wk_ty,domain,C,T,Z,dz in z0',z',path'.
  rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, ?pull_substitution, <- !wk_as_sub in z0',z'.
  rewrite ren_ty_as_sub, subst_eqT, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in path'.
  destruct (normalized_leg_change_with_beta (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) Sigma (domain :: Gamma) which (wk 1 z) (var 0)
    checked W' X' B' p' a' b' z0' z' path') as [app _].
  assert (move_type : derivable Sigma (j_tm (domain :: Gamma) lifted_move (wk_ty 1 range))).
  { unfold wk_ty,range. rewrite ren_ty_as_sub, subst_eqq, !normalized_projection_substitution, <- !wk_as_sub. exact app. }
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma which z f
    checked W_type X_type B_type p_type a_type b_type z0_type z_type f_type) as [move_f _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked move_f)) as range_type.
  assert (guard : forall t, derivable Sigma (j_tm Gamma t range) -> derivable Sigma (j_tm Gamma (reflT range t) (eqT range t t)))
    by (intros; eapply formed_higher_reflexivity_typed; eassumption).
  change (derivable Sigma (j_tm Gamma c (eqT domain f h))) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 domain range lifted_move f h c
    checked domain_type range_type domain_gap guard move_type f_type h_type c_type) as result.
  now rewrite !lifted_move_at in result.
Qed.
End MoveCongruence.
