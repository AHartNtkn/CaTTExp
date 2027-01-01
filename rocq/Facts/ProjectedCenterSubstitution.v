(* Substitution of the transport and difference comparisons used at a reflexive centre. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityActionComputation EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination EqualityTargetTransportLaws EqualityTransportDifferenceSubstitution
  FixedEndpointPathChange PrescribedComparisonCenter PrescribedOverTransport ProjectedPairReflexiveCenter DependentPointPair DependentPointPairBetaSubstitution ContractionReflexivityTyping RenamingSyntax
  SignatureContextSubstitution SourceSubstitution SubstitutionContractions UnaryComparedFieldsCenter UnaryPostComparisonSubstitution UnaryPostWhiskSyntax UnaryPostWhiskTemplate NamedTermSubstitution PostcompositionSubstitution.
Import ListNotations.
Local Opaque postc.

Local Lemma fixed_endpoint_path_change_substitution rho fixed_start left g A u v w r p q c :
  sub rho (fixed_endpoint_path_change fixed_start left g A u v w r p q c) =
  fixed_endpoint_path_change fixed_start left g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w)
    (sub rho r) (sub rho p) (sub rho q) (sub rho c).
Proof.
  unfold fixed_endpoint_path_change,FixedEndpointPathChange.body,FixedEndpointPathChange.before,
    FixedEndpointPathChange.after,fixed_endpoint_at.
  rewrite constant_result_congruence_substitution, fixed_endpoint_transport_substitution,
    subst_wk_ty,!sub_wk_ambient.
  now destruct left,fixed_start.
Qed.

Local Lemma prescribed_over_center_substitution rho left g A0 B0 a a' b b' F x z r :
  sub rho (PrescribedOverTransport.center left g A0 B0 a a' b b' F x z r) =
  PrescribedOverTransport.center left g (sub_ty rho A0) (sub_ty rho B0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b') (sub (up_sub 1 rho) F) (sub rho x) (sub rho z) (sub rho r).
Proof.
  unfold PrescribedOverTransport.center,PrescribedOverTransport.center_target,
    PrescribedOverTransport.center_after,PrescribedOverTransport.center_path,
    PrescribedOverTransport.center_moved,PrescribedOverTransport.center_posted,
    PrescribedOverTransport.posted_identity,PrescribedOverTransport.identity,
    PrescribedOverTransport.moved,PrescribedOverTransport.target,PrescribedOverTransport.posted,
    PrescribedOverTransport.image,PrescribedOverTransport.fibre.
  rewrite !equality_path_rebase_substitution, !fixed_endpoint_transport_substitution,
    fixed_endpoint_path_change_substitution, !equality_point_transport_beta_substitution,
    equality_point_transport_substitution, constant_result_beta_substitution,
    !subst_reflT, !ConeSubstitution.refl_hom_substitution, !subst_inverse_hom.
  destruct left; rewrite !constant_result_congruence_substitution.
  all: rewrite !subst_instantiated_source; cbn [sub_args map length].
  all: unfold PrescribedOverTransport.family.
  all: rewrite ?ConeSubstitution.refl_hom_substitution, ?subst_inverse_hom.
  all: assert (cell_sub : forall tau T u v, sub_ty tau (cell Eq g T u v) =
    cell Eq g (sub_ty tau T) (sub tau u) (sub tau v)) by reflexivity.
  all: rewrite !cell_sub, ?subst_instantiated_source; cbn [sub_args map length].
  all: unfold eq_point_type; rewrite ?cell_sub, ?subst_wk_ty, ?sub_wk_ambient.
  all: unfold PrescribedOverTransport.A, PrescribedOverTransport.B, PrescribedOverTransport.image.
  all: rewrite ?subst_instantiated_source, ?cell_sub; cbn [sub_args map length].
  all: rewrite ?subst_wk_ty, ?sub_wk_ambient.
  all: reflexivity.
Qed.

Lemma prescribed_over_agreement_substitution rho left g A0 B0 a a' b b' F x z r y h :
  sub rho (prescribed_over_transport_agrees left g A0 B0 a a' b b' F x z r y h) =
  prescribed_over_transport_agrees left g (sub_ty rho A0) (sub_ty rho B0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b') (sub (up_sub 1 rho) F) (sub rho x) (sub rho z) (sub rho r)
    (sub rho y) (sub rho h).
Proof.
  unfold prescribed_over_transport_agrees.
  rewrite SubstitutionContractions.substitute_con_syntax. cbn [motive_tel tel_size sub_motive tr_motive sub_tel tr_tel sub_args map].
  rewrite prescribed_over_center_substitution.
  unfold PrescribedOverTransport.motive, PrescribedOverTransport.F2.
  rewrite PrescribedOverTransport.prescribed_over_transport_type_substitution, !subst_wk_ty, !sub_wk_ambient.
  assert (commute : forall t,
    sub (up_sub 1 (up_sub 2 rho)) (sub (up_sub 1 PrescribedOverTransport.shift) t) =
    sub (up_sub 1 PrescribedOverTransport.shift) (sub (up_sub 1 rho) t)).
  { intro t. transitivity (sub (fun i => sub (up_sub 1 PrescribedOverTransport.shift) (up_sub 1 rho i)) t).
    - apply sub_tm_comp. intros [|i]; [reflexivity|].
      change (sub (up_sub 1 (up_sub 2 rho)) (up_sub 1 PrescribedOverTransport.shift (1+i)) =
        sub (up_sub 1 PrescribedOverTransport.shift) (up_sub 1 rho (1+i))).
      rewrite !up_sub_shift. unfold PrescribedOverTransport.shift.
      change (up_sub 1 (up_sub 2 rho) (1+(2+i)) = sub (up_sub 1 (fun j => var (2+j))) (wk 1 (rho i))).
      rewrite !up_sub_shift, sub_wk_ambient, <- wk_as_sub. reflexivity.
    - symmetry. apply sub_tm_comp. reflexivity. }
  now rewrite commute.
Qed.

Lemma prescribed_comparison_center_substitution rho g A0 a b u v z q first second beta :
  sub rho (prescribed_comparison_center g A0 a b u v z q first second beta) =
  prescribed_comparison_center g (sub_ty rho A0) (sub rho a) (sub rho b)
    (sub rho u) (sub rho v) (sub rho z) (sub rho q) (sub rho first) (sub rho second) (sub rho beta).
Proof.
  unfold prescribed_comparison_center,PrescribedComparisonCenter.agreement,PrescribedComparisonCenter.difference,
    PrescribedComparisonCenter.readback,PrescribedComparisonCenter.normal,PrescribedComparisonCenter.prescribed,
    PrescribedComparisonCenter.moved.
  rewrite !equality_path_rebase_substitution, !target_transport_substitution, !subst_reflT,
    equality_path_difference_congruence_substitution,equality_transport_difference_substitution.
  unfold PrescribedComparisonCenter.A.
  rewrite !target_transport_substitution.
  reflexivity.
Qed.

Local Lemma target_transport_path_change_substitution rho g A u v w r f h c :
  sub rho (target_transport_path_change g A u v w r f h c) =
  target_transport_path_change g (sub_ty rho A) (sub rho u) (sub rho v) (sub rho w)
    (sub rho r) (sub rho f) (sub rho h) (sub rho c).
Proof.
  unfold target_transport_path_change,EqualityTargetTransportLaws.before,
    EqualityTargetTransportLaws.after,EqualityTargetTransportLaws.body.
  rewrite constant_result_congruence_substitution, target_transport_substitution, subst_wk_ty, !sub_wk_ambient.
  reflexivity.
Qed.

Local Lemma projected_prefix_result_substitution rho W X B p fs :
  sub_hom rho (unary_post_result_hom B p (Hom (Some ([W],X)) 1 fs)) =
  unary_post_result_hom (sub rho B) (sub rho p) (sub_hom rho (Hom (Some ([W],X)) 1 fs)).
Proof.
  destruct fs.
  - reflexivity.
  - apply unary_post_result_hom_substitution; discriminate.
Qed.

Section Unary.
Context (rho : nat -> tm) (W X B p : tm) (fs : list (kind * tm * tm)).
Context (l r base e f re rf beta gamma : tm).
Local Definition W' := sub rho W.
Local Definition X' := sub rho X.
Local Definition B' := sub rho B.
Local Definition p' := sub rho p.
Local Definition fs' := map (fun '(k,u,v) => (k,sub rho u,sub rho v)) fs.
Local Definition l' := sub rho l.
Local Definition r' := sub rho r.

Lemma unary_compared_center_substitution :
  sub rho (unary_compared_fields_center W X B p fs l r base e f re rf beta gamma) =
  unary_compared_fields_center W' X' B' p' fs' l' r' (sub rho base) (sub rho e) (sub rho f)
    (sub rho re) (sub rho rf) (sub rho beta) (sub rho gamma).
Proof.
  unfold unary_compared_fields_center, UnaryComparedFieldsCenter.base_step,unary_compared_over_transport,
    UnaryComparedFieldsCenter.transported,UnaryComparedFieldsCenter.ap_move,UnaryComparedFieldsCenter.native_move,
    UnaryComparedFieldsCenter.transport_agreement,UnaryComparedFieldsCenter.move_change,
    UnaryComparedFieldsCenter.native_action,UnaryComparedFieldsCenter.ap,UnaryComparedFieldsCenter.posted,
    UnaryComparedFieldsCenter.family,UnaryComparedFieldsCenter.Qe,UnaryComparedFieldsCenter.image.
  rewrite prescribed_comparison_center_substitution, !equality_path_rebase_substitution,
    !target_transport_substitution,target_transport_path_change_substitution,
    equality_point_transport_substitution,prescribed_over_agreement_substitution.
  rewrite unary_post_congruence_substitution by (destruct fs; discriminate).
  rewrite constant_result_congruence_substitution.
  unfold UnaryComparedFieldsCenter.A,UnaryComparedFieldsCenter.A0,UnaryComparedFieldsCenter.B0,
    UnaryComparedFieldsCenter.Q,UnaryComparedFieldsCenter.L,UnaryComparedFieldsCenter.R,UnaryComparedFieldsCenter.F.
  assert (cell_sub : forall tau T u v, sub_ty tau (cell Eq 1 T u v) =
    cell Eq 1 (sub_ty tau T) (sub tau u) (sub tau v)) by reflexivity.
  rewrite !cell_sub, ?subst_wk_ty, ?sub_wk_ambient, ?cell_sub.
  unfold UnaryComparedFieldsCenter.B0.
  repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite !postc_substitution by (unfold UnaryComparedFieldsCenter.H,UnaryComparedFieldsCenter.S; discriminate).
  rewrite <- !ty_of_substitution.
  unfold UnaryComparedFieldsCenter.S.
  rewrite !projected_prefix_result_substitution.
  rewrite !subst_hom_with_face.
  rewrite !UnaryPostComparisonSubstitution.F_action.
  unfold UnaryPostComparisonSubstitution.fs', UnaryPostCongruence.mapped_faces, fs'.
  rewrite !map_app. cbn [map].
  unfold UnaryComparedFieldsCenter.H, UnaryComparedFieldsCenter.S.
  rewrite ?subst_hom_with_face.
  cbn [sub_hom].
  reflexivity.
Qed.
End Unary.

Lemma projected_pair_reflexive_center_substitution rho W X B p fs l r b A C R x e s :
  let map_face '(label,u,v) := (label,sub rho u,sub rho v) in
  let pair := projected_pair_reflexive_center W X B p fs l r b A C R x e s in
  (sub rho (fst pair), sub rho (snd pair)) =
  projected_pair_reflexive_center (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (map map_face fs) (sub rho l) (sub rho r) (sub rho b)
    (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R)
    (sub rho x) (sub rho e) (sub rho s).
Proof.
  intros map_face pair. unfold pair,projected_pair_reflexive_center. cbn [fst snd].
  unfold ProjectedPairReflexiveCenter.first, ProjectedPairReflexiveCenter.over_beta.
  rewrite dependent_point_pair_beta_substitution, unary_compared_center_substitution.
  rewrite dependent_point_pair_beta_substitution, dependent_point_pair_over_beta_substitution.
  unfold ProjectedPairReflexiveCenter.e',ProjectedPairReflexiveCenter.s',
    ProjectedPairReflexiveCenter.moved,ProjectedPairReflexiveCenter.id.
  pose proof (f_equal fst (dependent_point_pair_substitution rho 1 A C R x e s x
    (refl (inverse_hom 1 A) x))) as first.
  pose proof (f_equal snd (dependent_point_pair_substitution rho 1 A C R x e s x
    (refl (inverse_hom 1 A) x))) as over.
  cbn [fst snd] in first,over.
  rewrite first,over.
  rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom.
  reflexivity.
Qed.
