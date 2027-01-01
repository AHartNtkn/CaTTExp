(* Literal substitution of the two computation cells of a dependent point pair. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentEqualityFields DependentPointPair
  EqualityPointElimination EqualityPointPairComputation EqualityPointPairs RenamingSyntax
  SignatureContextSubstitution StructureSourceSubstitution SourceSubstitution SubstitutionContractions.
Import ListNotations.

Local Lemma dependent_equality_second_beta_substitution rho left g A u C R first g0 e0 beta r0 :
  sub rho (dependent_equality_second_beta left g A u C R first g0 e0 beta r0) =
  dependent_equality_second_beta left g (sub_ty rho A) (sub rho u) (sub_ty (up_sub 2 rho) C)
    (sub_ty (up_sub 1 (up_sub 2 rho)) R) (sub (up_sub 2 rho) first)
    g0 (sub rho e0) (sub rho beta) (sub rho r0).
Proof.
  unfold dependent_equality_second_beta, dependent_equality_center, equality_point_transport.
  rewrite SubstitutionContractions.substitute_conb_syntax, !SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive tr_motive sub_tel tr_tel].
  rewrite (sub_ty_ext (wk_ty 1 (DependentEqualityFields.R0 g A u R)) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro i; symmetry; apply up_sub_nested).
  rewrite subst_wk_ty.
  unfold DependentEqualityFields.C0,DependentEqualityFields.R0,DependentEqualityFields.first0,DependentEqualityFields.delta.
  rewrite DependentEqualityFields.instantiate_type_action, DependentEqualityFields.instantiate_under_field_action,
    DependentEqualityFields.instantiate_type_action, subst_instantiated_source.
  change (length (eq_point_data g A u)) with 2.
  now rewrite !DependentEqualityFields.equality_point_data_substitution.
Qed.

Section Point.
Context (rho : nat -> tm) (g : nat) (A C R : ty) (x e r : tm).
Local Definition shift i := var (1+i).
Local Lemma first_shape :
  sub_ty (up_sub 2 rho) (wk_ty 1 C) = wk_ty 1 (sub_ty (up_sub 1 rho) C).
Proof.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 1 (up_sub 1 rho i)) C).
  - apply sub_ty_comp. intros [|i]; [reflexivity|].
    change (up_sub 2 rho (2+i) = wk 1 (up_sub 1 rho (1+i))).
    rewrite !up_sub_shift, wk_add. reflexivity.
  - symmetry. apply sub_ty_comp. intros i. now rewrite wk_as_sub.
Qed.
Local Lemma over_shape :
  sub_ty (up_sub 1 (up_sub 2 rho)) (sub_ty (up_sub 1 shift) R) =
  sub_ty (up_sub 1 shift) (sub_ty (up_sub 2 rho) R).
Proof.
  transitivity (sub_ty (fun i => sub (up_sub 1 shift) (up_sub 2 rho i)) R).
  - apply sub_ty_comp. intros [|[|i]]; [reflexivity|reflexivity|].
    change (up_sub 1 (up_sub 2 rho) (1+(2+i)) = sub (up_sub 1 shift) (up_sub 2 rho (2+i))).
    rewrite !up_sub_shift. unfold shift.
    change (wk 1 (wk 2 (rho i)) = sub (up_sub 1 (fun j => var (1+j))) (wk (1+1) (rho i))).
    rewrite <- (wk_add 1 1 (rho i)), sub_wk_ambient, <- wk_as_sub.
    now rewrite !wk_add.
  - symmetry. apply sub_ty_comp. reflexivity.
Qed.

Lemma dependent_point_pair_beta_substitution :
  sub rho (dependent_point_pair_beta g A C x e) =
  dependent_point_pair_beta g (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub rho x) (sub rho e).
Proof.
  unfold dependent_point_pair_beta, equality_point_pair_first_beta, DependentPointPair.lifted_C.
  rewrite SubstitutionContractions.substitute_conb_syntax. cbn [motive_tel tel_size sub_motive tr_motive sub_tel tr_tel].
  now rewrite first_shape.
Qed.

Lemma dependent_point_pair_over_beta_substitution :
  sub rho (dependent_point_pair_over_beta g A C R x e r) =
  dependent_point_pair_over_beta g (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R)
    (sub rho x) (sub rho e) (sub rho r).
Proof.
  unfold dependent_point_pair_over_beta, equality_point_pair_over_beta.
  rewrite dependent_equality_second_beta_substitution, equality_point_open_first_substitution.
  change (sub rho (equality_point_pair_first_beta true g A x (DependentPointPair.lifted_C C) e))
    with (sub rho (dependent_point_pair_beta g A C x e)).
  rewrite dependent_point_pair_beta_substitution.
  unfold DependentPointPair.lifted_C, DependentPointPair.lifted_R,DependentPointPair.shift. fold shift.
  now rewrite first_shape,over_shape.
Qed.
End Point.
