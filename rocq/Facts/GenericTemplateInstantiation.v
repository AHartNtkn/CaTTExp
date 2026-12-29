(* Recovering a generic cell's type and arguments under its level substitution. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping NamedScope NamedTermSubstitution
  ReflexivityTemplate Substitution.
Import ListNotations.

Lemma template_view_hom H : set_gap (gap_of H) (view (ty_of H)) = H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - now destruct base as [[Xs Z]|].
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u) in *.
    rewrite reflexivity_type_add_face. cbn [view with_face gap_of].
    now destruct (view (ty_of (Hom base g fs))) as [base' g' fs']; injection IH as <- <-.
Qed.

Lemma template_shape_args_length H : length (shape_args H) = shape_size H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; unfold shape_args, shape_size, dim, face_args; cbn [base_of faces flat_map];
      repeat rewrite length_app; cbn [app length]; lia.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    now rewrite reflexivity_shape_args_add_face, length_app, reflexivity_generic_size_add_face, IH.
Qed.

Definition template_level_instance s i := at_ (rev s) (length s - 1 - i).

Lemma template_lower_instance s A :
  (lower_ty (length s) A)[^ rev s] = sub_ty (template_level_instance s) A.
Proof. unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity. Qed.

Lemma template_level_argument s i v :
  nth_error s i = Some v -> template_level_instance s i = v.
Proof.
  intros found.
  assert (inside : i < length s) by (apply nth_error_Some; now rewrite found).
  unfold template_level_instance, at_. rewrite rev_nth by lia.
  replace (length s - S (length s - 1 - i)) with i by lia.
  now apply nth_error_nth.
Qed.

Lemma template_level_extension s tail i v :
  nth_error tail i = Some v -> template_level_instance (s ++ tail) (length s + i) = v.
Proof.
  intros found. apply template_level_argument.
  now rewrite nth_error_app2, Nat.add_comm, Nat.add_sub by lia.
Qed.

Lemma template_generic_instance Σ Γ H tail :
  derivable Σ (j_ty Γ (ty_of H)) ->
  sub_hom (template_level_instance (shape_args H ++ tail)) (generic 0 H) = H.
Proof.
  intros formed.
  assert (same_ty : ty_of (sub_hom (template_level_instance (shape_args H ++ tail)) (generic 0 H)) = ty_of H).
  { rewrite ty_of_substitution, <- template_lower_instance, length_app, template_shape_args_length.
    rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
    rewrite rev_app_distr.
    replace (length tail) with (length (rev tail)) by apply length_rev.
    rewrite reflexivity_substitute_outer.
    exact (Logic.proj2 (reflexivity_shape_arguments Σ Γ H formed)). }
  pose proof (template_view_hom (sub_hom (template_level_instance (shape_args H ++ tail)) (generic 0 H))) as hom.
  change (gap_of (sub_hom (template_level_instance (shape_args H ++ tail)) (generic 0 H))) with (gap_of H) in hom.
  now rewrite same_ty, template_view_hom in hom.
Qed.
