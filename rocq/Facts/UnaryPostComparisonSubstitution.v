(* Substitute the exact native-post comparison, including its reflexive seed. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityActionComputation EqualityPathTransport
  NamedTermSubstitution PostcompositionSubstitution RelativeOnePairSubstitution RenamingSyntax SourceSubstitution
  SubstitutionContractions UnaryNativeReflexivitySubstitution UnaryPostCongruence UnaryPostWhiskTemplate.
Import ListNotations.

Lemma constant_result_beta_substitution rho g A B F x :
  sub rho (constant_result_congruence_beta g A B F x) =
  constant_result_congruence_beta g (sub_ty rho A) (sub_ty rho B) (sub (up_sub 1 rho) F) (sub rho x).
Proof.
  unfold constant_result_congruence_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax. cbn [motive_tel tel_size sub_motive tr_motive sub_tel tr_tel].
  rewrite subst_eqT, subst_wk_ty, sub_wk_ambient, subst_reflT, !subst_instantiated_source.
  rewrite (SourceSubstitution.sub_agree (wk 1 F) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro i; symmetry; apply StructureSourceSubstitution.up_sub_nested).
  now rewrite sub_wk_ambient.
Qed.

Section Comparison.
Context (rho : nat -> tm) (W X B p : tm) (fs : list (kind * tm * tm)).
Local Definition W' := sub rho W.
Local Definition X' := sub rho X.
Local Definition B' := sub rho B.
Local Definition p' := sub rho p.
Local Definition fs' := UnaryPostCongruence.mapped_faces rho fs.

Local Lemma F_action :
  sub (up_sub 1 rho) (UnaryPostCongruence.F W X B p fs) =
  UnaryPostCongruence.F W' X' B' p' fs'.
Proof.
  unfold UnaryPostCongruence.F,W',X',B',p',fs',UnaryPostCongruence.mapped_faces.
  change (sub (up_sub 1 rho) (term ?c)) with (term (sub_cel (up_sub 1 rho) c)).
  rewrite postc_substitution by discriminate.
  rewrite RelativeOnePairSubstitution.sub_hom_wk, !sub_wk_ambient.
  reflexivity.
Qed.

Lemma unary_post_congruence_substitution x y h :
  fs <> [] ->
  sub rho (unary_post_congruence W X B p fs x y h) =
  unary_post_congruence W' X' B' p' fs' (sub rho x) (sub rho y) (sub rho h).
Proof.
  intro positive.
  unfold unary_post_congruence.
  rewrite SubstitutionContractions.substitute_con_syntax. cbn [motive_tel tel_size sub_motive tr_motive sub_tel tr_tel sub_args map].
  unfold UnaryPostCongruence.motive.
  rewrite UnaryPostCongruence.unary_post_congruence_type_substitution by (unfold UnaryPostCongruence.mapped_faces; intro no; apply positive; now apply map_eq_nil in no).
  rewrite !sub_wk_ambient.
  assert (moves : UnaryPostCongruence.mapped_faces (up_sub 2 rho)
    (UnaryPostCongruence.mapped_faces UnaryPostCongruence.shift fs) =
    UnaryPostCongruence.mapped_faces UnaryPostCongruence.shift fs').
  { unfold fs',UnaryPostCongruence.mapped_faces,UnaryPostCongruence.shift. rewrite !map_map.
    apply map_ext. intros [[k l] r]. cbn beta iota. rewrite <- !wk_as_sub, !sub_wk_ambient.
    now rewrite !wk_as_sub. }
  rewrite moves.
  unfold UnaryPostCongruence.normalize,UnaryPostCongruence.id,UnaryPostCongruence.action,UnaryPostCongruence.native,
    UnaryPostCongruence.q,UnaryPostCongruence.O,UnaryPostCongruence.P,UnaryPostCongruence.image.
  rewrite equality_path_rebase_substitution, unary_native_reflexivity_substitution,
    constant_result_beta_substitution, constant_result_congruence_substitution, !subst_reflT.
  assert (cell_sub : forall T u v, sub_ty rho (cell Eq 1 T u v) =
    cell Eq 1 (sub_ty rho T) (sub rho u) (sub rho v)) by reflexivity.
  rewrite !cell_sub.
  repeat change (sub rho (term ?c)) with (term (sub_cel rho c)).
  rewrite !postc_substitution by discriminate.
  rewrite !ConeSubstitution.refl_hom_substitution, !subst_inverse_hom.
  cbn [sub_cel hom_of term].
  unfold UnaryPostCongruence.A,UnaryPostCongruence.Q,UnaryPostCongruence.H.
  rewrite !subst_hom_with_face, <- !ty_of_substitution.
  rewrite !unary_post_result_hom_substitution by (exact positive || discriminate).
  rewrite !F_action.
  reflexivity.
Qed.
End Comparison.
