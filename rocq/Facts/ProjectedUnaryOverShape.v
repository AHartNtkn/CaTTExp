(* Name the exact over fibre of a projected unary face. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields NamedTermSubstitution EqualityPathTransport
  ReflexivityTemplate RenamingSound RelativeOnePairSubstitution RenamingSyntax SourceSubstitution UnaryComparedFieldsCenter
  UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Section Shape.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r base : tm).
Local Definition H := with_face (Hom (Some ([W],X)) 1 fs) Eq l r.
Local Definition shift i := var (1+i).

Lemma projected_unary_over_hom_shape :
  ty_of H = UnaryComparedFieldsCenter.A W X fs l r.
Proof. unfold H,UnaryComparedFieldsCenter.A,UnaryComparedFieldsCenter.A0,UnaryComparedFieldsCenter.S.
  apply reflexivity_type_add_face.
Qed.

Lemma projected_unary_over_result_shape :
  ty_of (unary_post_result_hom B p H) = UnaryComparedFieldsCenter.Q W X B p fs l r.
Proof. unfold H,UnaryComparedFieldsCenter.Q,UnaryComparedFieldsCenter.B0,UnaryComparedFieldsCenter.L,
    UnaryComparedFieldsCenter.R,UnaryComparedFieldsCenter.S.
  now rewrite unary_post_result_type_snoc.
Qed.

Lemma projected_unary_over_family_shape Sigma Gamma :
  derivable Sigma (j_ty Gamma (wk_ty 1 (UnaryComparedFieldsCenter.Q W X B p fs l r))) ->
  diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom shift H) (wk 1 base) (var 0) =
  UnaryComparedFieldsCenter.family W X B p fs l r base.
Proof.
  intro post_t.
  assert (shifted_result : wk_ty 1 (UnaryComparedFieldsCenter.Q W X B p fs l r) =
    ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) (sub_hom shift H))).
  { rewrite <- projected_unary_over_result_shape.
    unfold wk_ty,shift. rewrite ren_ty_as_sub, <- ty_of_substitution.
    rewrite unary_post_result_hom_substitution by (unfold H; cbn [with_face base_of faces];
      try discriminate; intro empty; now apply app_eq_nil in empty as [_ impossible]).
    now rewrite <- !wk_as_sub. }
  assert (posted : UnaryComparedFieldsCenter.F W X B p fs l r =
    term (postc (Cel (sub_hom shift H) (var 0)) (wk 1 B) (wk 1 p))) by reflexivity.
  unfold UnaryComparedFieldsCenter.family. rewrite posted.
  unfold diagonal_compared_over. rewrite <- shifted_result.
  assert (Q_shape : wk_ty 1 (UnaryComparedFieldsCenter.Q W X B p fs l r) =
    cell Eq 1 (wk_ty 1 (UnaryComparedFieldsCenter.B0 W X B p fs))
      (wk 1 (UnaryComparedFieldsCenter.L W X B p fs l))
      (wk 1 (UnaryComparedFieldsCenter.R W X B p fs r))).
  { unfold UnaryComparedFieldsCenter.Q,wk_ty. now rewrite !ren_ty_as_sub,!wk_as_sub. }
  rewrite Q_shape in post_t |- *.
  exact (formed_higher_equality_type _ _ _ _ _ _ _ _ post_t).
Qed.
End Shape.
