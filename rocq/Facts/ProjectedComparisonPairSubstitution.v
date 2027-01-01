(* Ambient substitution of the open projected-pair eliminator. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields EqualityPointPairs
  ProjectedComparisonPairAction RelativeOnePairSubstitution RenamingSyntax SourceSubstitution.
Import ListNotations.

Lemma projected_comparison_pair_action_substitution rho left A u W X B p fs base e r v h :
  fs <> [] ->
  let open_sub := up_sub 2 rho in
  let face (data : kind * tm * tm) := let '(k,f,s) := data in (k,sub open_sub f,sub open_sub s) in
  let pair := projected_comparison_pair_action left A u W X B p fs base e r v h in
  (sub rho (fst pair), sub rho (snd pair)) =
  projected_comparison_pair_action left (sub_ty rho A) (sub rho u) (sub open_sub W) (sub open_sub X)
    (sub open_sub B) (sub open_sub p) (map face fs) (sub open_sub base)
    (sub rho e) (sub rho r) (sub rho v) (sub rho h).
Proof.
  intros positive open_sub face pair.
  unfold pair,projected_comparison_pair_action.
  rewrite equality_point_pair_substitution.
  unfold ProjectedComparisonPairAction.C,ProjectedComparisonPairAction.R.
  rewrite diagonal_compared_over_substitution.
  - rewrite <- ty_of_substitution, RelativeOnePairSubstitution.sub_hom_wk, !sub_wk_ambient.
    unfold ProjectedComparisonPairAction.H. reflexivity.
  - unfold ProjectedComparisonPairAction.H. discriminate.
  - unfold ProjectedComparisonPairAction.H. cbn [sub_hom faces]. intro empty. apply positive. now apply map_eq_nil in empty.
Qed.
