(* Read back the same first component without forcing the second one. *)
From CaTTExp.Tests Require Import Common Def19GenericFirstComparison Def19GenericFillerComparison OverStar.

Theorem compact_first_matches_generic_body k (X H W h a b d r g square δ δc κ κc : tm) :
  compact_filler_first (fam Cart Before k) X H W h a b d r g square δ κ =
  fst (compact_filler_comparison_in_context (fam Cart Before k) X H W h a b d r g square δ δc κ κc).
Proof. reflexivity. Qed.
