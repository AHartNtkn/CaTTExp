(* Equality of the last entry induces equality of right-cone carrier lifts. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RecordedSignatureSyntax SourceSubstitution SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityCancellation ChiRightConeTyping ChiSourceChange EqualityMapCongruence LastLiftTopChange.
Import ListNotations.

Lemma right_cone_operations variance side E X p T u u' a :
  operation_entries (entries (Rsg variance side E X p T u u' a)).
Proof.
  pose proof (identity_chi_left_operations variance side E T u) as source.
  rewrite right_cone_shape. unfold ChiConeStructures.extend_right_cone. unfold identity_chi_left in source.
  rewrite ChiSourceChange.left_chi_shape in source |- *. cbn [entries].
  lazymatch goal with
  | |- operation_entries (field ?Q [Some 1] :: ?k :: ?m :: ?z :: ?t :: [carrier]) =>
      refine (ChiConeStructures.right_field_over_carrier [k; m; z; t] Q X _ _)
  end.
  - apply ChiConeStructures.base_of_comparison.
  - cbn [app]. lazymatch goal with
    | |- operation_entries (field ?K [Some 1] :: ?m :: ?z :: ?t :: [carrier]) =>
        refine (ChiConeStructures.right_field_over_carrier [m; z; t] K X _ source)
    end.
    apply ChiConeStructures.base_of_arrv.
Qed.

Lemma right_cone_carrier_shape variance side E X p T u u' a :
  let R := Rsg variance side E X p T u u' a in
  Sg Last (firstn 5 (entries R) ++ [carrier]) = R /\
  total entry_size (firstn 5 (entries R)) = 5.
Proof. cbv zeta. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. now split. Qed.

Local Lemma right_cone_comparison_shape variance side E X p T u u' a W t z m k :
  let f := thenm W T E t u in let f' := thenm W T E t u' in
  let M := postc (celv variance side W E f z m) X p in
  let N := thenv variance (postc (pre W t (celv variance side T E u u' a)) X p)
    (celv variance side W X (thenm W E X f' p) (thenm W E X z p) k) in
  right_cone_comparison_type variance side E X p T u u' a W t z m k =
    eqT (arrv variance side W X (thenm W E X f p) (thenm W E X z p)) (term M) (term N).
Proof.
  cbv zeta. unfold right_cone_comparison_type, eqc. cbv zeta.
  rewrite ChiIdentityCancellation.post_arrv_hom.
  destruct variance, side; reflexivity.
Qed.

Local Lemma comparison_gap variance side W X a b m k :
  side_holds (s_gap Eq (gap_at side) (eqT (arrv variance side W X a b) m k)).
Proof. destruct variance, side; cbn [side_holds]; split; solve [discriminate | reflexivity]. Qed.

Local Lemma comparison_path variance side W X a b m k r r' :
  let C := eqT (arrv variance side W X a b) m k in
  equality_path_type true (gap_at side) C r r' = eqT C r r'.
Proof. destruct variance, side; reflexivity. Qed.

Theorem right_cone_top_change_typed Sigma Gamma variance side E X p T u u' a W t z m k r r' h :
  let R := Rsg variance side E X p T u u' a in
  let C := right_cone_comparison_type variance side E X p T u u' a W t z m k in
  definitions_ok Sigma -> signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma [k; m; z; t; W] (skipn 1 (sg_ctx (entries R)))) ->
  derivable Sigma (j_ty Gamma C) -> derivable Sigma (j_tm Gamma r C) -> derivable Sigma (j_tm Gamma r' C) ->
  derivable Sigma (j_tm Gamma h (eqT C r r')) ->
  derivable Sigma (j_tm Gamma (last_lift_top_change true (gap_at side) R W C [k; m; z; t; W] r r' h)
    (eqm W (gen R 0) (lft R [r; k; m; z; t; W] 0) (lft R [r'; k; m; z; t; W] 0))).
Proof.
  intros R C checked signed tail C_formed r_type r'_type h_type.
  set (D := sg_ctx (entries R)). set (top := hd star D).
  destruct (right_cone_carrier_shape variance side E X p T u u' a) as (shape & width).
  fold R in shape, width.
  assert (display : D = top :: skipn 1 D) by (unfold top, D, R; rewrite right_cone_context_shape; reflexivity).
  assert (top_type : top[^ [k; m; z; t; W]] = C).
  { unfold top, D, R, C. rewrite right_cone_context_shape. cbn [hd].
    rewrite right_cone_comparison_type_substitution.
    change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5 6 7.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  assert (gap : side_holds (s_gap Eq (gap_at side) C)).
  { unfold C. rewrite right_cone_comparison_shape. apply comparison_gap. }
  assert (path_type : equality_path_type true (gap_at side) C r r' = eqT C r r')
    by (unfold C; rewrite right_cone_comparison_shape; apply comparison_path).
  pose proof (last_lift_top_change_typed Sigma Gamma (firstn 5 (entries R)) 4 [k; m; z; t; W]
    (skipn 1 D) top true (gap_at side) r r' h) as change_top.
  cbv zeta in change_top. rewrite shape, top_type, path_type in change_top.
  exact (change_top checked (right_cone_operations variance side E X p T u u' a) signed
    width display tail C_formed gap r_type r'_type h_type).
Qed.
