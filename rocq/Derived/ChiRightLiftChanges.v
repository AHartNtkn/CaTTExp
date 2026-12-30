(* Replacing the final comparison of a right lift. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RecordedSignatureSyntax SourceSubstitution.
From CaTTExp.Derived Require Import ChiConeAction ChiConeStructures ChiRightConeTyping ChiRightNormalization
  EqualityMapCongruence LastLiftTopChange WeightedArrowComparison.
Import ListNotations.
Local Abbreviation v := var.

Local Definition last_context R := nth 0 (sg_ctx (entries R)) star.
Local Definition right_fields R := firstn 5 (entries R).

Local Lemma instantiate_right_last sign side E X p T u W t z m k :
  (last_context (identity_chi_right sign side E X p T u))[^ [k; m; z; t; W]] =
  chi_right_comparison_type sign side E X p T u W t z m k.
Proof.
  unfold last_context. rewrite chi_right_context_shape. cbn [nth].
  rewrite chi_right_comparison_type_substitution.
  change 5 with (length [k; m; z; t; W]) at 1 2 3 4 5.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition chi_right_change_comparison sign side E X p T u W t z m k r r' h :=
  let R := identity_chi_right sign side E X p T u in
  let S := [k; m; z; t; W] in
  last_lift_top_change true (gap_at side) R W ((last_context R)[^ S]) S r r' h.

Local Lemma comparison_gap sign side W X a b M k :
  side_holds (s_gap Eq (gap_at side) (eqT (arrv sign side W X a b) M k)).
Proof. destruct sign, side; cbn [side_holds]; split; solve [discriminate | reflexivity]. Qed.

Local Lemma comparison_equality sign side W X a b M k r r' :
  let C := eqT (arrv sign side W X a b) M k in
  equality_path_type true (gap_at side) C r r' = eqT C r r'.
Proof. destruct sign, side; reflexivity. Qed.

Theorem chi_right_change_comparison_typed Σ Γ sign side E X p T u W t z m k r r' h :
  definitions_ok Σ ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let C := chi_right_comparison_type sign side E X p T u W t z m k in
  signature_over Σ Γ Last (entries R) ->
  derivable Σ (j_args Γ [m; z; t; W] (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_ty Γ C) ->
  derivable Σ (j_tm Γ r C) -> derivable Σ (j_tm Γ r' C) ->
  derivable Σ (j_tm Γ h (eqT C r r')) ->
  derivable Σ (j_tm Γ (chi_right_change_comparison sign side E X p T u W t z m k r r' h)
    (eqm W (gen R 0) (lft R [r; k; m; z; t; W] 0) (lft R [r'; k; m; z; t; W] 0))).
Proof.
  intros checked L R C signature source k_typed C_formed r_typed r'_typed h_typed.
  set (tail := [k; m; z; t; W]).
  set (D := sg_ctx (entries R)).
  set (top := last_context R).
  assert (plan : Sg Last (right_fields R ++ [carrier]) = R)
    by (unfold right_fields, R, identity_chi_right; destruct sign, side; reflexivity).
  assert (count : total entry_size (right_fields R) = S 4)
    by (unfold right_fields, R, identity_chi_right; destruct sign, side; reflexivity).
  assert (display : D = top :: skipn 1 D)
    by (unfold D, top, last_context, R; rewrite chi_right_context_shape; reflexivity).
  assert (top_type : top[^ tail] = C) by apply instantiate_right_last.
  assert (gap : side_holds (s_gap Eq (gap_at side) C)).
  { unfold C. rewrite chi_right_comparison_is_weighted.
    unfold compared_with_weight. apply comparison_gap. }
  assert (path : derivable Σ (j_tm Γ h (equality_path_type true (gap_at side) C r r'))).
  { unfold C in h_typed |- *. rewrite chi_right_comparison_is_weighted in h_typed |- *.
    unfold compared_with_weight in h_typed |- *.
    rewrite comparison_equality. exact h_typed. }
  pose proof (chi_right_tail_args Σ Γ sign side E X p T u W t z m k source k_typed) as arguments.
  pose proof (last_lift_top_change_typed Σ Γ (right_fields R) 4 tail (skipn 1 D) top true (gap_at side) r r' h) as change_top.
  cbv zeta in change_top.
  rewrite plan in change_top. rewrite top_type in change_top.
  unfold chi_right_change_comparison. fold R tail top. rewrite top_type.
  exact (change_top checked (identity_chi_right_operations sign side E X p T u) signature count display
    arguments C_formed gap r_typed r'_typed path).
Qed.

Lemma identity_chi_right_eta sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in Sg Last (entries R) = R.
Proof. destruct sign, side; reflexivity. Qed.

Lemma identity_chi_right_gens sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in
  gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0].
Proof.
  intro R. unfold gens.
  replace (sg_size R) with 6 by (unfold R; destruct sign, side; reflexivity).
  reflexivity.
Qed.
