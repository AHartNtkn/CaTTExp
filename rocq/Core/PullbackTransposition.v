(* Restoring a map to a pullback from its left leg and a specified
   comparison of its right leg. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations
  Core.PullbackReconstruction Core.PullbackCones Core.PullbackBridgeProjection
  Core.PointMorphisms Core.PullLifts.
From CaTTExp Require Import Core.PullbackProjectionCancellation.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Definition P := pull st A S0 f R u.
Local Definition q := mp W P (v 6).
Local Definition down := mp P R (p_down st A S0 f R u).
Local Definition right :=
  eqn W R (tm (cmp q down)) (v 7) (v 8).

Definition pullback_transposition_context :=
  extend (extend pullback_reconstruction_context (hom W R)) (eq_ty right).
Local Abbreviation G := pullback_transposition_context.
Local Definition original := ids (K := K) 7.
Local Definition left_leg := reconstructed_left.
Local Definition right_leg := reconstructed_right.
Local Definition canon := reconstructed_map.
Local Definition lt := Equations.same cell (mp W A left_leg).
Local Definition span := [A; S0; f; R; u].
Local Definition comparison_prefix :=
  subs (span ++ [W; left_leg; v 7; left_leg; right_leg; reconstructed_cell; pf lt; pf (turn cell right)]).

Definition untransposed_pullback_map := left_leg.
Definition untransposed_pullback_triangle := subst_tm (pf PullbackCones.direct) comparison_prefix.

Definition transposed_pullback_map :=
  pair_ st A S0 f R u W untransposed_pullback_map (v 7) untransposed_pullback_triangle.
Definition transposed_pullback_over :=
  pf (lk 5 PullLifts.PS span [W; untransposed_pullback_map; v 7; untransposed_pullback_triangle] 7 R).

Local Definition comparison_args :=
  sub_extend (sub_extend comparison_prefix untransposed_pullback_triangle)
    (refl_ cell (eqv (hom W S0)
      (comp W A untransposed_pullback_map S0 f) (comp W R (v 7) S0 u)) untransposed_pullback_triangle).

Local Lemma comparison_args_ok :
  ok_sub K bare_kernel G comparison_args compatible_pullback_cones_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition change_cones := subst_tm compatible_pullback_cones_comparison comparison_args.
Local Definition first := eqn W P (tm q) canon pullback_reconstruction.
Local Definition second := eqn W P transposed_pullback_map canon change_cones.
Definition pullback_transposition_inverse := pf (thn cell first (turn cell second)).

Theorem pullback_transposition_inverse_ok :
  ok_tm K bare_kernel G pullback_transposition_inverse (eqv (hom W P) (tm q) transposed_pullback_map).
Proof.
  assert (wf : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (base : ok_sub K bare_kernel G original pullback_reconstruction_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (d1 : good G first).
  { pose proof (tm_subst K bare_kernel _ _ _ base eq_refl _ _ pullback_reconstruction_ok) as derivation.
    unfold original in derivation.
    rewrite (proj1 (subst_ids 7)), (proj1 (proj2 (subst_ids 7))) in derivation.
    exact derivation. }
  assert (d2 : good G second).
  { exact (fst (compatible_pullback_cones_at _ _ comparison_args_ok)). }
  exact (good_thn G wf first _ d1 (good_turn G wf second d2) eq_refl eq_refl eq_refl).
Qed.
Print Assumptions pullback_transposition_inverse_ok.

Local Definition inverse_as_path := thn cell first (turn cell second).
Local Definition inverse_projection := post_ cell inverse_as_path down.
Local Definition forward_leg :=
  eqn W R (v 7) (comp W P transposed_pullback_map R (tm down)) transposed_pullback_over.
Local Definition projected_first := post_ cell first down.
Local Definition projected_second := post_ cell second down.
Local Definition expanded := thn cell projected_first (turn cell projected_second).
Local Definition desired := thn cell right forward_leg.
Local Definition expansion_args :=
  subs [W; P; R; tm down; tm q; canon; transposed_pullback_map; pf first; pf second].
Local Definition expansion := subst_tm post_inverse_pair expansion_args.
Local Definition projection_prefix :=
  subs [W; R; lhs right; rhs right; rhs projected_first; rhs forward_leg;
    pf right; pf forward_leg; pf PullbackBridgeProjection.Reconstruct.back;
    pf projected_first; pf projected_second].
Local Definition projection_args :=
  sub_extend (sub_extend projection_prefix
    PullbackBridgeProjection.Reconstruct.reconstructed_right_projection)
    (subst_tm compatible_pullback_cones_at_base comparison_args).
Local Definition cancellation := subst_tm projected_triangle_cancel projection_args.
Local Definition join_context : Ctx K :=
  let D := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; D; D; D; eqv D (v 4) (v 5); eqv D (v 5) (v 6)].
Local Definition join := coh_ cell join_context
  (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6)) (ids 9).
Local Lemma join_ok :
  ok_tm K bare_kernel join_context join (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix :=
  subs [W; R; lhs inverse_projection; rhs inverse_projection; pf inverse_projection; pf expanded; pf desired].
Local Definition join_args := sub_extend (sub_extend join_prefix expansion) cancellation.

Definition pullback_transposition_over := subst_tm join join_args.
Theorem pullback_transposition_over_ok :
  ok_tm K bare_kernel G pullback_transposition_over
    (eqv (eq_ty inverse_projection) (pf inverse_projection) (pf desired)).
Proof.
  assert (base : ok_sub K bare_kernel G original pullback_reconstruction_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (projected : ok_sub K bare_kernel G projection_args projected_triangle_cancel_context).
  { apply ok_snoc; [|exact (snd (compatible_pullback_cones_at _ _ comparison_args_ok))].
    apply ok_snoc.
    2: { pose proof (tm_subst K bare_kernel _ _ _ base eq_refl _ _
         PullbackBridgeProjection.Reconstruct.reconstructed_right_projection_ok) as derivation.
         unfold original in derivation.
         rewrite (proj1 (subst_ids 7)), (proj1 (proj2 (subst_ids 7))) in derivation.
         exact derivation. }
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity. }
  assert (expanded_ok : ok_sub K bare_kernel G expansion_args post_inverse_pair_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity. }
  assert (args : ok_sub K bare_kernel G join_args join_context).
  { apply ok_snoc.
    2: { exact (tm_subst K bare_kernel _ _ _ projected eq_refl _ _ projected_triangle_cancel_ok). }
    apply ok_snoc.
    2: { exact (tm_subst K bare_kernel _ _ _ expanded_ok eq_refl _ _ post_inverse_pair_ok). }
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 70)
      (check_premises_sound K bare_kernel 70)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ join_ok).
Qed.
Print Assumptions pullback_transposition_over_ok.
