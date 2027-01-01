(* Form the last two parts of the filler classifier (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FamilyPairContextFormation PullbackFormation
  TransportFamilyRestriction TransportFamilyValueTyping.
Import ListNotations.

Theorem full_star_filler_boundary_context_formed Σ Γ es v s G W X a b left right :
  definitions_ok Σ -> length G = fib_size ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let P := pull_sg E W X p b in let N := gen P 0 in
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_tm Δ E star) -> derivable Σ (j_tm Δ X star) -> derivable Σ (j_tm Δ W star) ->
  derivable Σ (j_tm Δ p (mapT E X)) ->
  derivable Σ (j_tm Δ a (mapT W X)) -> derivable Σ (j_tm Δ b (mapT W X)) ->
  derivable Σ (j_tm Δ (fst_ left) (mapT N E)) ->
  derivable Σ (j_tm Δ (snd_ left) (eqm N X (thenm N E X (fst_ left) p) (thenm N W X (gen P 2) a))) ->
  derivable Σ (j_tm Δ (fst_ right) (mapT N E)) ->
  derivable Σ (j_tm Δ (snd_ right) (eqm N X (thenm N E X (fst_ right) p) (thenm N W X (gen P 2) a))) ->
  let e := filler_boundary_entry v s G W X a b left right in
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)).
Proof.
  intros checked width F E p P N Δ E_type X_type W_type p_type a_type b_type
    left_map left_square right_map right_square e.
  set (Q := pull_sg E W X p a).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type) as N_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type a_type) as V_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type)
    as [N_base _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type a_type)
    as [V_base _].
  destruct (family_map_into_pull_typed Σ Δ F W X a b left checked E_type X_type W_type p_type
    a_type b_type left_map left_square) as [l_type l_square].
  destruct (family_map_into_pull_typed Σ Δ F W X a b right checked E_type X_type W_type p_type
    a_type b_type right_map right_square) as [r_type r_square].
  pose proof (family_map_comparison_context_formed Σ Δ N (gen Q 0) W (gen Q 2) (gen P 2) _ _ _ _
    checked N_type V_type W_type V_base N_base l_type r_type l_square r_square) as formed.
  pose proof (filler_boundary_parts es v s G W X a b left right width) as parts.
  cbv zeta in parts. fold e F in parts.
  assert (layout : sg_ctx (e :: es) ++ Γ = part_ty es e 1 :: part_ty es e 0 :: Δ).
  { unfold e, filler_boundary_entry. destruct v; reflexivity. }
  rewrite layout.
  pose proof (f_equal fst parts) as first. pose proof (f_equal snd parts) as second.
  cbn [fst snd] in first, second. rewrite first, second.
  unfold filler_lift_pair. cbv zeta.
  destruct (family_map_into_pull F W X a b left). destruct (family_map_into_pull F W X a b right).
  exact formed.
Qed.
