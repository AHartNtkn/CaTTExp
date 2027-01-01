(* Form the last two parts of the filler classifier (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FibrationPremiseTyping FullStarTransportValueTyping ProductProjectionTyping FamilyPairContextFormation PullbackFormation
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

Theorem full_star_filler_boundary_of_arrow_formed Σ Γ es v s G W H X h a b r g c :
  definitions_ok Σ -> length G = fib_size ->
  let Δ := sg_ctx es ++ Γ in let F := Fam v s G in
  Forall (derivable Σ) (families_ok Δ [Fibration X v s G]) ->
  derivable Σ (j_tm Δ W star) -> derivable Σ (j_tm Δ H star) ->
  derivable Σ (j_tm Δ X star) -> derivable Σ (j_tm Δ h (mapT W H)) ->
  derivable Σ (j_tm Δ a (mapT H X)) -> derivable Σ (j_tm Δ b (mapT H X)) ->
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Δ r (arrv Cocart s W X ha hb)) ->
  let E := fam_total F in let p := fam_map F in
  let '(target,source,target_h,source_h) :=
    match v with Cocart => (b,a,hb,ha) | Cart => (a,b,ha,hb) end in
  let P := gen (pull_sg E H X p source) in
  derivable Σ (j_tm Δ g (mapT (P 0) E)) ->
  derivable Σ (j_tm Δ c
    (eqm (P 0) X (thenm (P 0) E X g p) (thenm (P 0) H X (P 2) target))) ->
  let left := restricted_family_map F W H X h target source (Pair star star g c) in
  let right := transport 1 F (view (arrv Cocart s W X ha hb)) r in
  derivable Σ (j_ctx
    (sg_ctx (filler_boundary_entry v s G W X target_h source_h left right :: es) ++ Γ)).
Proof.
  intros checked width Δ F family W_type H_type X_type h_type a_type b_type ha hb r_type E p.
  pose proof (fibration_part_typed Σ Δ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Δ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as hb_type.
  set (chosen := Pair star star g c).
  destruct v; cbn beta iota zeta; intros g_type c_type.
  - pose proof (restricted_family_map_typed Σ Δ F W H X h b a chosen
      checked E_type X_type H_type W_type p_type h_type b_type a_type g_type c_type) as [l_map l_square].
    pose proof (full_star_transport_value_typed Σ Δ Cocart s G W X ha hb r
      checked family X_type W_type ha_type hb_type r_type) as [r_map r_square].
    exact (full_star_filler_boundary_context_formed Σ Γ es Cocart s G W X hb ha
      (restricted_family_map F W H X h b a chosen) (comma_pair F W X To ha hb r)
      checked width E_type X_type W_type p_type hb_type ha_type l_map l_square r_map r_square).
  - pose proof (restricted_family_map_typed Σ Δ F W H X h a b chosen
      checked E_type X_type H_type W_type p_type h_type a_type b_type g_type c_type) as [l_map l_square].
    pose proof (full_star_transport_value_typed Σ Δ Cart s G W X hb ha r
      checked family X_type W_type hb_type ha_type r_type) as [r_map r_square].
    exact (full_star_filler_boundary_context_formed Σ Γ es Cart s G W X ha hb
      (restricted_family_map F W H X h a b chosen) (comma_pair F W X To hb ha r)
      checked width E_type X_type W_type p_type ha_type hb_type l_map l_square r_map r_square).
Qed.
