(* The first two comparison cells of the transport comma morphism (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation ProductProjectionTyping PullbackConeComparison.
From CaTTExp.Facts Require Import TransportSourceEndpoint FullStarCommaPoint TransportSourcePullback.
From CaTTExp.Facts Require Import FullStarSourceChangeTyping PullbackFormation.

Definition full_star_comma_total_component v s E X p W e x arrow U t k beta :=
  let P := comma_sg v s E X p in
  let D := part_at P [arrow; x; e; W] 1 in
  let args := [k; U] in
  PullbackConeComparison.projection_to_morphism W E e (carried_ D args)
    (thenm W U E k t) (drop_ D args) beta.

Definition full_star_comma_target_component v s E X p W e x arrow U t y k i beta :=
  let P := comma_sg v s E X p in
  let D := part_at P [arrow; x; e; W] 2 in
  let args := [i; k; t; U] in
  PullbackConeComparison.projection_to_morphism W X x (carried_ D args)
    (thenm W U X k y) (drop_ D args) beta.

Local Lemma comma_map_parts v s E X p σ :
  let Q := comma_sg v s E X p in
  let P := pull_sg E X X p (id_ob X) in
  part_at Q σ 1 = part_at P σ 1 /\ part_at Q σ 2 = part_at P σ 2.
Proof. destruct v, s; split; reflexivity. Qed.

Theorem full_star_comma_lower_components_typed Σ Γ v s E X p W e x arrow U t y k beta_total beta_target :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W X)) ->
  derivable Σ (j_tm Γ t (mapT U E)) -> derivable Σ (j_tm Γ y (mapT U X)) ->
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ beta_total (eqm W E (thenm W U E k t) e)) ->
  derivable Σ (j_tm Γ beta_target (eqm W X (thenm W U X k y) x)) ->
  let Q := comma_sg v s E X p in
  let σ := [arrow; x; e; W] in
  let i := full_star_comma_total_component v s E X p W e x arrow U t k beta_total in
  let j := full_star_comma_target_component v s E X p W e x arrow U t y k i beta_target in
  derivable Σ (j_tm Γ i (eqm W E (carried_ (part_at Q σ 1) [k; U]) (thenm W U E k t))) /\
  derivable Σ (j_tm Γ j (eqm W X (carried_ (part_at Q σ 2) [i; k; t; U]) (thenm W U X k y))).
Proof.
  intros checked E_type X_type W_type U_type e_type x_type t_type y_type k_type
    total_type target_type Q σ i j.
  destruct (comma_map_parts v s E X p σ) as [first_part second_part].
  destruct (pull_first_part_drop_typed Σ Γ E X p W e x arrow U k checked E_type W_type e_type U_type k_type)
    as [total_carried total_drop].
  change (part_at Q σ 1 = part_at (pull_sg E X X p (id_ob X)) σ 1) in first_part.
  change (part_at Q σ 2 = part_at (pull_sg E X X p (id_ob X)) σ 2) in second_part.
  cbn beta zeta in total_carried, total_drop.
  fold σ in total_carried, total_drop.
  rewrite <- first_part in total_carried, total_drop.
  assert (i_type : derivable Σ (j_tm Γ i
      (eqm W E (carried_ (part_at Q σ 1) [k; U]) (thenm W U E k t)))).
  { exact (PullbackConeComparison.projection_to_morphism_typed _ _ _ _ _ _ _ _ _ checked W_type E_type e_type
      total_carried (thenm_typed _ _ _ _ _ _ _ W_type U_type E_type k_type t_type) total_drop total_type). }
  split; [exact i_type|].
  rewrite first_part in i_type.
  destruct (pull_second_part_drop_typed Σ Γ E X p W e x arrow U t k i checked E_type X_type W_type
    e_type x_type U_type t_type k_type i_type) as [target_carried target_drop].
  cbn beta zeta in target_carried, target_drop.
  fold σ in target_carried, target_drop.
  rewrite <- second_part in target_carried, target_drop.
  exact (PullbackConeComparison.projection_to_morphism_typed _ _ _ _ _ _ _ _ _ checked W_type X_type x_type
    target_carried (thenm_typed _ _ _ _ _ _ _ W_type U_type X_type k_type y_type) target_drop target_type).
Qed.

(* The endpoint order follows transport, with [u] as the source. *)
Definition full_star_transport_lower_components v s E X p S_ u w r W h :=
  let M := gen (pull_sg E S_ X p u) in
  let hu := thenm W S_ X h u in let hw := thenm W S_ X h w in
  let N := gen (pull_sg E W X p hu) in
  let rho := term (pre W h (celv v s S_ X u w r)) in
  let y := thenm (M 0) S_ X (M 2) w in
  let x := thenm (N 0) W X (N 2) hw in
  let arrow := hd (var 0) (full_star_comma_point v s E X p W hu hw rho) in
  let k := pullback_source_map E S_ X p u W h in
  let total := pullback_source_total_comparison E S_ X p u W h in
  let target := source_change_last_endpoint E X p S_ w u W h in
  let i := full_star_comma_total_component v s E X p (N 0) (N 1) x arrow (M 0) (M 1) k total in
  let j := full_star_comma_target_component v s E X p (N 0) (N 1) x arrow (M 0) (M 1) y k i target in
  [j; i; k].

Theorem full_star_transport_lower_components_typed Σ Γ v s E X p S_ u w r W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ u (mapT S_ X)) ->
  derivable Σ (j_tm Γ w (mapT S_ X)) -> derivable Σ (j_tm Γ h (mapT W S_)) ->
  let M := gen (pull_sg E S_ X p u) in
  let hu := thenm W S_ X h u in let hw := thenm W S_ X h w in
  let N := gen (pull_sg E W X p hu) in
  let rho := term (pre W h (celv v s S_ X u w r)) in
  let Q := comma_sg v s E X p in
  let point := full_star_comma_point v s E X p W hu hw rho in
  let components := full_star_transport_lower_components v s E X p S_ u w r W h in
  let k := nth 2 components (var 0) in let i := nth 1 components (var 0) in
  derivable Σ (j_tm Γ k (mapT (N 0) (M 0))) /\
  derivable Σ (j_tm Γ i (eqm (N 0) E (carried_ (part_at Q point 1) [k; M 0])
    (thenm (N 0) (M 0) E k (M 1)))) /\
  derivable Σ (j_tm Γ (hd (var 0) components)
    (eqm (N 0) X (carried_ (part_at Q point 2) [i; k; M 1; M 0])
      (thenm (N 0) (M 0) X k (thenm (M 0) S_ X (M 2) w)))).
Proof.
  intros checked E_type S_type X_type W_type p_type u_type w_type h_type
    M hu hw N rho Q point components k i.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type u_type) as hu_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type w_type) as hw_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hu_type) as N_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as M_total.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hu_type) as N_total.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type u_type) as [M_base _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type hu_type) as [N_base _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type S_type X_type M_base w_type) as y_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type N_base hw_type) as x_type.
  pose proof (full_star_source_change_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type u_type h_type) as source.
  apply Forall_cons_iff in source as [k_type source].
  apply Forall_cons_iff in source as [total_type _].
  pose proof (full_star_target_projection_typed _ _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type w_type u_type h_type) as target_type.
  split; [exact k_type|].
  exact (full_star_comma_lower_components_typed Σ Γ v s E X p (N 0) (N 1) _
    (hd (var 0) point) (M 0) (M 1) _ k _ _ checked E_type X_type N_type M_type
    N_total x_type M_total y_type k_type total_type target_type).
Qed.
