(* Typing the directed part of source change between transport comma points (Def 19, §8). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FullStarCommaMorphismShape FullStarRestoreDirectedSource
  FullStarDirectedSource UnaryArrowTransport.
From CaTTExp.Facts Require Import FullStarCommaLowerComponents FullStarCommaPoint ConeProjectionFormation
  FullStarCoordinateComparison FullStarDirectedMotionTyping FullStarSourceChangeTyping FullStarTransportSourcePathTyping
  LaxCommaTransport ContractionReflexivityTyping DirectedArrowEquality
  Presupposition ProductProjectionTyping PullbackFormation ResultTypeFormation TransportSourceCommaMorphism
  TransportSourcePullback TransportSourceArrowPath TransportSourceEndpoint TransportSourceSquare.
Import ListNotations.
Local Opaque thenm pull_sg move_oriented full_star_comma_point_arrow glue.

Local Lemma prefix_arrow_type v s W M X k a b r :
  ty_of (hom_of (pre W k (celv v s M X a b r))) =
  arrv v s W X (thenm W M X k a) (thenm W M X k b).
Proof. destruct v, s; reflexivity. Qed.

Local Lemma restore_comma_arrow_typed Σ Γ variance side W X a b a' b' p q p' q'
    old new h hp hq :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ a' (mapT W X)) -> derivable Σ (j_tm Γ b' (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a a')) -> derivable Σ (j_tm Γ q (eqm W X b b')) ->
  derivable Σ (j_tm Γ p' (eqm W X a a')) -> derivable Σ (j_tm Γ q' (eqm W X b b')) ->
  derivable Σ (j_tm Γ old (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ new (arrv variance side W X a' b')) ->
  derivable Σ (j_tm Γ h (eqT (arrv variance side W X a' b')
    (move_oriented variance side W X a b a' b'
      (reverse_map_equality W X a a' p) (reverse_map_equality W X b b' q) old) new)) ->
  derivable Σ (j_tm Γ hp (eqq W X a a' p' p)) ->
  derivable Σ (j_tm Γ hq (eqq W X b b' q' q)) ->
  let lower := match variance with
    | Cocart => restore_directed_source (gap_at side) W X a b a' b' p q p' q' old new h hp hq
    | Cart => restore_directed_source (gap_at side) W X b a b' a' q p q' p' old new h hq hp
    end in
  derivable Σ (j_tm Γ lower
    (eqT (arrv variance side W X a b)
      (move_oriented variance side W X a' b' a b p' q' new) old)).
Proof.
  intros W_type X_type a_type b_type a'_type b'_type p_type q_type p'_type q'_type
    old_type new_type h_type hp_type hq_type.
  assert (bound : gap_at side <= 1) by (destruct side; cbn; lia).
  destruct variance.
  - exact (restore_directed_source_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      bound W_type X_type a_type b_type a'_type b'_type p_type q_type p'_type q'_type
      old_type new_type h_type hp_type hq_type).
  - exact (restore_directed_source_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      bound W_type X_type b_type a_type b'_type a'_type q_type p_type q'_type p'_type
      old_type new_type h_type hq_type hp_type).
Qed.

Theorem full_star_transport_comma_morphism_checked Σ Γ v s E X p S_ a b r W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) -> derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let J := comma_sg v s E X p in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let rho := prefix_oriented v s W S_ X h b a r in
  let σ := full_star_comma_point v s E X p W bh ah rho in
  let τ := full_star_comma_point v s E X p S_ b a r in
  let m := transport_source_comma_morphism v s E X p S_ a b r W h in
  let ones := one_mor Last (entries J) σ in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in
  let k := nth 3 m (var 0) in let i := nth 2 m (var 0) in let j := nth 1 m (var 0) in
  let part := part_at J σ 2 in let inputs := [i;k;nth 2 τ (var 0);M] in
  let c := carried_ part inputs in let drop := drop_ part inputs in
  let y := thenm N M X k (nth 1 τ (var 0)) in let x := nth 1 σ (var 0) in
  let last := source_change_last_endpoint E X p S_ a b W h in
  Forall (derivable Σ) (map (fun n => j_tm Γ (nth (3 - n) m (var 0))
    (mor_ty Last (entries J) n σ τ (skipn (4 - n) m) ones)) [0;1;2;3]) /\
  derivable Σ (j_tm Γ (TransportSourceCommaMorphism.coordinate_span_check N X c y x drop last)
    (eqq N X y x (span (mH N X) c y x j drop) last)).

Proof.
  intros checked E_type X_type S_type W_type p_type a_type b_type h_type r_type J ah bh rho σ τ m ones.
  cbv zeta.
  set (P := gen (pull_sg E S_ X p b)).
  set (Q := gen (pull_sg E W X p bh)).
  set (M := P 0). set (N := Q 0).
  set (z := thenm M E X (P 1) p). set (z' := thenm N E X (Q 1) p).
  set (a0 := thenm M S_ X (P 2) a). set (a1 := thenm N W X (Q 2) ah).
  set (phi := hd (var 0) τ). set (phi' := hd (var 0) σ).
  set (components := full_star_transport_lower_components v s E X p S_ b a r W h).
  set (k := nth 2 components (var 0)). set (i := nth 1 components (var 0)).
  set (j := hd (var 0) components).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as bh_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type a_type) as ah_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type) as M_total.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_total.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type S_type X_type p_type b_type)
    as [M_base M_square].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type)
    as [N_base N_square].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type E_type X_type M_total p_type) as z_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type E_type X_type N_total p_type) as z'_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type S_type X_type M_base a_type) as a0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type N_base ah_type) as a1_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W S_ X h b a r
    checked W_type S_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s M S_ X (P 2) z b a (P 3) r
    M_type S_type X_type M_base z_type b_type a_type M_square r_type) as phi_type.
  pose proof (full_star_comma_point_arrow_typed Σ Γ v s N W X (Q 2) z' bh ah (Q 3) rho
    N_type W_type X_type N_base z'_type bh_type ah_type N_square rho_type) as phi'_type.
  pose proof (full_star_transport_lower_components_typed Σ Γ v s E X p S_ b a r W h
    checked E_type S_type X_type W_type p_type b_type a_type h_type) as lower_types.
  cbn zeta in lower_types.
  destruct lower_types as (k_type & i_type & j_type).
  change (derivable Σ (j_tm Γ k (mapT N M))) in k_type.
  change (derivable Σ (j_tm Γ i (eqm N E (carried_ (part_at J σ 1) [k;M])
    (thenm N M E k (P 1))))) in i_type.
  change (derivable Σ (j_tm Γ j (eqm N X (carried_ (part_at J σ 2) [i;k;P 1;M])
    (thenm N M X k a0)))) in j_type.
  pose proof (full_star_source_change_typed _ _ _ _ _ _ _ _ _ checked E_type S_type X_type W_type
    p_type b_type h_type) as source.
  apply Forall_cons_iff in source as [_ source].
  apply Forall_cons_iff in source as [eb_type _].
  pose proof (full_star_transport_source_path_typed Σ Γ v s E X p S_ a b r W h
    checked E_type X_type S_type W_type p_type a_type b_type h_type r_type) as comparison.
  cbn zeta in comparison.
  destruct comparison as (bZ_type & bX_type & path_type).
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type z_type) as old_l_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type a0_type) as old_r_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s N M X k z a0 phi
    checked N_type M_type X_type k_type z_type a0_type phi_type) as old_type.
  destruct (FullStarCommaLowerComponents.comma_map_parts v s E X p σ) as [first_part second_part].
  destruct (pull_first_part_drop_typed Σ Γ E X p N (Q 1) a1 phi' M k checked E_type N_type N_total M_type k_type)
    as [c1_type d1_type].
  change (part_at J σ 1 = part_at (pull_sg E X X p (id_ob X)) σ 1) in first_part.
  change (part_at J σ 2 = part_at (pull_sg E X X p (id_ob X)) σ 2) in second_part.
  change (derivable Σ (j_tm Γ (carried_ (part_at (pull_sg E X X p (id_ob X)) σ 1) [k;M])
    (mapT N E))) in c1_type.
  change (derivable Σ (j_tm Γ (drop_ (part_at (pull_sg E X X p (id_ob X)) σ 1) [k;M])
    (eqm N E (carried_ (part_at (pull_sg E X X p (id_ob X)) σ 1) [k;M]) (Q 1)))) in d1_type.
  rewrite <- first_part in c1_type, d1_type.
  pose proof i_type as i_pull. rewrite first_part in i_pull.
  destruct (pull_second_part_drop_typed Σ Γ E X p N (Q 1) a1 phi' M (P 1) k i checked E_type X_type N_type
    N_total a1_type M_type M_total k_type i_pull) as [c2_type d2_type].
  change (derivable Σ (j_tm Γ (carried_ (part_at (pull_sg E X X p (id_ob X)) σ 2) [i;k;P 1;M])
    (mapT N X))) in c2_type.
  change (derivable Σ (j_tm Γ (drop_ (part_at (pull_sg E X X p (id_ob X)) σ 2) [i;k;P 1;M])
    (eqm N X (carried_ (part_at (pull_sg E X X p (id_ob X)) σ 2) [i;k;P 1;M]) a1))) in d2_type.
  rewrite <- second_part in c2_type, d2_type.
  pose proof (full_star_source_coordinate_typed Σ Γ N M E X k (P 1) p (Q 1)
    (carried_ (part_at J σ 1) [k;M]) (drop_ (part_at J σ 1) [k;M]) _
    N_type M_type E_type X_type k_type M_total p_type N_total c1_type d1_type eb_type) as hz.
  pose proof (full_star_target_coordinate_typed Σ Γ N X (carried_ (part_at J σ 2) [i;k;P 1;M])
    (thenm N M X k a0) a1 (drop_ (part_at J σ 2) [i;k;P 1;M]) _
    N_type X_type c2_type old_r_type a1_type d2_type bX_type) as hx.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked hz)) as hz_shape.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked hx)) as hx_shape.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ hz_shape) as [_ [L_type _]].
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ hx_shape) as [_ [R_type _]].
  pose proof (restore_comma_arrow_typed Σ Γ v s N X (thenm N M X k z) (thenm N M X k a0)
    z' a1 _ _ _ _ _ _ _ _ _ N_type X_type old_l_type old_r_type z'_type a1_type bZ_type bX_type
    L_type R_type old_type phi'_type path_type hz hx) as lower.
  pose proof (lax_comma_natural_arrow_typed Σ Γ v s E X p N (Q 1) a1 phi' M (P 1) a0 k i j
    checked E_type X_type p_type N_type N_total a1_type phi'_type M_type M_total a0_type k_type i_type j_type) as upper.
  set (carried := carried_ (part_at J σ 3) [j;i;k;a0;P 1;M]).
  set (moved := lax_comma_moved_arrow v s E X p N (Q 1) a1 phi' M (P 1) a0 k i j).
  set (old := prefix_oriented v s N M X k z a0 phi).
  assert (vertices : derivable Σ (j_tm Γ carried (arrv v s N X (thenm N M X k z) (thenm N M X k a0))) /\
    derivable Σ (j_tm Γ moved (arrv v s N X (thenm N M X k z) (thenm N M X k a0)))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked upper)) as shape.
    destruct v; destruct (reflexivity_cell_premises _ _ _ _ _ _ _ shape) as [_ [ct [mt _]]];
      exact (conj ct mt). }
  destruct vertices as [carried_type moved_type].
  pose proof (directed_arrow_equality_chain_typed Σ Γ v s N X (thenm N M X k z) (thenm N M X k a0)
    carried moved old _ _ checked N_type X_type old_l_type old_r_type carried_type moved_type old_type upper lower) as comparison.
  split; [|exact hx].
  cbn [map nth skipn Nat.sub].
  repeat (apply Forall_cons; [|try apply Forall_nil]).
  - exact k_type.
  - change (derivable Σ (j_tm Γ i (mor_ty Last (entries (comma_sg v s E X p)) 1
      [phi';a1;Q 1;N] [phi;a0;P 1;M] [k]
      (one_mor Last (entries (comma_sg v s E X p)) [phi';a1;Q 1;N])))).
    rewrite full_star_comma_total_morphism_shape. exact i_type.
  - change (derivable Σ (j_tm Γ j (mor_ty Last (entries (comma_sg v s E X p)) 2
      [phi';a1;Q 1;N] [phi;a0;P 1;M] [i;k]
      (one_mor Last (entries (comma_sg v s E X p)) [phi';a1;Q 1;N])))).
    rewrite full_star_comma_target_morphism_shape. exact j_type.
  - change (derivable Σ (j_tm Γ (hd (var 0) m) (mor_ty Last (entries (comma_sg v s E X p)) 3
      [phi';a1;Q 1;N] [phi;a0;P 1;M] [j;i;k]
      (one_mor Last (entries (comma_sg v s E X p)) [phi';a1;Q 1;N])))).
    rewrite full_star_comma_directed_morphism_shape, prefix_arrow_type. exact comparison.
Qed.
