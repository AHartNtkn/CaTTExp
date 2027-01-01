(* The actual transport coordinate comparison (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaCoordinateNaturality ContractionReflexivityTyping
  FullStarCommaArguments FullStarCommaPoint FullStarDirectedMotionTyping FullStarDirectedSource FullStarTransportCommaMorphismTyping
  LastMapNaturalitySyntax Presupposition ProductProjectionTyping ResultTypeFormation ResidualFormation TransportSourceArrowPath
  TransportSourceCommaMorphism TransportSourceEndpoint TransportCoordinateComparison PullbackConeComparison.
From CaTTExp.Derived Require Import FullStarCommaCoordinateNaturality FullStarTransportNaturality.
Import ListNotations.

Local Lemma coordinate_paste_typed Σ Γ W X a b x y z f g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ g (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ (glue (view (eqm W X a b)) [x;y;z] [(0,1,f);(1,2,g)] 0 2) (eqq W X a b x z)).
Proof.
  intros checked f_type g_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as f_shape.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked g_type)) as g_shape.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ f_shape) as (base & x_type & y_type & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ g_shape) as (_ & _ & z_type & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ base) as (maps & a_type & b_type & _).
  apply maps_formation_iff in maps as (_ & X_type & inputs).
  pose proof (Forall_inv inputs) as W_type.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W X a b x y z f g
    W_type X_type a_type b_type x_type y_type z_type f_type g_type).
Qed.

Theorem full_star_transport_coordinate_typed Σ Γ v s E X p S_ a b r W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT S_ X)) ->
  derivable Σ (j_tm Γ b (mapT S_ X)) -> derivable Σ (j_tm Γ h (mapT W S_)) ->
  derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let J := comma_sg v s E X p in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let rho := prefix_oriented v s W S_ X h b a r in
  let σ := full_star_comma_point v s E X p W bh ah rho in
  let τ := full_star_comma_point v s E X p S_ b a r in
  let m := transport_source_comma_morphism v s E X p S_ a b r W h in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in
  let k := nth 3 m (var 0) in
  let y := thenm N M X k (nth 1 τ (var 0)) in let x := nth 1 σ (var 0) in
  let ng := natural_last_map J σ τ m X (var 1) in
  let last := source_change_last_endpoint E X p S_ a b W h in
  derivable Σ (j_tm Γ (transport_coordinate_comparison v s E X p σ τ m last)
    (eqq N X y x ng last)).
Proof.
  intros checked E_type X_type S_type W_type p_type a_type b_type h_type r_type J ah bh rho σ τ m
    N M k y x ng last.
  set (i := nth 2 m (var 0)). set (j := nth 1 m (var 0)).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type a_type) as ah_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as bh_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W S_ X h b a r checked
    W_type S_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p W bh ah rho checked
    E_type X_type W_type p_type bh_type ah_type rho_type) as source.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p S_ b a r checked
    E_type X_type S_type p_type b_type a_type r_type) as target.
  pose proof (full_star_transport_comma_arguments_typed Σ Γ v s E X p S_ a b r W h checked
    E_type X_type S_type W_type p_type a_type b_type h_type r_type) as morphism.
  destruct (full_star_transport_comma_morphism_checked Σ Γ v s E X p S_ a b r W h checked
    E_type X_type S_type W_type p_type a_type b_type h_type r_type) as [_ endpoint].
  assert (source_slots : σ = [hd (var 0) σ; x; nth 2 σ (var 0); N]) by reflexivity.
  assert (target_slots : τ = [hd (var 0) τ; nth 1 τ (var 0); nth 2 τ (var 0); M]) by reflexivity.
  assert (morphism_slots : m = [hd (var 0) m; j; i; k]) by reflexivity.
  pose proof (full_star_comma_coordinate_naturality_typed Σ Γ v s E X p N (nth 2 σ (var 0)) x
    (hd (var 0) σ) M (nth 2 τ (var 0)) (nth 1 τ (var 0)) (hd (var 0) τ)
    k i j (hd (var 0) m) checked E_type X_type p_type) as coordinate.
  cbv zeta in coordinate.
  rewrite <- source_slots, <- target_slots, <- morphism_slots in coordinate.
  exact (coordinate_paste_typed _ _ _ _ _ _ _ _ _ _ _ checked (coordinate source target morphism) endpoint).
Qed.
