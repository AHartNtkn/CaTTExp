(* Typed comparison of restriction with source change of transport (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition PullbackEndpointProjectionPasting EndpointPathNormalForms FamilyPairEqualityReadback
  FamilyPostedSquareTyping FibrationPremiseTyping FullStarCommaPoint FullStarDirectedMotionTyping FullStarDirectedSource
  FullStarSourceChangeTyping FullStarTransportValueTyping LastMapNaturalitySyntax LastRelativeMapEquationSyntax
  Presupposition ProductProjectionTyping PullbackFormation PullbackPairProjection PullbackSquarePastingLaws
  ResultTypeFormation SelfPullCellCoherences SelfPullSupportingCoherences TransportCommaNaturality TransportCoordinateComparison TransportEquationChange TransportFamilyRestriction
  TransportFamilyValueTyping TransportSourceArrowPath TransportSourceCommaMorphism TransportSourceEndpoint TransportSourcePair TransportSourcePairTyping TransportSourcePullback.
From CaTTExp.Derived Require Import FullStarTransportCoordinate FullStarTransportNaturality.
Import ListNotations.

Theorem full_star_transport_source_pair_typed Σ Γ v s G H W X a b r h :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  derivable Σ (j_tm Γ r (arrv v s H X b a)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  let F := Fam v s G in
  let ah := thenm W H X h a in let bh := thenm W H X h b in
  let rho := prefix_oriented v s W H X h b a r in
  let old := comma_pair F H X To b a r in
  let current := comma_pair F W X To bh ah rho in
  let restricted := restricted_family_map F W H X h a b old in
  let comparison := full_star_transport_source_pair v s G H W X a b r h in
  derivable Σ (j_tm Γ (fst comparison) (eq_fst current restricted)) /\
  derivable Σ (j_tm Γ (snd comparison) (eq_snd current restricted (fst comparison))).
Proof.
  intros checked family H_type W_type X_type a_type b_type r_type h_type F ah bh rho old current restricted comparison.
  set (E := fam_total F). set (p := fam_map F).
  set (P := pull_sg E H X p b).
  set (Q := pull_sg E W X p bh).
  set (J := comma_sg v s E X p).
  set (σ := full_star_comma_point v s E X p W bh ah rho).
  set (τ := full_star_comma_point v s E X p H b a r).
  set (m := transport_source_comma_morphism v s E X p H a b r W h).
  set (N := gen Q 0). set (M := gen P 0).
  set (k := pullback_source_map E H X p b W h).
  set (x := thenm N W X (gen Q 2) ah). set (y := thenm M H X (gen P 2) a).
  set (yk := thenm N M X k y).
  set (nf := comma_transport_naturality J E (part_of G 2) σ τ m).
  set (ng := natural_last_map J σ τ m X (var 1)).
  set (endpoint := source_change_last_endpoint E X p H a b W h).
  set (γ := transport_coordinate_comparison v s E X p σ τ m endpoint).
  set (f := fst_ restricted). set (e := fst_ current).
  set (equation := comma_transport_projection_naturality J E X p (part_of G 2) (part_of G 3) σ τ m).
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ah_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bh_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W H X h b a r checked
    W_type H_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  pose proof (full_star_source_change_typed Σ Γ E H X p b W h checked E_type H_type X_type W_type
    p_type b_type h_type) as lower.
  pose proof (Forall_inv lower) as k_type.
  destruct (full_star_transport_value_typed Σ Γ v s G H X b a r checked family X_type H_type b_type a_type r_type)
    as [old_type old_eq].
  destruct (full_star_transport_value_typed Σ Γ v s G W X bh ah rho checked family X_type W_type bh_type ah_type rho_type)
    as [e_type c_type].
  destruct (restricted_family_map_typed Σ Γ F W H X h a b old checked E_type X_type H_type W_type p_type h_type
    a_type b_type old_type old_eq) as [f_type q_type].
  destruct (full_star_transport_naturality_typed Σ Γ v s G H X a b r W h checked family X_type H_type
    W_type a_type b_type h_type r_type) as (nf_type & ng_type & equation_type).
  pose proof (full_star_transport_coordinate_typed Σ Γ v s E X p H a b r W h checked E_type X_type
    H_type W_type p_type a_type b_type h_type r_type) as gamma_type.
  pose proof (full_star_target_projection_typed Σ Γ E H X p a b W h checked E_type H_type X_type W_type
    p_type a_type b_type h_type) as endpoint_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked old_eq))) as (_ & _ & y_type & _).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked ng_type))) as (_ & _ & x_type & _).
  cbv zeta in equation_type.
  fold F E p J ah bh rho in equation_type.
  fold σ τ m current old in equation_type.
  fold nf ng equation in equation_type.
  change (nth 3 σ (var 0)) with N in equation_type.
  change (nth 3 τ (var 0)) with M in equation_type.
  change (nth 3 m (var 0)) with k in equation_type.
  change (nth 1 σ (var 0)) with x in equation_type.
  change (nth 1 τ (var 0)) with y in equation_type.
  rewrite transport_relative_equation_shape in equation_type.
  exact (transport_source_pair_from_paths_typed Σ Γ N M E X k p y x endpoint nf ng γ equation
    old e (snd_ current) checked N_type M_type E_type X_type k_type p_type y_type x_type
    old_type e_type f_type old_eq c_type q_type
    nf_type ng_type endpoint_type gamma_type equation_type).
Qed.
