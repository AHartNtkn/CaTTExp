(* Compatible binary multimaps give a pullback cone on their ordered tensor. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPostcompositionComparisons OrderedTensorBeta OrderedTensorDirectBeta
  OrderedTensorEta OrderedTensorSources PlanarPostcompositionTyping Presupposition ProductProjectionTyping PullbackFormation
  ContractionReflexivity EqualityTelescopeFormation ResidualFormation TensorUnit.
Import ListNotations.

Local Definition binary_eq_chain A B X x y z h k :=
  let reverse := equality_span_map [A; B] X x y x h (reflT (maps [A; B] X) x) in
  equality_span_map [A; B] X y x z reverse k.

Local Lemma binary_eq_chain_typed Σ Γ A B X x y z h k :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (maps [A; B] X)) ->
  derivable Σ (j_tm Γ x (maps [A; B] X)) ->
  derivable Σ (j_tm Γ y (maps [A; B] X)) ->
  derivable Σ (j_tm Γ z (maps [A; B] X)) ->
  derivable Σ (j_tm Γ h (eqT (maps [A; B] X) x y)) ->
  derivable Σ (j_tm Γ k (eqT (maps [A; B] X) y z)) ->
  derivable Σ (j_tm Γ (binary_eq_chain A B X x y z h k) (eqT (maps [A; B] X) x z)).
Proof.
  intros checked formed x_type y_type z_type h_type k_type.
  assert (right : derivable Σ (j_tm Γ (reflT (maps [A; B] X) x) (eqT (maps [A; B] X) x x))).
  { unfold reflT. apply (refl_at_typed Σ Γ 2 (maps [A; B] X) x x). exact (equality_type_formation_at_last_gap Σ Γ (maps [A; B] X) x x formed x_type x_type). }
  unfold binary_eq_chain. apply equality_span_map_typed; try assumption.
  now apply equality_span_map_typed.
Qed.

Definition bundled_binary_post_beta A B E X m p :=
  let inputs := [A; B] in
  let V := ordered_tensor_source inputs in let g := ordered_tensor_generator inputs in
  let leg := bundle_multimap inputs E m in
  let shown := binary_comp A B V E g leg in
  equality_span_map inputs X (binary_comp A B E X shown p)
    (binary_comp A B V X g (thenm V E X leg p)) (binary_comp A B E X m p)
    (binary_assoc A B V E X g leg p)
    (binary_post_equation A B E X shown m (bundle_multimap_direct_beta inputs E m) p).

Theorem bundled_binary_post_beta_typed Σ Γ A B E X m p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let inputs := [A; B] in let V := ordered_tensor_source inputs in
  let g := ordered_tensor_generator inputs in let leg := bundle_multimap inputs E m in
  derivable Σ (j_tm Γ (bundled_binary_post_beta A B E X m p)
    (eqT (maps inputs X) (binary_comp A B V X g (thenm V E X leg p)) (binary_comp A B E X m p))).
Proof.
  intros checked A_type B_type E_type X_type m_type p_type inputs V generator leg.
  assert (inputs_type : Forall (fun Z => derivable Σ (j_tm Γ Z star)) inputs) by (unfold inputs; now repeat constructor).
  pose proof (term_context _ _ _ _ A_type) as ctx.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Σ Γ inputs checked ctx inputs_type) as V_type.
  pose proof (ordered_tensor_generator_typed Σ Γ inputs checked ctx inputs_type) as gen_type.
  pose proof (bundle_multimap_typed Σ Γ inputs E m checked inputs_type E_type m_type) as leg_type.
  pose proof (bundle_multimap_direct_beta_typed Σ Γ inputs E m checked inputs_type E_type m_type) as beta.
  set (shown := binary_comp A B V E generator leg).
  assert (shown_type : derivable Σ (j_tm Γ shown (maps inputs E))).
  { exact (planar_postcomposition_typed Σ Γ inputs V E generator leg checked inputs_type V_type E_type gen_type leg_type). }
  pose proof (thenm_typed Σ Γ V E X leg p V_type E_type X_type leg_type p_type) as map_type.
  unfold bundled_binary_post_beta. fold inputs V generator leg shown.
  eapply equality_span_map_typed.
  - exact checked.
  - apply maps_formation_iff. split; [exact ctx|]. now split.
  - exact (planar_postcomposition_typed Σ Γ inputs E X shown p checked inputs_type E_type X_type shown_type p_type).
  - exact (planar_postcomposition_typed Σ Γ inputs V X generator _ checked inputs_type V_type X_type gen_type map_type).
  - exact (planar_postcomposition_typed Σ Γ inputs E X m p checked inputs_type E_type X_type m_type p_type).
  - now apply binary_assoc_typed.
  - now apply binary_post_equation_typed.
Qed.

Definition bundled_binary_pullback_square A B E S X p t m n c :=
  let inputs := [A; B] in let V := ordered_tensor_source inputs in let generator := ordered_tensor_generator inputs in
  let l := binary_comp A B V X generator (thenm V E X (bundle_multimap inputs E m) p) in
  let u := binary_comp A B E X m p in let v := binary_comp A B S X n t in
  ordered_tensor_planar_unique inputs X v
    (thenm V E X (bundle_multimap inputs E m) p) (thenm V S X (bundle_multimap inputs S n) t)
    (binary_eq_chain A B X l u v (bundled_binary_post_beta A B E X m p) c)
    (bundled_binary_post_beta A B S X n t).

Theorem bundled_binary_pullback_square_typed Σ Γ A B E S X p t m n c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ m (maps [A; B] E)) ->
  derivable Σ (j_tm Γ n (maps [A; B] S)) ->
  derivable Σ (j_tm Γ c (eqT (maps [A; B] X) (binary_comp A B E X m p) (binary_comp A B S X n t))) ->
  let inputs := [A; B] in let V := ordered_tensor_source inputs in
  derivable Σ (j_tm Γ (bundled_binary_pullback_square A B E S X p t m n c)
    (eqm V X (thenm V E X (bundle_multimap inputs E m) p) (thenm V S X (bundle_multimap inputs S n) t))).
Proof.
  intros checked A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type inputs V.
  assert (inputs_type : Forall (fun Z => derivable Σ (j_tm Γ Z star)) inputs) by (unfold inputs; now repeat constructor).
  pose proof (term_context _ _ _ _ A_type) as ctx.
  assert (maps_type : derivable Σ (j_ty Γ (maps inputs X))) by (apply maps_formation_iff; now repeat split).
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Σ Γ inputs checked ctx inputs_type) as V_type.
  pose proof (ordered_tensor_generator_typed Σ Γ inputs checked ctx inputs_type) as gen_type.
  pose proof (bundle_multimap_typed Σ Γ inputs E m checked inputs_type E_type m_type) as m_leg.
  pose proof (bundle_multimap_typed Σ Γ inputs S n checked inputs_type S_type n_type) as n_leg.
  pose proof (thenm_typed Σ Γ V E X _ p V_type E_type X_type m_leg p_type) as left_map.
  pose proof (thenm_typed Σ Γ V S X _ t V_type S_type X_type n_leg t_type) as right_map.
  pose proof (planar_postcomposition_typed Σ Γ inputs E X m p checked inputs_type E_type X_type m_type p_type) as middle.
  pose proof (planar_postcomposition_typed Σ Γ inputs S X n t checked inputs_type S_type X_type n_type t_type) as bottom.
  pose proof (planar_postcomposition_typed Σ Γ inputs V X _ _ checked inputs_type V_type X_type gen_type left_map) as top.
  unfold bundled_binary_pullback_square. fold inputs V.
  apply ordered_tensor_planar_unique_typed; try assumption.
  - apply binary_eq_chain_typed; try assumption. now apply bundled_binary_post_beta_typed.
  - now apply bundled_binary_post_beta_typed.
Qed.

Definition bundled_binary_pullback_cylinder A B E S X p t m n c :=
  let inputs := [A; B] in let V := ordered_tensor_source inputs in
  let cone := into_pull E S X p t V (bundle_multimap inputs E m) (bundle_multimap inputs S n)
    (bundled_binary_pullback_square A B E S X p t m n c) in
  binary_comp A B V (pull E S X p t) (ordered_tensor_generator inputs) cone.

Theorem bundled_binary_pullback_cylinder_typed Σ Γ A B E S X p t m n c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ m (maps [A; B] E)) ->
  derivable Σ (j_tm Γ n (maps [A; B] S)) ->
  derivable Σ (j_tm Γ c (eqT (maps [A; B] X) (binary_comp A B E X m p) (binary_comp A B S X n t))) ->
  derivable Σ (j_tm Γ (bundled_binary_pullback_cylinder A B E S X p t m n c)
    (maps [A; B] (pull E S X p t))).
Proof.
  intros checked A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type.
  set (inputs := [A; B]).
  set (V := ordered_tensor_source inputs).
  assert (inputs_type : Forall (fun Z => derivable Σ (j_tm Γ Z star)) inputs) by (unfold inputs; now repeat constructor).
  pose proof (term_context _ _ _ _ A_type) as ctx.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Σ Γ inputs checked ctx inputs_type) as V_type.
  pose proof (ordered_tensor_generator_typed Σ Γ inputs checked ctx inputs_type) as gen_type.
  pose proof (bundle_multimap_typed Σ Γ inputs E m checked inputs_type E_type m_type) as m_leg.
  pose proof (bundle_multimap_typed Σ Γ inputs S n checked inputs_type S_type n_type) as n_leg.
  pose proof (bundled_binary_pullback_square_typed Σ Γ A B E S X p t m n c checked
    A_type B_type E_type S_type X_type p_type t_type m_type n_type c_type) as square.
  pose proof (into_pull_typed Σ Γ E S X p t V _ _ _ checked E_type S_type X_type p_type t_type
    V_type m_leg n_leg square) as cone.
  pose proof (pull_typed Σ Γ E S X p t checked E_type S_type X_type p_type t_type) as B_type'.
  exact (planar_postcomposition_typed Σ Γ inputs V (pull E S X p t) _ _ checked inputs_type
    V_type B_type' gen_type cone).
Qed.
