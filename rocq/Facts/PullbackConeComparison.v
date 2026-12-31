(* Comparing the canonical pullback map with a map whose cone square agrees. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ContractionReflexivityTyping Presupposition ProductProjectionTyping
  PullbackConeUniqueness PullbackFormation PullbackSquareComponent PullbackSquareNaturality
  ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5); eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)].

Local Definition square_chain W X a b x y z f g :=
  gencoh parameters (eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 6)) [W; X; a; b; x; y; z; f; g].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma square_chain_typed Σ Γ W X a b x y z f g :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (eqm W X a b)) -> derivable Σ (j_tm Γ y (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (eqm W X a b)) -> derivable Σ (j_tm Γ f (eqq W X a b x y)) ->
  derivable Σ (j_tm Γ g (eqq W X a b y z)) ->
  derivable Σ (j_tm Γ (square_chain W X a b x y z f g) (eqq W X a b x z)).
Proof.
  intros W_type X_type a_type b_type x_type y_type z_type f_type g_type.
  set (D := tel_ctx parameters).
  set (C := eqq (v 8) (v 7) (v 6) (v 5) (v 4) (v 2)).
  set (args := [g; f; z; y; x; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 19). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Comparison.
Context (E S X p t W e x square k h1 h2 : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition input := [square; x; e; W].
Local Definition left := thenm U E X a p.
Local Definition right := thenm U S X b t.
Local Definition left_at := thenm W U X k left.
Local Definition right_at := thenm W U X k right.
Local Definition restricted := wh W U X k left right (gen P 3).
Local Definition pasted := pullback_square_paste E S X p t W e x square U a b k h1 h2.
Local Definition carried := pullback_morphism_square_carried E S X p t W e x square k h1 h2.

Definition pullback_cone_square_agreement := eqq W X left_at right_at pasted restricted.
Definition pullback_cone_from_square c :=
  let natural := pullback_square_naturality E S X p t W e x square U a b k h1 h2 in
  let h3 := square_chain W X left_at right_at carried pasted restricted natural c in
  pullback_cone_to_center E S X p t W e x square [h3; h2; h1; k].

Theorem pullback_cone_from_square_typed Σ Γ c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W S)) ->
  derivable Σ (j_tm Γ square (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ h1 (pullback_first_morphism_type E S X p t W e x square k)) ->
  derivable Σ (j_tm Γ h2 (pullback_second_morphism_type E S X p t W e x square k h1)) ->
  derivable Σ (j_tm Γ c pullback_cone_square_agreement) ->
  derivable Σ (j_tm Γ (pullback_cone_from_square c) (eqm W U (into_pull E S X p t W e x square) k)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type square_type k_type h1_type h2_type c_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as a_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [b_type _].
  pose proof (thenm_typed Σ Γ U E X a p U_type E_type X_type a_type p_type) as left_type.
  pose proof (thenm_typed Σ Γ U S X b t U_type S_type X_type b_type t_type) as right_type.
  pose proof (thenm_typed Σ Γ W U X k left W_type U_type X_type k_type left_type) as A_type.
  pose proof (thenm_typed Σ Γ W U X k right W_type U_type X_type k_type right_type) as B_type.
  pose proof (pullback_square_naturality_typed Σ Γ E S X p t W e x square U a b k h1 h2
    registry E_type S_type X_type p_type t_type W_type e_type x_type square_type U_type a_type b_type k_type h1_type h2_type)
    as natural.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry natural)) as natural_formed.
  apply typed_cell_endpoints in natural_formed as [carried_type pasted_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry c_type)) as comparison_formed.
  apply typed_cell_endpoints in comparison_formed as [_ restricted_type].
  pose proof (square_chain_typed Σ Γ W X left_at right_at carried pasted restricted _ c
    W_type X_type A_type B_type carried_type pasted_type restricted_type natural c_type) as h3_type.
  unfold pullback_cone_from_square.
  apply pullback_cone_to_center_typed; try assumption.
  apply pullback_cone_morphism_arguments_typed; try assumption.
  - now apply pull_signature_formed.
  - exact (eq_rect_r (fun A => derivable Σ (j_tm Γ h1 A)) h1_type
      (pullback_first_morphism_row E S X p t W e x square k)).
  - exact (eq_rect_r (fun A => derivable Σ (j_tm Γ h2 A)) h2_type
      (pullback_second_morphism_row E S X p t W e x square k h1)).
  - exact (eq_rect_r (fun A => derivable Σ (j_tm Γ (square_chain W X left_at right_at carried pasted restricted
        (pullback_square_naturality E S X p t W e x square U a b k h1 h2) c) A)) h3_type
      (pullback_square_morphism_row E S X p t W e x square k h1 h2)).
Qed.
End Comparison.

Section FromProjections.
Context (E S X p t W e x square k beta_total beta_base : tm).
Local Definition pullback_signature := pull_sg E S X p t.
Local Definition cone_args := [square; x; e; W].
Local Definition apex := gen pullback_signature 0.
Local Definition first_projection := gen pullback_signature 1.
Local Definition second_projection := gen pullback_signature 2.
Local Definition target_total := thenm W apex E k first_projection.
Local Definition target_base := thenm W apex S k second_projection.
Local Definition first_part := part_at pullback_signature cone_args 1.
Local Definition second_part := part_at pullback_signature cone_args 2.

Local Definition projection_to_morphism Y x u v' drop beta :=
  unary_map_span W Y x u v' (reverse_map_equality W Y u x drop) (reverse_map_equality W Y v' x beta).

Local Lemma projection_to_morphism_typed Σ Γ Y x0 u v' drop beta :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ x0 (mapT W Y)) ->
  derivable Σ (j_tm Γ u (mapT W Y)) -> derivable Σ (j_tm Γ v' (mapT W Y)) ->
  derivable Σ (j_tm Γ drop (eqm W Y u x0)) -> derivable Σ (j_tm Γ beta (eqm W Y v' x0)) ->
  derivable Σ (j_tm Γ (projection_to_morphism Y x0 u v' drop beta) (eqm W Y u v')).
Proof.
  intros registry W_type Y_type x_type u_type v_type drop_type beta_type.
  unfold projection_to_morphism. apply unary_map_span_typed; try assumption.
  - now apply reverse_map_equality_typed.
  - now apply reverse_map_equality_typed.
Qed.

Local Definition first_arguments := [k; apex].
Definition pullback_cone_first_morphism :=
  projection_to_morphism E e (carried_ first_part first_arguments) target_total
    (drop_ first_part first_arguments) beta_total.
Local Definition second_arguments := [pullback_cone_first_morphism; k; first_projection; apex].
Definition pullback_cone_second_morphism :=
  projection_to_morphism S x (carried_ second_part second_arguments) target_base
    (drop_ second_part second_arguments) beta_base.

Definition pullback_cone_projection_square_agreement :=
  pullback_cone_square_agreement E S X p t W e x square k pullback_cone_first_morphism pullback_cone_second_morphism.

Definition pullback_cone_from_projections c :=
  pullback_cone_from_square E S X p t W e x square k pullback_cone_first_morphism pullback_cone_second_morphism c.

Theorem pullback_cone_from_projections_typed Σ Γ c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ x (mapT W S)) ->
  derivable Σ (j_tm Γ square (eqm W X (thenm W E X e p) (thenm W S X x t))) ->
  derivable Σ (j_tm Γ k (mapT W apex)) ->
  derivable Σ (j_tm Γ beta_total (eqm W E target_total e)) ->
  derivable Σ (j_tm Γ beta_base (eqm W S target_base x)) ->
  derivable Σ (j_tm Γ c pullback_cone_projection_square_agreement) ->
  derivable Σ (j_tm Γ (pullback_cone_from_projections c) (eqm W apex (into_pull E S X p t W e x square) k)).
Proof.
  intros registry E_type S_type X_type p_type t_type W_type e_type x_type square_type k_type beta_total_type beta_base_type c_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as apex_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as first_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [second_type _].
  pose proof (thenm_typed Σ Γ W apex E k first_projection W_type apex_type E_type k_type first_type) as target_total_type.
  pose proof (thenm_typed Σ Γ W apex S k second_projection W_type apex_type S_type k_type second_type) as target_base_type.
  destruct (pull_first_part_drop_typed Σ Γ E S (var 0) W e x (var 0) apex k
    registry E_type W_type e_type apex_type k_type) as [first_carried first_drop].
  assert (total_morphism : derivable Σ (j_tm Γ pullback_cone_first_morphism
    (pullback_first_morphism_type E S X p t W e x square k))).
  { exact (projection_to_morphism_typed Σ Γ E e (carried_ first_part first_arguments) target_total
      (drop_ first_part first_arguments) beta_total registry W_type E_type e_type
      first_carried target_total_type first_drop beta_total_type). }
  destruct (pull_second_part_drop_typed Σ Γ E S (var 0) W e x (var 0) apex first_projection k
    pullback_cone_first_morphism registry E_type S_type W_type e_type x_type apex_type first_type k_type total_morphism)
    as [second_carried second_drop].
  assert (base_morphism : derivable Σ (j_tm Γ pullback_cone_second_morphism
    (pullback_second_morphism_type E S X p t W e x square k pullback_cone_first_morphism))).
  { exact (projection_to_morphism_typed Σ Γ S x (carried_ second_part second_arguments) target_base
      (drop_ second_part second_arguments) beta_base registry W_type S_type x_type
      second_carried target_base_type second_drop beta_base_type). }
  exact (pullback_cone_from_square_typed E S X p t W e x square k
    pullback_cone_first_morphism pullback_cone_second_morphism Σ Γ c registry
    E_type S_type X_type p_type t_type W_type e_type x_type square_type k_type total_morphism base_morphism c_type).
Qed.
End FromProjections.
