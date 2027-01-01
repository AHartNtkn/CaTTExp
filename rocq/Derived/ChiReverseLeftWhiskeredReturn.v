(* Reassociate the normalized reverse left return as a whiskered forward return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping EqualityTelescopeFormation PullbackConeComparison ResultTypeFormation CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiForwardCoordinateReturn ChiLeftInverse ChiPostMapPasting ChiPostMapTriple.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.

Section Return.
Context (A W B L T b f d r j s z beta point tail : tm).
Local Definition first := thenm W B L f d.
Local Definition m := thenm A W B b f.
Local Definition raw := thenm A B L m d.
Local Definition corner := thenm A W L b first.
Local Definition left := thenm A W L b r.
Local Definition at_j x := thenm A L T x j.
Local Definition post x y p := PullbackEndpointProjectionPasting.post_path A L T j x y p.
Local Definition coord := thenm B L T d j.
Local Definition start := thenm A B T m coord.
Local Definition near := thenm A W T b (thenm W L T r j).
Local Definition goal := thenm A W T b s.
Local Definition first_edge := post raw corner (assoc3 A W B L b f d).
Local Definition middle_edge := post corner left (wh A W L b first r beta).
Local Definition last_edge :=
  chain_three_maps A T (at_j left) near goal z (assoc3 A W L T b r j)
    (wh A W T b (thenm W L T r j) s point) tail.
Definition chi_reverse_left_whiskered_expanded :=
  chain A T start (at_j raw) z
    (reverse_map_equality A T (at_j raw) start (assoc3 A B L T m d j))
    (chain_three_maps A T (at_j raw) (at_j corner) (at_j left) z first_edge middle_edge last_edge).
Definition chi_reverse_left_whiskered_route :=
  chain_three_maps A T start (thenm A W T b (thenm W B T f coord)) goal z
    (assoc3 A W B T b f coord)
    (wh A W T b (thenm W B T f coord) s (chi_left_forward_coordinate_return W B L T f d j s r beta point)) tail.
Definition chi_reverse_left_whiskered_return_type :=
  eqq A T start z chi_reverse_left_whiskered_expanded chi_reverse_left_whiskered_route.
End Return.

Local Definition parameters :=
  [star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 1) (v 3); mapT (v 3) (v 4);
   mapT (v 1) (v 4); mapT (v 0) (v 4);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)) (v 8);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 8) (v 9)) (v 10);
   eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 5) (v 10)) (v 11)].
Local Definition template :=
  lower_ty 15 (chi_reverse_left_whiskered_return_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)).
Local Lemma coherent : side_holds (s_coherent (tel_ctx parameters) template).
Proof. apply (coherent_b_sound 100). vm_compute. reflexivity. Qed.
Local Lemma context_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 85 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) template).
Proof. apply (run_sound [] 85 _ _ context_formed). vm_compute. reflexivity. Qed.
Definition chi_reverse_left_whiskered_return A W B L T b f d r j s z beta point tail :=
  coh (tel_ctx parameters) template [tail;point;beta;z;s;j;r;d;f;b;T;L;B;W;A].

Theorem chi_reverse_left_whiskered_return_typed Sigma Gamma A W B L T b f d r j s z beta point tail :
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W B)) ->
  derivable Sigma (j_tm Gamma d (mapT B L)) -> derivable Sigma (j_tm Gamma r (mapT W L)) ->
  derivable Sigma (j_tm Gamma j (mapT L T)) -> derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma beta (eqm W L (thenm W B L f d) r)) ->
  derivable Sigma (j_tm Gamma point (eqm W T (thenm W L T r j) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma (chi_reverse_left_whiskered_return A W B L T b f d r j s z beta point tail)
    (chi_reverse_left_whiskered_return_type A W B L T b f d r j s z beta point tail)).
Proof.
  intros A_type W_type B_type L_type T_type b_type f_type d_type r_type j_type s_type z_type beta_type point_type tail_type.
  set (args := [tail;point;beta;z;s;j;r;d;f;b;T;L;B;W;A]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx parameters) template args) (template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ A_type).
Qed.

Local Definition split_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition split_type W T a b c d p q r :=
  eqq W T a d (chain_three_maps W T a b c d p q r) (chain W T a b d p (chain W T b c d q r)).
Local Definition split_template :=
  lower_ty 9 (split_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Local Lemma split_coherent : side_holds (s_coherent (tel_ctx split_parameters) split_template).
Proof. apply (coherent_b_sound 65). vm_compute. reflexivity. Qed.
Local Lemma split_context : derivable [] (j_ctx (tel_ctx split_parameters)).
Proof.
  apply (run_sound [] 60 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.
Local Lemma split_formed : derivable [] (j_ty (tel_ctx split_parameters) split_template).
Proof. apply (run_sound [] 60 _ _ split_context). vm_compute. reflexivity. Qed.

Local Definition split_first W T a b c d p q r :=
  coh (tel_ctx split_parameters) split_template [r;q;p;d;c;b;a;T;W].
Local Lemma split_first_typed Sigma Gamma W T a b c d p q r :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma (chain_three_maps W T a b c d p q r) (eqm W T a d)) ->
  derivable Sigma (j_tm Gamma (split_first W T a b c d p q r) (split_type W T a b c d p q r)).
Proof.
  intros W_type T_type path.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T a b c d p q r path)
    as (a_type & b_type & c_type & d_type & p_type & q_type & r_type).
  set (args := [r;q;p;d;c;b;a;T;W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh (tel_ctx split_parameters) split_template args) (split_template[^ args]))) <: result)
  end.
  pose proof (derivable_registry_extension [] Sigma _ split_formed) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|exact split_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Normalize.
Context (A W L T b f d r j s z beta point tail composite back returned : tm).
Local Abbreviation m := (thenm A W A b f).
Local Abbreviation start := (start A W A L T b f d j).
Local Abbreviation raw := (raw A W A L b f d).
Local Abbreviation at_j := (at_j A L T j).
Local Abbreviation old := (chi_left_forward_coordinate_return A A L T m d j z d composite back).
Local Definition unassociate := reverse_map_equality A T (at_j raw) start (assoc3 A A L T m d j).
Local Definition posted := post A L T j raw d composite.
Local Definition simple := chain A T (at_j raw) (at_j d) z posted back.
Local Definition expanded :=
  chain_three_maps A T (at_j raw) (at_j (corner A W A L b f d)) (at_j (left A W L b r)) z
    (first_edge A W A L T b f d j) (middle_edge A W A L T b f d r j beta)
    (last_edge A W L T b r j s z point tail).
Local Definition grouped := chain A T start (at_j raw) z unassociate simple.
Local Definition normalized := chi_reverse_left_whiskered_expanded A W A L T b f d r j s z beta point tail.
Local Definition target := chi_reverse_left_whiskered_route A W A L T b f d r j s z beta point tail.
Local Definition trim :=
  chi_map_paste_congruence A T start (at_j raw) z unassociate unassociate simple expanded
    (reflT (eqm A T start (at_j raw)) unassociate) returned.
Definition chi_reverse_left_whiskered_normalization :=
  PullbackConeComparison.square_chain A T start z old normalized target
    (PullbackConeComparison.square_chain A T start z old grouped normalized
      (split_first A T start (at_j raw) (at_j d) z unassociate posted back) trim)
    (chi_reverse_left_whiskered_return A W A L T b f d r j s z beta point tail).
Definition chi_reverse_left_whiskered_normalization_type := eqq A T start z old target.

Local Opaque thenm wh glue assoc3 postc.
Theorem chi_reverse_left_whiskered_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma L star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma b (mapT A W)) -> derivable Sigma (j_tm Gamma f (mapT W A)) ->
  derivable Sigma (j_tm Gamma d (mapT A L)) -> derivable Sigma (j_tm Gamma r (mapT W L)) ->
  derivable Sigma (j_tm Gamma j (mapT L T)) -> derivable Sigma (j_tm Gamma s (mapT W T)) ->
  derivable Sigma (j_tm Gamma z (mapT A T)) ->
  derivable Sigma (j_tm Gamma beta (eqm W L (thenm W A L f d) r)) ->
  derivable Sigma (j_tm Gamma point (eqm W T (thenm W L T r j) s)) ->
  derivable Sigma (j_tm Gamma tail (eqm A T (thenm A W T b s) z)) ->
  derivable Sigma (j_tm Gamma old (eqm A T start z)) ->
  derivable Sigma (j_tm Gamma returned (eqq A T (at_j raw) z simple expanded)) ->
  derivable Sigma (j_tm Gamma chi_reverse_left_whiskered_normalization chi_reverse_left_whiskered_normalization_type).
Proof.
  intros registry A_type W_type L_type T_type b_type f_type d_type r_type j_type s_type z_type
    beta_type point_type tail_type old_type returned_type.
  pose proof (chi_reverse_left_whiskered_return_typed Sigma Gamma A W A L T b f d r j s z beta point tail
    A_type W_type A_type L_type T_type b_type f_type d_type r_type j_type s_type z_type beta_type point_type tail_type)
    as whiskered.
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false A T start (at_j raw) (at_j d) z unassociate posted back old_type)
    as (start_type & raw_type & _ & _ & unassociate_type & _ & _).
  pose proof (split_first_typed Sigma Gamma A T start (at_j raw) (at_j d) z unassociate posted back A_type T_type old_type)
    as rebracket.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry returned_type)) as returned_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ returned_formed) as (_ & simple_type & expanded_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry unassociate_type)) as assoc_formed.
  pose proof (refl_at_typed Sigma Gamma 1 (eqm A T start (at_j raw)) unassociate unassociate
    (equality_type_formation_at_last_gap Sigma Gamma _ _ _ assoc_formed unassociate_type unassociate_type)) as same.
  pose proof (chi_map_paste_congruence_typed Sigma Gamma A T start (at_j raw) z unassociate unassociate simple expanded
    _ _ A_type T_type start_type raw_type z_type unassociate_type unassociate_type simple_type expanded_type same returned_type)
    as trim_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry trim_type)) as trim_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ trim_formed) as (_ & grouped_type & normalized_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry whiskered)) as whiskered_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ whiskered_formed) as (_ & _ & target_type & _).
  exact (PullbackConeComparison.square_chain_typed Sigma Gamma A T start z old normalized target _ _
    A_type T_type start_type z_type old_type normalized_type target_type
    (PullbackConeComparison.square_chain_typed Sigma Gamma A T start z old grouped normalized _ _
      A_type T_type start_type z_type old_type grouped_type normalized_type rebracket trim_type) whiskered).
Qed.
End Normalize.
