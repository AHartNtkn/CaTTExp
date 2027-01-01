(* Transport the reverse input to the original left cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition DirectedArrowEquality
  DirectedEndpointTransportLaws LaxCommaProjectionTransport Presupposition ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow PullbackSquarePastingLaws ResultTypeFormation
  SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.

Section SourcePaths.
Context (W T E a u t rs ns coord reassoc nest : tm).
Local Definition left := thenm W T E u a.
Local Definition right := thenm W T E t a.
Local Definition reverse_source :=
  cylinder_endpoint_chain W E rs right ns
    (unary_map_span W E left rs right reassoc (post W T E a u t coord)) nest.
Local Definition point_source :=
  cylinder_endpoint_chain W E left right ns
    (reverse_map_equality W E right left (post W T E a t u (reverse_map_equality W T u t coord))) nest.
Local Definition source_type :=
  eqq W E left ns (cylinder_endpoint_chain W E left rs ns reassoc reverse_source) point_source.
End SourcePaths.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 2); mapT (v 0) (v 2); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 7)].
Local Definition source_comparison W T E a u t rs ns coord reassoc nest :=
  gencoh parameters (source_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; T; E; a; u; t; rs; ns; coord; reassoc; nest].

Local Lemma source_comparison_typed Sigma Gamma W T E a u t rs ns coord reassoc nest :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma u (mapT W T)) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) -> derivable Sigma (j_tm Gamma rs (mapT W E)) ->
  derivable Sigma (j_tm Gamma ns (mapT W E)) -> derivable Sigma (j_tm Gamma coord (eqm W T u t)) ->
  derivable Sigma (j_tm Gamma reassoc (eqm W E (left W T E a u) rs)) ->
  derivable Sigma (j_tm Gamma nest (eqm W E (right W T E a t) ns)) ->
  derivable Sigma (j_tm Gamma (source_comparison W T E a u t rs ns coord reassoc nest)
    (source_type W T E a u t rs ns coord reassoc nest)).
Proof.
  intros W_type T_type E_type a_type u_type t_type rs_type ns_type coord_type reassoc_type nest_type.
  set (D := tel_ctx parameters).
  set (C := source_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [nest; reassoc; coord; ns; rs; t; u; a; E; T; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 64 42).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition target_type W E z :=
  let r := reflT (mapT W E) z in
  eqq W E z z (cylinder_endpoint_chain W E z z z r r) (reverse_map_equality W E z z r).
Local Definition target_comparison W E z :=
  gencoh [star; star; mapT (v 0) (v 1)] (target_type (v 0) (v 1) (v 2)) [W; E; z].
Local Lemma target_comparison_typed Sigma Gamma W E z :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma (target_comparison W E z) (target_type W E z)).
Proof.
  intros W_type E_type z_type.
  set (D := tel_ctx [star; star; mapT (v 0) (v 1)]).
  set (C := target_type (v 2) (v 1) (v 0)).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C [z; E; W]) (C[^ [z; E; W]]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C [z; E; W] 38 26).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Section Arrow.
Context (variance : sign) (side : side) (W T E a u t rs ns z coord reassoc nest w : tm).
Local Definition src := left W T E a u.
Local Definition first := reverse_source W T E a u t rs ns coord reassoc nest.
Local Definition point := point_source W T E a u t ns coord nest.
Local Definition r := reflT (mapT W E) z.
Local Definition reversed_r := reverse_map_equality W E z z r.
Local Definition partial := move variance side W E ns z rs z first r w.
Local Definition restored := move variance side W E rs z src z reassoc r partial.
Local Definition combined_source := cylinder_endpoint_chain W E src rs ns reassoc first.
Local Definition combined_target := cylinder_endpoint_chain W E z z z r r.
Local Definition joined := move variance side W E ns z src z combined_source combined_target w.
Local Definition direct := move variance side W E ns z src z point reversed_r w.
Local Definition regrouped := ChiTriangleTransportCancellation.pair_transport variance side W E
  ns z rs z src z first r reassoc r w.
Local Definition replaced := directed_endpoint_transport_congruence variance side W E ns z src z
  combined_source combined_target point reversed_r w w
  (source_comparison W T E a u t rs ns coord reassoc nest) (target_comparison W E z) (reflT (arrv variance side W E ns z) w).
Definition chi_reverse_left_arrow :=
  LaxCommaProjectionTransport.chain variance side W E src z restored direct restored
    (directed_arrow_equality_chain variance side W E src z restored joined direct regrouped replaced)
    (reflT (arrv variance side W E src z) restored).

Definition chi_reverse_left_arrow_type := eqT (arrv variance side W E src z) direct restored.

Theorem chi_reverse_left_arrow_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) -> derivable Sigma (j_tm Gamma u (mapT W T)) ->
  derivable Sigma (j_tm Gamma t (mapT W T)) -> derivable Sigma (j_tm Gamma rs (mapT W E)) ->
  derivable Sigma (j_tm Gamma ns (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma coord (eqm W T u t)) ->
  derivable Sigma (j_tm Gamma reassoc (eqm W E src rs)) ->
  derivable Sigma (j_tm Gamma nest (eqm W E (right W T E a t) ns)) ->
  derivable Sigma (j_tm Gamma first (eqm W E rs ns)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W E ns z)) ->
  derivable Sigma (j_tm Gamma chi_reverse_left_arrow chi_reverse_left_arrow_type).
Proof.
  intros registry W_type T_type E_type a_type u_type t_type rs_type ns_type z_type
    coord_type reassoc_type nest_type first_type w_type.
  pose proof (thenm_typed Sigma Gamma W T E u a W_type T_type E_type u_type a_type) as src_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as refl_z.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E ns z rs z first r w
    W_type E_type ns_type z_type rs_type z_type first_type refl_z w_type) as partial_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E rs z src z reassoc r partial
    W_type E_type rs_type z_type src_type z_type reassoc_type refl_z partial_type) as restored_type.
  pose proof (ChiTriangleTransportCancellation.pair_transport_typed Sigma Gamma variance side W E ns z rs z src z
    first r reassoc r w registry W_type E_type restored_type) as grouped.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E src z
    _ _ _ registry grouped) as (_ & joined_type).
  pose proof (source_comparison_typed Sigma Gamma W T E a u t rs ns coord reassoc nest W_type T_type E_type
    a_type u_type t_type rs_type ns_type coord_type reassoc_type nest_type) as source_eq.
  pose proof (target_comparison_typed Sigma Gamma W E z W_type E_type z_type) as target_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry source_eq)) as source_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ source_formed) as (_ & source1_type & source2_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry target_eq)) as target_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ target_formed) as (_ & target1_type & target2_type & _).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E ns z w registry w_type) as w_refl.
  pose proof (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W E ns z src z _ _ _ _ w w _ _ _
    W_type E_type ns_type z_type src_type z_type source1_type target1_type source2_type target2_type w_type w_type
    source_eq target_eq w_refl) as normalized.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E src z
    _ _ _ registry normalized) as (_ & direct_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W E src z _ _ _ _ _ registry W_type E_type
    src_type z_type restored_type joined_type direct_type grouped normalized) as restore_comparison.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E src z restored registry restored_type) as restored_refl.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E src z _ _ _ _ _
    W_type E_type src_type z_type restored_type direct_type restored_type restore_comparison restored_refl).
Qed.
End Arrow.
