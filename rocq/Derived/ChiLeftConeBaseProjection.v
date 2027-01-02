(* The left-cone projection along a map to the base retains its posted arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedEndpointTransportLaws FibrationUnaryWhiskering
  LiftArrowTransformEquations LaxCommaProjectionTransport Presupposition PullbackChiPrefixProjection ProductProjectionTyping
  ResidualFormation ResultTypeFormation RunSound SelfPullSupportingCoherences SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiLeftChangeCoordinates ChiLeftConeProjection ChiRightBaseCoordinate ChiSourceChange.
Import ListNotations.
Local Abbreviation v := var.

Section Source.
Context (W V U E h f q : tm).
Local Definition fq := thenm V U E f q.
Local Definition left := thenm W V E h fq.
Local Definition right := thenm W U E (thenm W V U h f) q.
Local Definition change_path := pullback_chi_source_change W V U E h f fq q (reflT (mapT V E) fq).
Local Definition association := reverse_map_equality W E right left (assoc3 W V U E h f q).
Local Definition source_return_type := eqq W E left right change_path association.
End Source.

Local Definition source_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3)].
Local Definition source_template := source_return_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition source_return W V U E h f q :=
  coh (tel_ctx source_parameters) source_template [q;f;h;E;U;V;W].
Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma source_return_typed Σ Γ W V U E h f q :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U E)) ->
  derivable Σ (j_tm Γ (source_return W V U E h f q) (source_return_type W V U E h f q)).
Proof.
  intros Wt Vt Ut Et ht ft qt.
  unfold source_return.
  change (source_return_type W V U E h f q) with (source_template[^ [q;f;h;E;U;V;W]]).
  assert (ty : derivable Σ (j_ty (tel_ctx source_parameters) source_template)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_ctx). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence; [exact ty| |].
  - apply (coherent_b_sound 30). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ ty)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Section Base.
Context (variance : sign) (side : side) (W V U E h f q z m k path : tm).
Local Definition a := thenm W V U h f.
Local Definition b := thenm W U E z q.
Local Definition cmp := reflT (mapT V E) (fq V U E f q).
Local Definition raw := post_lift_cell variance side W U E a z m q.
Local Definition actual := pullback_chi_left_cone_arrow variance side U E V f (fq V U E f q) q cmp W h z m.
Local Definition canonical := right_base_arrow variance side U E q V f W h z k.
Local Definition keep := reflT (mapT W E) b.
Local Definition equal_arrow :=
  directed_endpoint_transport_congruence variance side W E (right W V U E h f q) b (left W V U E h f q) b
    (change_path W V U E h f q) keep (association W V U E h f q) keep raw k
    (source_return W V U E h f q) (reflT (eqm W E b b) keep) path.
Definition chi_left_cone_base_readback :=
  chi_left_change variance side E V (fq V U E f q) W h b actual canonical equal_arrow.

Local Opaque thenm postc pre.
Local Lemma base_readback_arrows_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U E)) -> derivable Σ (j_tm Γ z (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqT (arrv variance side W E (right W V U E h f q) b) raw k)) ->
  let A := arrv variance side W E (left W V U E h f q) b in
  derivable Σ (j_tm Γ (fq V U E f q) (mapT V E)) /\
  derivable Σ (j_tm Γ b (mapT W E)) /\
  derivable Σ (j_ty Γ A) /\
  derivable Σ (j_tm Γ actual A) /\
  derivable Σ (j_tm Γ canonical A) /\
  derivable Σ (j_tm Γ equal_arrow (eqT A actual canonical)).
Proof.
  intros registry Wt Vt Ut Et ht ft qt zt path_t.
  pose proof (thenm_typed Σ Γ V U E f q Vt Ut Et ft qt) as fqt.
  pose proof (thenm_typed Σ Γ W V U h f Wt Vt Ut ht ft) as atype.
  pose proof (thenm_typed Σ Γ W U E a q Wt Ut Et atype qt) as right_t.
  pose proof (thenm_typed Σ Γ W V E h _ Wt Vt Et ht fqt) as left_t.
  pose proof (thenm_typed Σ Γ W U E z q Wt Ut Et zt qt) as bt.
  pose proof (unary_map_refl_typed Σ Γ V E (fq V U E f q) Vt Et fqt) as cmp_t.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h f (fq V U E f q) q cmp
    registry Wt Vt Ut Et ht ft fqt qt cmp_t) as change_t.
  pose proof (assoc3_typed Σ Γ W V U E h f q Wt Vt Ut Et ht ft qt) as assoc_t.
  pose proof (reverse_map_equality_typed Σ Γ W E (right W V U E h f q) (left W V U E h f q)
    _ Wt Et right_t left_t assoc_t) as back_t.
  pose proof (source_return_typed Σ Γ W V U E h f q Wt Vt Ut Et ht ft qt) as source_t.
  pose proof (unary_map_refl_typed Σ Γ W E b Wt Et bt) as keep_t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E b b keep registry keep_t) as keep_refl.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side W E (right W V U E h f q) b
    raw k path registry path_t) as [raw_t kt].
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ variance side W E (right W V U E h f q) b
    (left W V U E h f q) b (change_path W V U E h f q) keep (association W V U E h f q) keep
    raw k _ _ path Wt Et right_t bt left_t bt change_t keep_t back_t keep_t raw_t kt source_t keep_refl path_t) as compare.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side W E (left W V U E h f q) b
    actual canonical equal_arrow registry compare) as [actual_t canonical_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as arrow_t.
  repeat split; assumption.
Qed.

Theorem chi_left_cone_base_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U E)) -> derivable Σ (j_tm Γ z (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqT (arrv variance side W E (right W V U E h f q) b) raw k)) ->
  derivable Σ (j_tm Γ chi_left_cone_base_readback
    (eqm W (gen (Lsg variance side V E (fq V U E f q)) 0)
      (pullback_chi_left_cone_image variance side U E V f (fq V U E f q) q cmp W h z m)
      (right_base_cone variance side U E q V f W h z k))).
Proof.
  intros registry Wt Vt Ut Et ht ft qt zt path_t.
  destruct (base_readback_arrows_typed Σ Γ registry Wt Vt Ut Et ht ft qt zt path_t)
    as (fqt & bt & arrow_t & actual_t & canonical_t & compare).
  exact (chi_left_change_typed Σ Γ variance side E V (fq V U E f q) W h b actual canonical equal_arrow
    registry Et Vt fqt Wt ht bt arrow_t actual_t canonical_t compare).
Qed.

Definition chi_left_cone_base_readback_coordinate first :=
  chi_left_change_coordinate variance side E V (fq V U E f q) W h b first actual canonical equal_arrow.

Definition chi_left_cone_base_readback_coordinate_type first :=
  chi_left_change_coordinate_type variance side E V (fq V U E f q) W h b first actual canonical equal_arrow.

Theorem chi_left_cone_base_readback_coordinate_typed first Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W V)) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ q (mapT U E)) -> derivable Σ (j_tm Γ z (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqT (arrv variance side W E (right W V U E h f q) b) raw k)) ->
  derivable Σ (j_tm Γ (chi_left_cone_base_readback_coordinate first)
    (chi_left_cone_base_readback_coordinate_type first)).
Proof.
  intros registry Wt Vt Ut Et ht ft qt zt path_t.
  destruct (base_readback_arrows_typed Σ Γ registry Wt Vt Ut Et ht ft qt zt path_t)
    as (fqt & bt & arrow_t & actual_t & canonical_t & compare).
  exact (chi_left_change_coordinate_typed variance side E V (fq V U E f q) W h b first Σ Γ
    actual canonical equal_arrow registry Et Vt fqt Wt ht bt arrow_t actual_t canonical_t compare).
Qed.
End Base.
