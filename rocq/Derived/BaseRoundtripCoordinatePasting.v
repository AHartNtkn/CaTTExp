(* A coordinate projection of a roundtrip readback from its two map squares. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SelfPullDataSubstitution ConeSubstitution CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms GenericTemplateInstantiation JudgmentPresentations PasteSubstitution Presupposition
  PullbackConeBaseNaturality PullbackEndpointProjectionPasting RoundtripReadback RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection.
Import ListNotations.
Local Abbreviation v := var.

Local Definition readback W J H B inv fwd source middle target first second :=
  let start := thenm W H B (thenm W J H inv fwd) source in
  let nested := thenm W J B inv (thenm J H B fwd source) in
  let step := thenm W J B inv middle in
  cylinder_endpoint_chain W B start step target
    (cylinder_endpoint_chain W B start nested step
      (assoc3 W J H B inv fwd source) (wh W J B inv (thenm J H B fwd source) middle second)) first.

Section Project.
Context (W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr : tm).
Local Definition composite := thenm W J H inv fwd.
Local Definition base_on_W := thenm W H B composite source.
Local Definition base_return := readback W J H B inv fwd source left right ib fb.
Local Definition coord_return := readback W J H C inv fwd x y z ic fc.
Local Definition post f := thenm W B C f proj.
Local Definition start := post base_on_W.
Local Definition declared := thenm H B C source proj.
Local Definition via_base :=
  cylinder_endpoint_chain W C start (post right) z
    (PullbackEndpointProjectionPasting.post_path W B C proj base_on_W right base_return) zr.
Local Definition via_coord :=
  three_endpoint_paths W C z (thenm W H C composite x)
    (thenm W H C composite declared) start coord_return
    (wh W H C composite declared x xs) (assoc3 W H B C composite source proj).
Definition base_roundtrip_coordinate_type := eqq W C start z via_base via_coord.
End Project.

Local Definition parameters :=
  [star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 1) (v 3);mapT (v 0) (v 3);mapT (v 3) (v 4);
   mapT (v 2) (v 4);mapT (v 1) (v 4);mapT (v 0) (v 4);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 5) (v 8)) (v 9);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)) (v 8);
   eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 5) (v 12)) (v 13);
   eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 11)) (v 12);
   eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 7) (v 10)) (v 11);
   eqm (v 0) (v 4) (thenm (v 0) (v 3) (v 4) (v 9) (v 10)) (v 13);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 8) (v 10)) (v 12);
   ChiBaseTriangleProjection.relative_final_path_type (v 0) (v 1) (v 3) (v 4) (v 5) (v 10)
     (v 9) (v 8) (v 13) (v 12) (v 19) (v 20) (v 14) (v 16);
   ChiBaseTriangleProjection.relative_final_path_type (v 1) (v 2) (v 3) (v 4) (v 6) (v 10)
     (v 8) (v 7) (v 12) (v 11) (v 20) (v 18) (v 15) (v 17)].
Local Definition goal :=
  base_roundtrip_coordinate_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
    (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19).

Definition base_roundtrip_coordinate W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr yl i_square f_square :=
  gencoh parameters goal [W;J;H;B;C;inv;fwd;source;left;right;proj;x;y;z;ib;fb;ic;fc;xs;zr;yl;i_square;f_square].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_typed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 55 62 _ _ frame_typed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Local Lemma readback_substitution ρ W J H B inv fwd source middle target first second :
  sub ρ (readback W J H B inv fwd source middle target first second) =
  readback (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ B) (sub ρ inv) (sub ρ fwd)
    (sub ρ source) (sub ρ middle) (sub ρ target) (sub ρ first) (sub ρ second).
Proof.
  unfold readback, cylinder_endpoint_chain.
  rewrite !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite ?subst_glue, ?subst_mH. cbn [sub_args map].
  now rewrite !subst_thenm, !subst_wh, !subst_assoc3.
Qed.

Local Lemma roundtrip_type_substitution ρ W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr :
  sub_ty ρ (base_roundtrip_coordinate_type W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr) =
  base_roundtrip_coordinate_type (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ B) (sub ρ C) (sub ρ inv)
    (sub ρ fwd) (sub ρ source) (sub ρ left) (sub ρ right) (sub ρ proj) (sub ρ x) (sub ρ y) (sub ρ z)
    (sub ρ ib) (sub ρ fb) (sub ρ ic) (sub ρ fc) (sub ρ xs) (sub ρ zr).
Proof.
  unfold base_roundtrip_coordinate_type, via_coord, via_base, start, post, declared, base_on_W,
    base_return, coord_return, composite, cylinder_endpoint_chain, three_endpoint_paths,
    PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq, !subst_glue, !subst_mH. cbn [sub_args map].
  rewrite PullbackConeBaseNaturality.unary_post_path_substitution, !readback_substitution.
  now rewrite !subst_thenm, !subst_wh, !subst_assoc3.
Qed.

Local Opaque thenm.
Theorem base_roundtrip_coordinate_typed Σ Γ W J H B C inv fwd source left right proj x y z
  ib fb ic fc xs zr yl i_square f_square :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ inv (mapT W J)) -> derivable Σ (j_tm Γ fwd (mapT J H)) ->
  derivable Σ (j_tm Γ source (mapT H B)) -> derivable Σ (j_tm Γ left (mapT J B)) ->
  derivable Σ (j_tm Γ right (mapT W B)) -> derivable Σ (j_tm Γ proj (mapT B C)) ->
  derivable Σ (j_tm Γ x (mapT H C)) -> derivable Σ (j_tm Γ y (mapT J C)) -> derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ ib (eqm W B (thenm W J B inv left) right)) ->
  derivable Σ (j_tm Γ fb (eqm J B (thenm J H B fwd source) left)) ->
  derivable Σ (j_tm Γ ic (eqm W C (thenm W J C inv y) z)) ->
  derivable Σ (j_tm Γ fc (eqm J C (thenm J H C fwd x) y)) ->
  derivable Σ (j_tm Γ xs (eqm H C (thenm H B C source proj) x)) ->
  derivable Σ (j_tm Γ zr (eqm W C (thenm W B C right proj) z)) ->
  derivable Σ (j_tm Γ yl (eqm J C (thenm J B C left proj) y)) ->
  derivable Σ (j_tm Γ i_square (ChiBaseTriangleProjection.relative_final_path_type W J B C inv proj right left z y zr yl ib ic)) ->
  derivable Σ (j_tm Γ f_square (ChiBaseTriangleProjection.relative_final_path_type J H B C fwd proj left source y x yl xs fb fc)) ->
  derivable Σ (j_tm Γ (base_roundtrip_coordinate W J H B C inv fwd source left right proj x y z
    ib fb ic fc xs zr yl i_square f_square)
    (base_roundtrip_coordinate_type W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr)).
Proof.
  intros Wt Jt Ht Bt Ct inv_t fwd_t source_t left_t right_t pt xt yt zt ibt fbt ict fct xst zrt ylt it ft.
  pose proof (derivable_registry_extension [] Σ _ goal_typed) as formed.
  set (args := [W;J;H;B;C;inv;fwd;source;left;right;proj;x;y;z;ib;fb;ic;fc;xs;zr;yl;i_square;f_square]).
  assert (instance :
    ((lower_ty (length parameters) goal)[^ rev args]) =
    base_roundtrip_coordinate_type W J H B C inv fwd source left right proj x y z ib fb ic fc xs zr).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal. rewrite roundtrip_type_substitution. reflexivity. }
  rewrite <- instance. unfold base_roundtrip_coordinate, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
