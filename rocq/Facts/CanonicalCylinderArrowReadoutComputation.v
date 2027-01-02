(* The induced binary path evaluates to the chosen directed comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderArrowReadout CanonicalCylinderArrowReadoutPoint
  CanonicalCylinderArrowReadoutSubstitution CompleteSubstitution ContractionReflexivityTyping DirectedArrowEquality
  EqualityPointElimination Presupposition ResultTypeFormation RunSound SourceSubstitution
  SubstitutionJudgment TermFormation UnaryCanonicalCylinder.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma readout_value_type_formed Σ Γ s W X a b z w h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ w (cellT s W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b) z w)) ->
  derivable Σ (j_ty Γ (canonical_cylinder_arrow_readout_value_type s W X a b z w h)).
Proof.
  intros registry Wt Xt atype btype zt wt ht.
  pose proof (canonical_cylinder_arrow_readout_typed s W X a b z w h Σ Γ
    registry Wt Xt atype btype zt wt ht) as observed.
  destruct (unary_canonical_cylinder_typed Σ Γ s W X a b z registry Wt Xt atype btype zt)
    as (mt & lt & rt & beta).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta)) as beta_type.
  assert (arrow_t : derivable Σ (j_tm Γ
    (unary_cylinder_move s W X (unary_cylinder_part s W X a b z 0) a b
      (unary_cylinder_part s W X a b z 1) (unary_cylinder_part s W X a b z 2)) (cellT s W X a b))).
  { destruct s; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ beta_type)). }
  pose proof (directed_arrow_equality_chain_typed Σ Γ Cocart s W X a b _ z w _ h
    registry Wt Xt atype btype arrow_t zt wt beta ht) as expected.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry observed)) as result_type.
  unfold canonical_cylinder_arrow_readout_value_type.
  destruct s.
  all: eapply reflexivity_cell_formation; [exact result_type | exact observed | exact expected |
    split; [discriminate|reflexivity]].
Qed.

Local Definition params s :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);cellT s (v 0) (v 1) (v 2) (v 3);
   cellT s (v 0) (v 1) (v 2) (v 3);eqT (cellT s (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5)].
Local Definition motive s W X a b z :=
  canonical_cylinder_arrow_readout_value_type s (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b) (wk 2 z) (v 1) (v 0).
Local Definition template s W X a b z w h :=
  con (ordinary_motive (ePt true (gap_at s) (cellT s W X a b) z)) (motive s W X a b z)
    (canonical_cylinder_arrow_readout_point s W X a b z) [h;w].
Definition canonical_cylinder_arrow_readout_computation s W X a b z w h :=
  (template s (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[! [h;w;z;b;a;X;W]].

Local Lemma motive_at s W X a b z w h :
  (motive s W X a b z)[^ [h;w]] = canonical_cylinder_arrow_readout_value_type s W X a b z w h.
Proof.
  unfold motive. rewrite canonical_cylinder_arrow_readout_value_substitution.
  rewrite !SourceSubstitution.subst_args_cancel_wk. reflexivity.
Qed.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma template_typed s :
  derivable [] (j_tm (tel_ctx (params s)) (template s (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (canonical_cylinder_arrow_readout_value_type s (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  set (D := tel_ctx (params s)).
  set (A := cellT s (v 6) (v 5) (v 4) (v 3)).
  set (F := eq_point_type true (gap_at s) A (v 2) :: A :: D).
  assert (registry : definitions_ok []) by constructor.
  assert (ctx : derivable [] (j_ctx D)).
  { apply (run_sound [] 35 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  assert (frame : derivable [] (j_ctx F)).
  { apply (run_at_sound [] 35 30 D _ ctx). destruct s; vm_compute; reflexivity. }
  unfold template. rewrite <- motive_at.
  apply equality_point_elimination_typed.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
  - change (derivable [] (j_ty F (motive s (v 6) (v 5) (v 4) (v 3) (v 2)))).
    unfold motive.
    eapply readout_value_type_formed; [exact registry|..].
    all: apply (run_at_sound [] 35 20 F _ frame); destruct s; vm_compute; reflexivity.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
  - unfold eq_point_data. rewrite motive_at.
    apply canonical_cylinder_arrow_readout_point_typed; [exact registry|..].
    all: apply (run_at_sound [] 35 20 D _ ctx); destruct s; vm_compute; reflexivity.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
  - apply (run_at_sound [] 35 20 D _ ctx). destruct s; vm_compute; reflexivity.
Qed.

Theorem canonical_cylinder_arrow_readout_computation_typed Σ Γ s W X a b z w h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ w (cellT s W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b) z w)) ->
  derivable Σ (j_tm Γ (canonical_cylinder_arrow_readout_computation s W X a b z w h)
    (canonical_cylinder_arrow_readout_value_type s W X a b z w h)).
Proof.
  intros registry Wt Xt atype btype zt wt ht.
  pose proof (derivable_registry_extension [] Σ _ (template_typed s)) as typed.
  assert (args : derivable Σ (j_sub Γ [h;w;z;b;a;X;W] (tel_ctx (params s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args typed) as result.
  unfold canonical_cylinder_arrow_readout_computation.
  now rewrite canonical_cylinder_arrow_readout_value_substitution in result.
Qed.
