(* Typing the canonical map to the pullback along the identity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  ProductProjectionTyping PullbackFormation ResidualFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition swap_context := [maps [var 1] (var 0); star; star].
Local Definition swap_type E X p :=
  eqm E X (thenm E E X (id_ob E) p) (thenm E X X p (id_ob X)).

Local Lemma swap_template_formed Σ :
  derivable Σ (j_ty swap_context (swap_type (var 2) (var 1) (var 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 18 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Lemma swap_one_typed Σ Γ E X p :
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ (swap_one E X p)
    (eqm E X (thenm E E X (id_ob E) p) (thenm E X X p (id_ob X)))).
Proof.
  intros total base projection.
  change (derivable Σ (j_tm Γ
    (coh swap_context (swap_type (var 2) (var 1) (var 0)) [p; X; E])
    ((swap_type (var 2) (var 1) (var 0))[^ [p; X; E]]))).
  apply reflexivity_apply_coherence.
  - apply swap_template_formed.
  - apply (coherent_b_sound 8). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + eapply type_context. exact (swap_template_formed Σ).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ E star total).
Qed.

Theorem self_m_typed Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ (self_m E X p) (maps [E] (pull E X X p (id_ob X)))).
Proof.
  intros registry total base projection.
  change (derivable Σ (j_tm Γ
    (into_pull E X X p (id_ob X) E (id_ob E) p (swap_one E X p))
    (maps [E] (pull E X X p (id_ob X))))).
  apply into_pull_typed; try assumption;
    auto using object_identity_typed, swap_one_typed.
Qed.

Theorem self_m_left_inverse_typed Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in
  let σ := [swap_one E X p; p; id_ob E; E] in
  derivable Σ (j_tm Γ (cone_beta P σ 1)
    (eqm E E (thenm E (gen P 0) E (self_m E X p) (gen P 1)) (id_ob E))).
Proof.
  intros registry total base projection P σ.
  change (self_m E X p) with (into_pull E X X p (id_ob X) E (id_ob E) p (swap_one E X p)).
  apply pull_first_beta_typed; try assumption;
    auto using object_identity_typed, swap_one_typed.
Qed.

(* The second triangle is the witness stored in the (eqv) term. *)
Definition self_pull_right_unit E X p : tm :=
  match fst (self_pull E X p) with inv _ _ _ _ _ _ _ _ l _ => l | _ => var 0 end.

Theorem self_pull_typed_from_right_unit Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in
  let B := gen P 0 in let u := gen P 1 in let m := self_m E X p in
  derivable Σ (j_tm Γ (self_pull_right_unit E X p)
    (eqm B B (thenm B E B u m) (id_ob B))) ->
  derivable Σ (j_tm Γ (fst (self_pull E X p)) (Inv1 E B)) /\
  derivable Σ (j_tm Γ (snd (self_pull E X p)) (Inv2 E B m (fst (self_pull E X p)))).
Proof.
  intros registry total base projection P B u m right.
  pose proof (object_identity_typed _ _ _ base) as one.
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (u_typed : derivable Σ (j_tm Γ u (maps [B] E))).
  { unfold u, B, P. now apply pull_first_projection_typed. }
  pose proof (self_m_typed _ _ _ _ _ registry total base projection) as m_typed.
  pose proof (self_m_left_inverse_typed _ _ _ _ _ registry total base projection) as left.
  assert (map_type : derivable Σ (j_ty Γ (maps [E] B))).
  { apply maps_formation_iff. split; [exact (term_context Σ Γ E star total)|].
    split; [exact B_typed|now constructor]. }
  assert (gap : derivable Σ (j_side (s_gap Eq 0 star))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|now split]. }
  assert (premises : Forall (derivable Σ)
    [j_ty Γ (maps [E] B); j_side (s_gap Eq 0 star); j_tm Γ m (maps [E] B);
     j_tm Γ u (maps [B] E); j_tm Γ u (maps [B] E);
     j_tm Γ (self_pull_right_unit E X p) (eqm B B (thenm B E B u m) (id_ob B));
     j_tm Γ (cone_beta P [swap_one E X p; p; id_ob E; E] 1)
       (eqm E E (thenm E B E m u) (id_ob E))]) by now repeat constructor.
  split; eapply derive; [apply r_tm; reflexivity|exact premises|apply r_tm; reflexivity|exact premises].
Qed.
