(* The universal lax-comma arrow restricted to a typed cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationCommaFormation
  LaxCommaCellComponent LaxCommaTransport Presupposition ProductProjectionTyping ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 6)].

Local Definition chain variance side W X a b center left right l r :=
  gencoh (parameters variance side)
    (eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 5) (v 6))
    [W; X; a; b; center; left; right; l; r].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma chain_typed Σ Γ variance side W X a b center left right l r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ center (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ left (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ right (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ l (eqT (arrv variance side W X a b) center left)) ->
  derivable Σ (j_tm Γ r (eqT (arrv variance side W X a b) center right)) ->
  derivable Σ (j_tm Γ (chain variance side W X a b center left right l r) (eqT (arrv variance side W X a b) left right)).
Proof.
  intros W_type X_type a_type b_type center_type left_type right_type l_type r_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := eqT (arrv variance side (v 8) (v 7) (v 6) (v 5)) (v 3) (v 2)).
  set (args := [r; l; right; left; center; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (eqT (arrv variance side W X a b) left right) with (C[^ args])
    by (now destruct variance, side).
  replace (chain variance side W X a b center left right l r) with (coh D C args)
    by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 22). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma directed_equality_endpoints Σ Γ variance side W X a b u v z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ z (eqT (arrv variance side W X a b) u v)) ->
  derivable Σ (j_tm Γ u (arrv variance side W X a b)) /\
  derivable Σ (j_tm Γ v (arrv variance side W X a b)).
Proof.
  intros checked typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  destruct variance, side; now apply typed_cell_endpoints in formed.
Qed.

Local Lemma restricted_cell_type variance side W T X h a b z :
  ty_of (hom_of (pre W h (celv variance side T X a b z))) =
  arrv variance side W X (thenm W T X h a) (thenm W T X h b).
Proof. destruct variance, side; reflexivity. Qed.

Section ProjectionTransport.
Context (variance : sign) (side : side) (E X p W e x arrow : tm).
Local Definition Q := comma_sg variance side E X p.
Local Definition args := [arrow; x; e; W].
Local Definition T := gen Q 0.
Local Definition a := gen Q 1.
Local Definition b := gen Q 2.
Local Definition k := lft Q args 0.
Local Definition i := lft Q args 1.
Local Definition j := lft Q args 2.
Local Definition A := thenm W T X k (thenm T E X a p).
Local Definition B := thenm W T X k b.
Local Definition restricted := term (lax_comma_restricted_arrow variance side E X p W e x arrow).
Local Definition moved := lax_comma_moved_arrow variance side E X p W e x arrow T a b k i j.
Local Definition carried := lax_comma_carried_arrow variance side E X p W e x arrow.

Definition lax_comma_projection_transport_type :=
  eqT (arrv variance side W X A B) restricted moved.

Definition lax_comma_projection_transport :=
  chain variance side W X A B carried restricted moved (lft Q args 3)
    (lax_comma_natural_arrow variance side E X p W e x arrow T a b k i j).

Theorem lax_comma_projection_transport_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W X)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W X (thenm W E X e p) x)) ->
  derivable Σ (j_tm Γ lax_comma_projection_transport lax_comma_projection_transport_type).
Proof.
  intros registry E_type X_type p_type W_type e_type x_type arrow_type.
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & a_type & b_type & _).
  destruct (fibration_comma_lift_typed Σ Γ variance side E X p W e x arrow
    registry E_type X_type p_type W_type e_type x_type arrow_type) as (k_type & _).
  destruct (lax_comma_map_components_typed variance side E X p W e x arrow Σ Γ k_type) as [i_type j_type].
  pose proof (lax_comma_cell_component_typed variance side E X p W e x arrow Σ Γ k_type) as row.
  pose proof (lax_comma_natural_arrow_typed Σ Γ variance side E X p W e x arrow T a b k i j
    registry E_type X_type p_type W_type e_type x_type arrow_type T_type a_type b_type k_type i_type j_type)
    as natural.
  assert (component : derivable Σ (j_tm Γ (lft Q args 3) (eqT (arrv variance side W X A B) carried restricted))).
  { unfold lax_comma_cell_component_type, lax_comma_restricted_arrow in row.
    rewrite restricted_cell_type in row. exact row. }
  change (derivable Σ (j_tm Γ (lax_comma_natural_arrow variance side E X p W e x arrow T a b k i j)
    (eqT (arrv variance side W X A B) carried moved))) in natural.
  pose proof (thenm_typed Σ Γ T E X a p T_type E_type X_type a_type p_type) as ap_type.
  pose proof (thenm_typed Σ Γ W T X k (thenm T E X a p) W_type T_type X_type k_type ap_type) as A_type.
  pose proof (thenm_typed Σ Γ W T X k b W_type T_type X_type k_type b_type) as B_type.
  destruct (directed_equality_endpoints Σ Γ variance side W X A B _ _ _ registry component)
    as [carried_type restricted_type].
  destruct (directed_equality_endpoints Σ Γ variance side W X A B _ _ _ registry natural) as [_ moved_type].
  unfold lax_comma_projection_transport, lax_comma_projection_transport_type.
  exact (chain_typed Σ Γ variance side W X A B carried restricted moved _ _
    W_type X_type A_type B_type carried_type restricted_type moved_type component natural).
Qed.
End ProjectionTransport.
