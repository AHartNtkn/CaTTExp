(* Compatibility of interval evaluation with postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Local Abbreviation v := var.
Local Definition shape s (W J : tm) := match s with After => [W; J] | Before => [J; W] end.
Local Definition cyl s W J E m := Cel (Hom (Some (shape s W J, E)) (gap_at s) []) m.
Local Definition eval s W J E m i := term (at_end (Slot J i i (var 0) (gap_at s)) false (cyl s W J E m)).
Local Definition post s W J E X m p := term (postc (cyl s W J E m) X p).
Local Definition end_params s :=
  [star; star; star; star; maps (shape s (v 0) (v 1)) (v 2); mapT (v 2) (v 3); maps [] (v 1)].
Definition cylinder_post_endpoint_type s W J E X m p i :=
  eqm W X (eval s W J X (post s W J E X m p) i) (thenm W E X (eval s W J E m i) p).
Definition cylinder_post_endpoint s W J E X m p i :=
  gencoh (end_params s) (cylinder_post_endpoint_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;J;E;X;m;p;i].
Local Definition arr_params s :=
  end_params s ++ [maps [] (v 1); cell To 0 (maps [] (v 1)) (v 6) (v 7)].
Definition cylinder_post_arrow_type s W J E X m p i j r :=
  let slot := Slot J i j r (gap_at s) in
  let a := eval s W J X (post s W J E X m p) i in
  let b := eval s W J X (post s W J E X m p) j in
  let A := thenm W E X (eval s W J E m i) p in
  let B := thenm W E X (eval s W J E m j) p in
  eqT (cellT s W X A B)
    (mv (gap_at s) (hom_of (cyl s W J X (post s W J E X m p))) a b A B
      (term (at_arrow slot (cyl s W J X (post s W J E X m p))))
      (cylinder_post_endpoint s W J E X m p i) (cylinder_post_endpoint s W J E X m p j))
    (term (postc (at_arrow slot (cyl s W J E m)) X p)).
Definition cylinder_post_arrow s W J E X m p i j r :=
  gencoh (arr_params s)
    (cylinder_post_arrow_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; J; E; X; m; p; i; j; r].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem cylinder_post_endpoint_typed Σ Γ s W J E X m p i :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (shape s W J) E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ i (maps [] J)) ->
  derivable Σ (j_tm Γ (cylinder_post_endpoint s W J E X m p i)
    (cylinder_post_endpoint_type s W J E X m p i)).
Proof.
  intros W_type J_type E_type X_type m_type p_type i_type.
  set (D := tel_ctx (end_params s)).
  set (C := lower_ty (length (end_params s))
    (cylinder_post_endpoint_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))).
  set (args := [i; p; m; X; E; J; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  replace (cylinder_post_endpoint_type s W J E X m p i) with (C[^ args]) by (now destruct s).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 20). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem cylinder_post_arrow_typed Σ Γ s W J E X m p i j r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (shape s W J) E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ r (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (cylinder_post_arrow s W J E X m p i j r)
    (cylinder_post_arrow_type s W J E X m p i j r)).
Proof.
  intros W_type J_type E_type X_type m_type p_type i_type j_type r_type.
  set (D := tel_ctx (arr_params s)).
  set (C := lower_ty (length (arr_params s))
    (cylinder_post_arrow_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  set (args := [r; j; i; p; m; X; E; J; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  replace (cylinder_post_arrow_type s W J E X m p i j r) with (C[^ args]) by (destruct s; lazy; reflexivity).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 20). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
