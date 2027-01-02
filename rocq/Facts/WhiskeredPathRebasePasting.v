(* Rebase the two parts of a whiskered path at compatible comparison paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition rev := reverse_map_equality.

Section Pasting.
Context (A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh : tm).
Local Definition pre_map h := thenm A B D f h.
Local Definition pre_path a0 b0 h := wh A B D f a0 b0 h.
Local Definition left_head :=
  chain A D a (pre_map b) (pre_map e) head (pre_path b e (rev B D e b il)).
(* The final comparison is expressed over a point shared with the forward readout. *)
Definition whiskered_path_rebase_source :=
  chain A D a (pre_map b) x head (chain A D (pre_map b) (pre_map c) x (pre_path b c middle) last).
Definition whiskered_path_rebase_target :=
  chain A D a (pre_map e) x left_head
    (chain A D (pre_map e) (pre_map y) x (pre_path e y invp)
      (chain A D (pre_map y) (pre_map c) x (pre_path y c (rev B D c y ir))
        (chain A D (pre_map c) d x forward tailh))).
Definition whiskered_path_rebase_type :=
  eqq A D a x whiskered_path_rebase_source whiskered_path_rebase_target.
End Pasting.

Local Definition parameters :=
  [star;star;star; mapT (v 0) (v 1);
    mapT (v 0) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 0) (v 2);
    mapT (v 1) (v 2); mapT (v 0) (v 2); mapT (v 1) (v 2);
    eqm (v 0) (v 2) (v 4) (thenm (v 0) (v 1) (v 2) (v 3) (v 5));
    eqm (v 1) (v 2) (v 5) (v 6);
    eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (v 9);
    eqm (v 1) (v 2) (v 8) (v 5);
    eqm (v 1) (v 2) (v 6) (v 10);
    eqm (v 1) (v 2) (v 8) (v 10);
    eqq (v 1) (v 2) (v 8) (v 10)
      (chain (v 1) (v 2) (v 8) (v 5) (v 10) (v 14)
        (chain (v 1) (v 2) (v 5) (v 6) (v 10) (v 12) (v 15))) (v 16);
    eqm (v 0) (v 2) (v 7) (v 9);
    eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (v 7);
    eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (v 9) (v 13)
      (chain (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 6)) (v 7) (v 9) (v 19) (v 18))].

Definition whiskered_path_rebase_pasting A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh :=
  gencoh parameters (whiskered_path_rebase_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 18) (v 19))
    [A;B;D;f;a;b;c;d;e;x;y;head;middle;last;il;ir;invp;invh;tailh;forward;forwardh].

Theorem whiskered_path_rebase_pasting_typed Σ Γ A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ a (mapT A D)) ->
  derivable Σ (j_tm Γ b (mapT B D)) -> derivable Σ (j_tm Γ c (mapT B D)) ->
  derivable Σ (j_tm Γ d (mapT A D)) -> derivable Σ (j_tm Γ e (mapT B D)) ->
  derivable Σ (j_tm Γ x (mapT A D)) -> derivable Σ (j_tm Γ y (mapT B D)) ->
  derivable Σ (j_tm Γ head (eqm A D a (thenm A B D f b))) ->
  derivable Σ (j_tm Γ middle (eqm B D b c)) ->
  derivable Σ (j_tm Γ last (eqm A D (thenm A B D f c) x)) ->
  derivable Σ (j_tm Γ il (eqm B D e b)) -> derivable Σ (j_tm Γ ir (eqm B D c y)) ->
  derivable Σ (j_tm Γ invp (eqm B D e y)) ->
  derivable Σ (j_tm Γ invh (eqq B D e y (chain B D e b y il (chain B D b c y middle ir)) invp)) ->
  derivable Σ (j_tm Γ tailh (eqm A D d x)) ->
  derivable Σ (j_tm Γ forward (eqm A D (thenm A B D f c) d)) ->
  derivable Σ (j_tm Γ forwardh (eqq A D (thenm A B D f c) x last
    (chain A D (thenm A B D f c) d x forward tailh))) ->
  derivable Σ (j_tm Γ (whiskered_path_rebase_pasting A B D f a b c d e x y head middle last il ir invp invh tailh forward forwardh)
    (whiskered_path_rebase_type A B D f a b c d e x y head middle last il ir invp tailh forward)).
Proof.
  intros At Bt Dt ft atype bt ct dt et xt yt ht mt lt ilt irt it iht tht fwt fwht.
  set (D0 := tel_ctx parameters).
  set (C0 := whiskered_path_rebase_type (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13)
    (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 2) (v 1)).
  set (args := [forwardh;forward;tailh;invh;invp;ir;il;last;middle;head;y;x;e;d;c;b;a;f;D;B;A]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 48 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 45); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ At).
Qed.
