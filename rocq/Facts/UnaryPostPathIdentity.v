(* Posting the identity comparison of two map paths gives an identity comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition RunSound
  SubstitutionJudgment TermFormation UnaryWhiskPathCongruence.
Import ListNotations.
Local Abbreviation v := var.
Local Definition parameters :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 1) (v 2);eqm (v 0) (v 1) (v 3) (v 4)].

Definition unary_post_path_identity_type W U X a b f p :=
  let old := eqm W U a b in
  let new := eqm W X (thenm W U X a f) (thenm W U X b f) in
  let posted := term (postc (Cel (Hm W U a b) p) X f) in
  eqT (eqT new posted posted) (unary_post_path_congruence W U X a b f p p (reflT old p)) (reflT new posted).

Definition unary_post_path_identity W U X a b f p :=
  gencoh parameters (unary_post_path_identity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;U;X;a;b;f;p].

Theorem unary_post_path_identity_typed Σ Γ W U X a b f p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ f (mapT U X)) -> derivable Σ (j_tm Γ p (eqm W U a b)) ->
  derivable Σ (j_tm Γ (unary_post_path_identity W U X a b f p) (unary_post_path_identity_type W U X a b f p)).
Proof.
  intros Wt Ut Xt atype bt ft pt.
  set (D := tel_ctx parameters).
  set (C := unary_post_path_identity_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p;f;b;a;X;U;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 26); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
