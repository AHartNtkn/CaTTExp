(* Normalization of a lift's base arrow along its target comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition base_arrow_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 4); arrv variance side (v 0) (v 1) (v 2) (v 4)].

Definition lift_base_arrow variance side W S before after target k phi :=
  gencoh (base_arrow_parameters variance side)
    (arrv variance side (v 0) (v 1) (v 2) (v 3)) [W; S; before; after; target; k; phi].

(* [projected] is the postcomposition of the lift by the fibration projection. *)
Definition lift_base_equation_type variance side W S before after target k phi projected :=
  let projection := Cel (view (cellT side W S after target))
    (arrow_in (gap_at side) (mH W S) after target k) in
  let base := celv variance side W S before target phi in
  let lift := celv variance side W S before after projected in
  match variance with
  | Cocart => eqc (seqc lift projection) base
  | Cart => eqc (seqc projection base) lift
  end.

Local Definition base_arrow_agreement variance side W S before after target k phi projected :=
  eqT (arrv variance side W S before after) projected
    (lift_base_arrow variance side W S before after target k phi).

Local Definition equation_parameters variance side :=
  base_arrow_parameters variance side ++
    [arrv variance side (v 0) (v 1) (v 2) (v 3);
     base_arrow_agreement variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)].

Definition lift_base_equation variance side W S before after target k phi projected agreement :=
  gencoh (equation_parameters variance side)
    (lift_base_equation_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; S; before; after; target; k; phi; projected; agreement].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_base_arrow_typed Σ Γ variance side W S before after target k phi :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ before (mapT W S)) ->
  derivable Σ (j_tm Γ after (mapT W S)) ->
  derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ k (eqm W S after target)) ->
  derivable Σ (j_tm Γ phi (arrv variance side W S before target)) ->
  derivable Σ (j_tm Γ (lift_base_arrow variance side W S before after target k phi)
    (arrv variance side W S before after)).
Proof.
  intros W_type S_type before_type after_type target_type k_type phi_type.
  set (D := tel_ctx (base_arrow_parameters variance side)).
  set (C := arrv variance side (v 6) (v 5) (v 4) (v 3)).
  set (args := [phi; k; target; after; before; S; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 25 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (arrv variance side W S before after) with (C[^ args]) by (now destruct variance).
  replace (lift_base_arrow variance side W S before after target k phi) with (coh D C args)
    by (now destruct variance).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 14). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem lift_base_equation_typed Σ Γ variance side W S before after target k phi projected agreement :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ before (mapT W S)) ->
  derivable Σ (j_tm Γ after (mapT W S)) ->
  derivable Σ (j_tm Γ target (mapT W S)) ->
  derivable Σ (j_tm Γ k (eqm W S after target)) ->
  derivable Σ (j_tm Γ phi (arrv variance side W S before target)) ->
  derivable Σ (j_tm Γ projected (arrv variance side W S before after)) ->
  derivable Σ (j_tm Γ agreement (base_arrow_agreement variance side W S before after target k phi projected)) ->
  derivable Σ (j_tm Γ (lift_base_equation variance side W S before after target k phi projected agreement)
    (lift_base_equation_type variance side W S before after target k phi projected)).
Proof.
  intros W_type S_type before_type after_type target_type k_type phi_type projected_type agreement_type.
  set (D := tel_ctx (equation_parameters variance side)).
  set (C := lift_base_equation_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [agreement; projected; phi; k; target; after; before; S; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (lift_base_equation_type variance side W S before after target k phi projected)
    with (C[^ args]) by (now destruct variance, side).
  replace (lift_base_equation variance side W S before after target k phi projected agreement)
    with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 18). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
