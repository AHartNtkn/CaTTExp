(* Raw coherence annotations can have distinct values after contraction. *)
From CaTTExp.Checker Require Import Check CoherenceChoices.
From CaTTExp.Facts Require Import CoherenceDecision CoherenceSound.
From CaTTExp.Kernel Require Import Rules Scope.
From Stdlib Require Import Lia.
Import ListNotations.

(* The two equality declarations have lifted endpoints 1, 2 and 3, 4.
   The first equates the second equality declaration with a map declaration. *)
Local Definition raw_context :=
  [cell Eq 0 star (var 0) (var 1);
   cell Eq 0 star (var 1) (var 2);
   maps [var 0] (var 1); star; star].

Local Definition initial := State var (seq 0 (length raw_context)).

Local Definition after_zero :=
  State (fun n => if n =? 1 then var 2 else
    if n =? 0 then refl_at 0 star (var 2) else var n) [2; 3; 4].

Local Definition after_one :=
  State (fun n => if n =? 3 then var 4 else
    if n =? 1 then refl_at 0 star (var 4) else var n) [0; 2; 4].

Local Definition after_one_then_zero :=
  let u := refl_at 0 star (var 4) in
  State (fun x => sub (fun n => if n =? 2 then u else
    if n =? 0 then refl_at 0 star u else var n) (kappa after_one x)) [4].

Local Definition ambient := now raw_context after_zero.
Local Definition names := rest after_zero.
Local Definition map_type := maps [var 3] (var 4).
Local Definition term := coh raw_context map_type (map var [0; 1; 2; 3; 4]).
Local Definition equality := cell Eq 0 star term (var 4).

Example raw_ct_lists_both : ct_all raw_context = [after_zero; after_one_then_zero].
Proof. reflexivity. Qed.

Local Lemma alternative_contraction : ct raw_context after_one_then_zero.
Proof.
  split.
  - split.
    + eapply steps_one with (st' := after_one).
      * eapply step_at with (c := 1) (y := 3) (u := var 4) (g := 0) (B := star)
          (l := var 3) (r := var 4).
        -- now right; left.
        -- now right; right; right; left.
        -- reflexivity.
        -- now right.
        -- exists (var 3). reflexivity.
        -- intros [|[|[|[|[|n]]]]] occurs equal; cbn in *; intuition lia.
        -- intros z same. injection same as <-. lia.
      * eapply steps_one with (st' := after_one_then_zero); [|constructor].
        eapply step_at with (c := 0) (y := 2) (u := refl_at 0 star (var 4)) (g := 0) (B := star)
          (l := refl_at 0 star (var 4)) (r := var 2).
        -- now left.
        -- now right; left.
        -- reflexivity.
        -- now left.
        -- exists (refl_at 0 star (var 3)). reflexivity.
        -- intros [|[|[|[|[|n]]]]] occurs equal; cbn in *; intuition lia.
        -- discriminate.
    + intros x inside. destruct inside as [<-|[]]. cbn. tauto.
  - exists (Edge 4). split; [constructor; reflexivity|reflexivity].
Qed.

Local Lemma ambient_pasting : NoDup names /\ pasting ambient names.
Proof.
  split.
  - repeat constructor; simpl; intuition congruence.
  - now apply pasting_b_sound.
Qed.

Local Lemma alternative_value : value_of ambient names term [GE 4].
Proof.
  set (v := fun x => [GE x]).
  change (value_of ambient names term (flat_map (image v) [GE 4])).
  eapply Coherence.value_coh with (st := after_one_then_zero); [exact alternative_contraction| |].
  - apply (one_sound 1).
    + repeat constructor; simpl; intuition congruence.
    + exact (Logic.proj2 alternative_contraction).
    + reflexivity.
  - intros x [<-|[]]. apply value_ob; [now right; right; left|reflexivity].
Qed.

Local Lemma checker_selects_map fuel :
  eval (S (S fuel)) ambient names term = Some [GN 2 [GE 3]].
Proof. reflexivity. Qed.

Example raw_values_need_not_agree :
  value_of ambient names term [GN 2 [GE 3]] /\
  value_of ambient names term [GE 4] /\
  ~ Permutation [GN 2 [GE 3]] [GE 4].
Proof.
  destruct ambient_pasting as [distinct pasted]. split.
  - eapply eval_sound; [exact distinct|exact pasted|apply (checker_selects_map 0)].
  - split; [exact alternative_value|].
    intro same. apply Permutation_length_1_inv in same. discriminate.
Qed.

Example raw_sc_holds_but_deterministic_search_refuses :
  NoDup names /\ pasting ambient names /\ scoped_ctx 0 raw_context /\
  operation_free_ty equality /\ SC ambient names equality /\
  forall fuel, one fuel ambient names equality = None.
Proof.
  destruct ambient_pasting as [distinct pasted].
  split; [exact distinct|]. split; [exact pasted|].
  split.
  { cbn [scoped_ctx raw_context scoped_bindings scoped_ty scoped_tm scoped_all length].
    intuition lia. }
  split; [repeat constructor|].
  split.
  - exists []. eapply one_eq with (a := [GE 4]) (b := [GE 4]).
    + exact alternative_value.
    + apply value_ob; [now right; right; left|reflexivity].
    + reflexivity.
  - intros [|[|[|fuel]]]; reflexivity.
Qed.

Example raw_sc_all_choices_accepts : raw_sc_b ambient names equality = true.
Proof. reflexivity. Qed.

Example raw_sc_all_choices_certifies : SC ambient names equality.
Proof.
  destruct ambient_pasting as [distinct pasted].
  now apply (raw_sc_b_spec ambient names equality distinct pasted).
Qed.

Example raw_sc_all_choices_refuses :
  raw_sc_b ambient names (cell Eq 0 star term (var 3)) = false.
Proof. reflexivity. Qed.

Definition live_raw_coherence_judgment := j_side (s_coherent raw_context equality).

Example live_coherence_uses_the_alternative :
  coherent_b 60 raw_context equality = false /\
  side_b_at 60 (s_coherent raw_context equality) = true.
Proof. split; reflexivity. Qed.

Example raw_annotation_is_unformed Σ : ~ derivable Σ (j_ctx raw_context).
Proof.
  unfold raw_context. intros formed.
  inversion formed as [? ? context_rule context_premises]; subst.
  inversion context_rule; subst. apply Forall_cons_iff in context_premises as [head _].
  inversion head as [? ? head_rule head_premises]; subst.
  inversion head_rule; subst.
  apply Forall_cons_iff in head_premises as [_ head_premises].
  apply Forall_cons_iff in head_premises as [_ head_premises].
  apply Forall_cons_iff in head_premises as [right _].
  apply term_derivation_iff in right as (ps & row & _). discriminate row.
Qed.

Print Assumptions raw_values_need_not_agree.
Print Assumptions raw_sc_holds_but_deterministic_search_refuses.
Print Assumptions raw_annotation_is_unformed.
