(* The raw contraction relation accepts both choices in this scoped list.
   The list has no context derivation. *)
From CaTTExp.Kernel Require Import Rules Scope.
From Stdlib Require Import Lia.
Import ListNotations.

Local Definition closed_raw_term := coh [] star [].

Local Definition raw_context :=
  [cell Eq 0 star (var 0) (var 2);
   cell Eq 0 star (var 0) closed_raw_term;
   maps [var 0] (var 1); star; star].

Local Definition initial := State var (seq 0 (length raw_context)).

Local Definition after_zero :=
  State (fun n => if n =? 1 then var 3 else if n =? 0 then refl_at 0 star (var 3) else var n) [2; 3; 4].

Local Definition after_one :=
  State (fun n => if n =? 2 then closed_raw_term else
    if n =? 1 then refl_at 0 star closed_raw_term else var n) [0; 3; 4].

Local Definition after_one_then_zero :=
  let u := refl_at 0 star closed_raw_term in
  State (fun x => sub (fun n => if n =? 3 then u else
    if n =? 0 then refl_at 0 star u else var n) (kappa after_one x)) [4].

Example raw_contraction_context_scoped : scoped_ctx 0 raw_context.
Proof. cbn [scoped_ctx raw_context closed_raw_term scoped_bindings scoped_ty scoped_tm scoped_all length]; intuition lia. Qed.

Local Lemma choose_zero : step raw_context initial after_zero.
Proof.
  eapply step_at with (c := 0) (y := 1) (u := var 3) (g := 0) (B := star)
    (l := var 1) (r := var 3).
  - now left.
  - now right; left.
  - reflexivity.
  - now right.
  - exists (var 2). reflexivity.
  - intros [|[|[|[|[|n]]]]] occurs equality; cbn in *; intuition lia.
  - intros z same. injection same as <-. lia.
Qed.

Local Lemma choose_one : step raw_context initial after_one.
Proof.
  eapply step_at with (c := 1) (y := 2) (u := closed_raw_term) (g := 0) (B := star)
    (l := var 2) (r := closed_raw_term).
  - now right; left.
  - now right; right; left.
  - reflexivity.
  - now right.
  - exists closed_raw_term. reflexivity.
  - intros [|[|[|[|[|n]]]]] occurs equality; cbn in *; intuition lia.
  - discriminate.
Qed.

Local Lemma choose_zero_after_one : step raw_context after_one after_one_then_zero.
Proof.
  eapply step_at with (c := 0) (y := 3) (u := refl_at 0 star closed_raw_term)
    (g := 0) (B := star) (l := refl_at 0 star closed_raw_term) (r := var 3).
  - now left.
  - now right; left.
  - reflexivity.
  - now left.
  - exists (refl_at 0 star closed_raw_term). reflexivity.
  - intros [|[|[|[|[|n]]]]] occurs equality; cbn in *; intuition lia.
  - discriminate.
Qed.

Example raw_contraction_zero_first : ct raw_context after_zero.
Proof.
  split.
  - split.
    + eapply steps_one; [exact choose_zero|constructor].
    + intros [|[|[|[|[|n]]]]] inside; cbn in *; intuition lia.
  - exists (Vertex (Glob 2 []) 0 4 [Edge 3]). split.
    + constructor.
      * reflexivity.
      * cbn [length]. lia.
      * constructor; [reflexivity|constructor].
      * constructor; [constructor; reflexivity|constructor].
    + change (Permutation [4; 2; 3] ([2; 3] ++ [4])).
      apply Permutation_cons_append.
Qed.

Example raw_contraction_one_first : ct raw_context after_one_then_zero.
Proof.
  split.
  - split.
    + eapply steps_one; [exact choose_one|].
      eapply steps_one; [exact choose_zero_after_one|constructor].
    + intros x inside. destruct inside as [<-|[]]. cbn. tauto.
  - exists (Edge 4). split; [constructor; reflexivity|reflexivity].
Qed.

Example scoped_raw_contraction_choices :
  scoped_ctx 0 raw_context /\
  exists first second, ct raw_context first /\ ct raw_context second /\
    rest first = [2; 3; 4] /\ rest second = [4].
Proof.
  split; [exact raw_contraction_context_scoped|].
  exists after_zero, after_one_then_zero.
  exact (conj raw_contraction_zero_first (conj raw_contraction_one_first (conj eq_refl eq_refl))).
Qed.

Example raw_contraction_survivors_differ : rest after_zero <> rest after_one_then_zero.
Proof. discriminate. Qed.

Example raw_contraction_context_ill_typed Σ : ~ derivable Σ (j_ctx raw_context).
Proof.
  unfold raw_context. intros formed.
  inversion formed as [? ? ctx_rule ctx_premises]; subst.
  inversion ctx_rule; subst. apply Forall_cons_iff in ctx_premises as [head _].
  inversion head as [? ? head_rule head_premises]; subst.
  inversion head_rule; subst.
  apply Forall_cons_iff in head_premises as [_ head_premises].
  apply Forall_cons_iff in head_premises as [term _].
  inversion term as [? ? term_rule ?]; subst. inversion term_rule; subst.
  match goal with typed : rule_tm _ _ (var 0) = Some (_, star) |- _ => discriminate typed end.
Qed.
