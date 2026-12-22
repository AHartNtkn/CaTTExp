From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* A typed term has a well-formed type, if every former has: this is the only
   typing obligation of a former. *)
Section Presupposition.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (rule_of : K -> Data K -> option (rule K)).
Local Notation head := (head rule_of).
Local Notation satisfies := (satisfies_marks sig rule_of).
Local Notation argument_marks := (argument_marks sig rule_of).

(* The result is checked under the marks of the arguments, as the premises are. *)
Definition result_typed (r : rule K) ix : Type := forall env,
  (forall i tag, i < parameters r -> In (i, tag) (arity_marks r) -> granted env i tag = true) ->
  ok_premises sig rule_of env (parameters r) ix (premises r) ->
  ok_ty sig rule_of (premise_marks (parameters r) env (arity_marks r)) (arity r) (result r).

Hypothesis results_typed : forall k ix r, head k ix = Some r -> result_typed r ix.

Lemma add_marks ms G s D ns ks : ok_sub sig rule_of ms G s D ns ->
  satisfies ms G s ks = true -> ok_sub sig rule_of ms G s D ks.
Proof. intros d marked. inversion d; subst; now constructor. Qed.

Lemma arguments_have_marks ms G s r : parameters r <= sub_len K s ->
  satisfies ms G s (arity_marks r) = true ->
  satisfies ms G s (premise_marks (parameters r) (argument_marks ms G s r) (arity_marks r)) = true.
Proof.
  intros bound marked. unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  assert (required : In (i, tag) (arity_marks r) ->
    Nat.ltb i (sub_len K s) && satisfies_mark sig rule_of ms G (sub_lookup K s i) tag = true).
  { intros here. destruct (satisfied_at _ _ _ _ _ _ i tag marked here).
    apply andb_true_iff. split; [now apply Nat.ltb_lt|assumption]. }
  unfold premise_marks, Typing.argument_marks, parameter_marks in present.
  rewrite !in_app_iff, !filter_In in present.
  destruct present as [[[here _]|here]|[here _]]; [now apply required| |now apply required].
  apply in_flat_map in here as (j & range & here). apply in_seq in range.
  apply in_map_iff in here as (m & [= -> ->] & here).
  apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
  unfold marks_at in here. rewrite judges_nth in here by lia. rewrite !in_app_iff in here.
  destruct here as [here|[here|here]].
  - destruct (jinv _) eqn:yes; [|contradiction]. destruct here as [<-|[]]. exact yes.
  - destruct (jps _) eqn:yes; [|contradiction]. destruct here as [<-|[]]. exact yes.
  - apply grade_in in here as (x & h & at_x & -> & here). cbn [satisfies_mark].
    rewrite at_x. exact (granted_in ms x (grpd h) here).
Qed.

Fixpoint ok_ctx_entry ms G (d : ok_ctx sig rule_of ms G) i A (found : lookup G i = Some A) {struct d} :
  ok_ty sig rule_of ms G A.
Proof.
  destruct d as [|G B w b]; [discriminate|]. cbn [lookup] in found.
  assert (extended : ok_ctx sig rule_of ms (extend G B)) by now apply ok_extend.
  apply ok_ty_weaken; [|exact extended].
  destruct (Nat.eqb i (len G)); [now injection found as <-|exact (ok_ctx_entry ms G w i A found)].
Qed.

Theorem ok_type ms G t A : ok_tm sig rule_of ms G t A -> ok_ty sig rule_of ms G A.
Proof.
  intros d. destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs].
  - exact (ok_ctx_entry ms G w i A found).
  - exact (ok_ty_subst sig rule_of [] D _ a ms G s ds).
  - pose proof (parameters_bound sig rule_of ms G s k ix r found ds) as bound.
    refine (ok_ty_subst sig rule_of _ _ _ (results_typed k ix r found _ _ hs) ms G s
      (add_marks ms G s _ _ _ ds (arguments_have_marks ms G s r bound (ok_sub_marks _ _ _ _ _ _ _ ds)))).
    intros i tag below required. unfold Typing.argument_marks, parameter_marks, granted, has_mark.
    rewrite existsb_app. apply orb_true_iff. left. apply has_mark_at. exists tag.
    split; [|apply mark_test_refl]. apply filter_In. split; [exact required|now apply Nat.ltb_lt].
Qed.
End Presupposition.
