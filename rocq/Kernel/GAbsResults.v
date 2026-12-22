From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition Kernel.Brep Kernel.BrepResults
  Kernel.GAbs.
Import ListNotations.

(* Obligation 2 of Kernel/Names.v for (G-abs): each rule's result is well
   formed in the world of its premises, through the last premise of
   plain_rule. *)
Section Results.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (gabs : gabs_kind -> K) (top : Tm K) (fibre leg : Tm K -> Tm K -> Tm K -> Tm K -> Tm K).

Lemma gabs_plain k ix r : gabs_rule gabs top fibre leg k ix = Some r ->
  { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }.
Proof.
  unfold gabs_rule.
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; eexists; reflexivity.
Qed.

Theorem gabs_results_typed k ix r : gabs_rule gabs top fibre leg k ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found. destruct (gabs_plain k ix r found) as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last sig kit _ _ _ _ _ _ _ premises).
Qed.
End Results.
