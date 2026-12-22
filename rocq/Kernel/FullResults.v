From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition Kernel.Brep Kernel.BrepResults
  Kernel.Full.
Import ListNotations.

(* Obligation 2 of Kernel/Names.v for FULL: each rule's result is well formed
   in the world of its premises. As in Brep.v, every rule is a plain_rule,
   whose last premise is that judgment. *)
Section Results.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (full : full_name -> K) (is_top : Tm K -> bool).

Lemma full_plain n ix r : full_rule full is_top n ix = Some r ->
  { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }.
Proof.
  destruct n as [kind ms]. unfold full_rule. cbn [f_kind f_marks].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; eexists; reflexivity.
Qed.

Theorem full_results_typed n ix r : full_rule full is_top n ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found. destruct (full_plain n ix r found) as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last sig kit _ _ _ _ _ _ _ premises).
Qed.
End Results.
