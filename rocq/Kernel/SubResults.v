From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition Kernel.Brep Kernel.BrepResults
  Kernel.Full Kernel.Sub.
Import ListNotations.

(* Obligation 2 of Kernel/Names.v for SUB: each rule's result is well formed
   in the world of its premises. As in Full.v, every rule is a plain_rule,
   whose last premise is that judgment. *)
Section Results.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (sub : sub_name -> K) (is_top : Tm K -> bool).

Lemma sub_plain n ix r : sub_rule sub is_top n ix = Some r ->
  { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }.
Proof.
  destruct n as [kind ls tl]. unfold sub_rule. cbn [s_kind s_levels s_tail].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; eexists; reflexivity.
Qed.

Theorem sub_results_typed n ix r : sub_rule sub is_top n ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found. destruct (sub_plain n ix r found) as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last sig kit _ _ _ _ _ _ _ premises).
Qed.
End Results.
