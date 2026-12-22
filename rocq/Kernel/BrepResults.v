From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition Kernel.Brep.
Import ListNotations.

(* Obligation 2 of Kernel/Names.v for BREP: each rule's result is well formed
   in the world of its premises. Every rule carries that judgment as its last
   premise (Brep.plain_rule), so it is read off the premises. *)
Section Results.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (brep : brep_name -> K) (eqk : K -> K -> bool).

Lemma premise_last env p ix hs D ns A : ok_premises sig kit env p ix (hs ++ [has_ty D ns A]) ->
  ok_ty sig kit (premise_world sig p env ns D) D A.
Proof.
  revert p ix. induction hs as [|h hs IH]; intros p ix d; cbn [app] in d; inversion d; subst; eauto.
Qed.

Lemma brep_plain b ix r : brep_rule brep eqk b ix = Some r ->
  { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }.
Proof.
  destruct b as [kind p q i]. unfold brep_rule. cbn [b_kind b_p b_q b_i].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; eexists; reflexivity.
Qed.

Theorem brep_results_typed b ix r : brep_rule brep eqk b ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found. destruct (brep_plain b ix r found) as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last _ _ _ _ _ _ _ premises).
Qed.
End Results.
