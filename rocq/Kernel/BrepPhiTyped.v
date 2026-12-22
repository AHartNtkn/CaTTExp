From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition
  Kernel.Brep Kernel.BrepResults Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* The obligation `result_typed` of Kernel/Presupposition.v for BREP at a
   general cone target, in any kit. As in Kernel/BrepResults.v, every rule is a
   Brep.plain_rule, which ends with the premise that its result is well formed,
   so the result is read off the premises. That premise is derivable from the
   others when the cone is well typed; this is the completeness question of
   S86 and is not proved here. *)
Section Typed.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (phi : phi_name -> K) (kit : formers K).
Local Notation eqbK := (eqb_const sig).

Lemma phi_plain b ix r : phi_rule phi eqbK b ix = Some r ->
  { hs | premises r = hs ++ [has_ty (arity r) (arity_marks r) (result r)] }.
Proof.
  destruct b as [kind p q j]. unfold phi_rule. cbn [g_kind g_p g_q g_j].
  repeat match goal with
  | |- (match ?x with _ => _ end = Some _ -> _) => destruct x
  | |- ((if ?x then _ else _) = Some _ -> _) => destruct x
  end; try discriminate; intros [= <-]; eexists; reflexivity.
Qed.

Theorem phi_results_typed b ix r : phi_rule phi eqbK b ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found. destruct (phi_plain b ix r found) as [hs shape].
  intros env _ _ _ premises. rewrite shape in premises. exact (premise_last sig kit _ _ _ _ _ _ _ premises).
Qed.
End Typed.
