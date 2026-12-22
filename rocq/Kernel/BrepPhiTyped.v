From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Weakening Subst GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Presupposition
  Kernel.Brep Kernel.Cones Kernel.BrepPhi.
Import ListNotations.

(* The obligation `result_typed` of Kernel/Presupposition.v for BREP at a
   general cone target, in any kit. Each rule judges the context or type of its
   result among its premises (the ∀ rule its parameter context, a leg rule its
   cone entry), so the result is typed by a premise; Λ's result is an arrow
   between two typed premises. *)
Section Typed.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (phi : phi_name -> K) (kit : formers K).
Local Notation eqbK := (eqb_const sig).

Theorem phi_results_typed b ix r :
  phi_rule phi eqbK b ix = Some r -> result_typed sig kit r ix.
Proof.
  intros found env _ _ _ premises.
  destruct b as [kind p q j]. unfold phi_rule in found. cbn [g_kind g_p g_q g_j] in found.
  destruct kind.
  - destruct ix as [|E ms [|Θ ns' [| | | |θ fsd]| | |]| | |]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (phi_decl _ _ _ _ _ _ _); [|discriminate]. injection found as <-.
    inversion premises as [| ? ? ? ? ? _ rest| | | |]; subst.
    inversion rest as [| ? ? ? ? ? _ rest'| | | |]; subst.
    inversion rest' as [| ? ? ? ? ? wf _| | | |]; subst.
    cbn [plain_rule result arity arity_marks parameters]. now apply ok_star.
  - destruct ix as [|E ms [|Θ ns' [| | | |θ fsd]| | |]| | |]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _); [|discriminate]. injection found as <-.
    inversion premises as [| ? ? ? ? ? _ rest| | | |]; subst.
    inversion rest as [| ? ? ? ? ? _ rest'| | | |]; subst.
    inversion rest' as [| |? ? ? ? ? ? typed _| | |]; subst.
    exact typed.
  - destruct ix as [|P ns [|E ms [|Θ ns' [| | | |θ [| | | |v [| | |W [| | | |c fsd]|]]]| | |]| | |]| | |]; try discriminate.
    destruct (read_fillers fsd) as [fs|]; [|discriminate].
    destruct (_ && _ && _ && _); [|discriminate]. injection found as <-.
    inversion premises as [| ? ? ? ? ? _ rest| | | |]; subst.
    inversion rest as [| | |? ? ? ? ? ? ? ? U _ rest'| |]; subst.
    inversion rest' as [| | | | |? ? ? ? ? ? ? ? ? ? item' W' _ _]; subst.
    cbn [item] in item'. injection item' as <-.
    cbn [plain_rule result arity arity_marks parameters]. now apply ok_arr.
  - discriminate.
Qed.
End Typed.
