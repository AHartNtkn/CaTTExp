(* Signatures that Core/RowsTyped.v covers: the tests of its theorems hold at them, and the rows are there.

   E, over Γ = (V : ⋆), first: X : ⋆, z : V → X, s : X → X, two 2-cells α β : z ; s ⇒ z, a 3-cell α ⇛ β, a 3-cell α ≡ β, and
   d : F X → X at the former F X := μ(Y; u : X → Y) applied to X. So it has levels of → and of ≡, and a source that is a former.
   With a list source ⟪X, X⟫ the test [no_lists] fails, as it should. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.MorphismTyped Core.RowsTyped.
Import ListNotations.
Local Abbreviation H := (head nat).
Local Abbreviation T := (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))).
Local Abbreviation mm := (Kernel.multimap (N := nat)).
Local Abbreviation same := (same_head Nat.eqb).
Local Notation v := (@var H).
Definition ar i j : Ty H := arr star (v i) (v j).
Definition F (x : Tm H) : Tm H := at_head structure s_form true 1 1 (d_ctx (cx [star; star; ar 0 1]) [] d_nil) (sb [x]).
Definition zs : Tm H := comp (v 0) (v 1) (v 2) (v 1) (v 3).
Definition two : Ty H := arr (ar 0 1) zs (v 2).
Definition E : Ctx H := cx [star; star; ar 0 1; ar 1 1; two; two; arr two (v 4) (v 5); eqv two (v 4) (v 5); arr star (F (v 1)) (v 1)].
Definition El : Ctx H := cx [star; star; arr star (lgen mm 2 [v 1; v 1]) (v 1)].
Lemma E_ok : ok_ctx H T E.
Proof. apply (checks_sound H T 60 E (v 0) star). vm_compute. reflexivity. Qed.
Example E_first : signature structure Kernel.rule same mm true 1 E = true. Proof. vm_compute. reflexivity. Qed.
Example E_covered : no_lists Nat.eqb 1 E = true. Proof. vm_compute. reflexivity. Qed.
Example list_not_covered : signature structure Kernel.rule same mm true 1 El = true /\ no_lists Nat.eqb 1 El = false. Proof. vm_compute. now split. Qed.
(* (nat) at C := (V → X′), X′ the carrier of the second structure: the row is there, and it is well typed by the theorem *)
Definition C : Ty H := ar 0 9.
Example nat_at_E : {r & (term_rows H T (structure (mk_st s_nat true 1 0)) (d_ctx E [] (d_ty C d_nil)) = Some r) * typed_row T r}%type.
Proof.
  destruct (st_rows structure Kernel.rule same mm (mk_st s_nat true 1 0) (d_ctx E [] (d_ty C d_nil))) as [r|] eqn:e.
  - exists r. split; [now apply kernel_plain|]. apply (kernel_nat_typed Nat.eqb _ Nat.eqb_refl 1 E E_ok E_covered s_nat _ r (N.signature_any _ _ _ _ _ _ _ E_first) (or_introl eq_refl) e).
    intros G g prem C' fr. injection fr as <- <- <- <-. split; [constructor|]. constructor; [reflexivity|constructor|constructor|constructor]; vm_compute; reflexivity.
  - exfalso. assert (h : match st_rows structure Kernel.rule same mm (mk_st s_nat true 1 0) (d_ctx E [] (d_ty C d_nil)) with Some _ => true | None => false end = true) by (vm_compute; reflexivity).
    rewrite e in h. discriminate.
Qed.
