(* Regression: the rows of Core/StructuresGrpd.v no longer see definitions.

   StructuresGrpd.v used to recognise a grade's datum by comparing a signature's
   last entries with the computed ones. An entry can mention a definition whose
   body makes it equal to a datum, so unfolding could turn ordinary entries
   into data and change the rows, and [family_natural] of Core/Kernel.v failed
   for the structure heads. Here
     (X : ⋆; s : ⊤ → X; ε : s ∘ ! ≡ I(X)),   I(X) := 1_X a definition,
   is a first signature with three entries; unfolded, it has the shape of the
   datum of trunc −2 at X. The cell of (lift) at ε had a row before unfolding
   and none after.

   Now data are displayed by the index (d_ctx E₀ [] (d_ctx D [] rest)), never
   found by shape. This plain index has no data before or after unfolding, its
   rows are those of Core/Structures.v, and the row after unfolding is the
   unfolded row (`natural_here`). *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.Definitions Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.Kernel.
Import ListNotations.
Local Notation K := (head nat).
Definition KT : table K := kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b)).
Definition top' : Tm K := CarrierData.top structure.
(* I(X) := 1_X *)
Definition I (X : Tm K) : Tm K := former (defined 0) d_nil (sub_extend sub_empty X).
Definition defs : definitions := fun k => match k with
  | defined 0 => Some {| def_arity := extend empty star; def_result := arr star (var 0) (var 0); def_body := Structures.one (var 0) |}
  | _ => None end.
Lemma defs_separate : separate KT defs.
Proof.
  split; [intros [c|mm|b|d|b|p|b|f|i|[|n]] ix r found; try reflexivity; discriminate found|].
  intros [c|mm|b|d|b|p|b|f|i|[|n]] dd e; try discriminate e. injection e as <-. reflexivity.
Qed.
Definition Ed : Ctx K := fold_left extend [star; arr star top' (var 0);
  eqv (arr star (var 0) (var 0)) (Brep.comp (var 0) top' (CarrierData.bang structure (var 0)) (var 0) (var 1)) (I (var 0))] empty.
Definition ix : Data K := d_ctx Ed [] d_nil.
Definition lc : st_name := mk_st s_lift_cell true 0 2.
Definition TD := with_definitions KT defs.
Lemma before : { r | term_rows K TD (structure lc) ix = Some r /\
  Typing.checks K TD 60 (arity r) (former (structure lc) ix (ids (len (arity r)))) (result r) = true }.
Proof. eexists. split; [reflexivity|]. vm_compute. reflexivity. Qed.
Lemma natural_here : term_rows K KT (structure lc) (map_data (unfold KT defs) ix) =
  option_map (map_row (unfold KT defs)) (term_rows K TD (structure lc) ix).
Proof. vm_compute. reflexivity. Qed.
