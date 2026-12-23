(* The rows of Core/StructuresGrpd.v see definitions, so [family_natural] of
   Core/Kernel.v fails for the structure heads.

   StructuresGrpd.v recognises a grade's datum by comparing a signature's last
   entries with the computed ones (`datum_at`, with eqb_ty). An entry can
   mention a definition whose body makes it equal to a datum. Before unfolding
   the signature has no data, and its rows are those of Core/Structures.v; after
   unfolding it has data, and the rows read a shorter prefix. Here
     (X : ⋆; s : ⊤ → X; ε : s ∘ ! ≡ I(X)),   I(X) := 1_X a definition,
   is a first signature with no data and three entries; unfolded it is the datum
   of trunc −2 at X. The cell of (lift) at ε has a row before unfolding, typed
   with the definition, and none after. So the premise [structures] of
   [kernel_natural] is false for this head, whatever the proof.
   Core/StructuresNatural.v proves the premise for the rows of
   Core/Structures.v, which read no grade. *)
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
  split; [intros [c|mm|b|d|b|[|n]] ix r found; try reflexivity; discriminate found|].
  intros [c|mm|b|d|b|[|n]] dd e; try discriminate e. injection e as <-. reflexivity.
Qed.
Definition Ed : Ctx K := fold_left extend [star; arr star top' (var 0);
  eqv (arr star (var 0) (var 0)) (Brep.comp (var 0) top' (CarrierData.bang structure (var 0)) (var 0) (var 1)) (I (var 0))] empty.
Definition ix : Data K := d_ctx Ed [] d_nil.
Definition lc : st_name := mk_st s_lift_cell true 0 2.
Definition TD := with_definitions KT defs.
Lemma data_appear : data_start structure rule (same_head Nat.eqb) true 0 Ed = 3 /\
  data_start structure rule (same_head Nat.eqb) true 0 (map_ctx (unfold KT defs) Ed) = 1.
Proof. split; vm_compute; reflexivity. Qed.
Lemma before : { r | term_rows K TD (structure lc) ix = Some r /\
  Typing.checks K TD 60 (arity r) (former (structure lc) ix (ids (len (arity r)))) (result r) = true }.
Proof. eexists. split; [reflexivity|]. vm_compute. reflexivity. Qed.
Lemma after : term_rows K KT (structure lc) (map_data (unfold KT defs) ix) = None.
Proof. vm_compute. reflexivity. Qed.
Theorem grpd_sees_definitions : family_natural Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b)) (structure lc) -> False.
Proof.
  intros h. destruct before as [r [found typed]]. apply (checks_sound K TD) in typed as [_ d].
  assert (all : ok_all K TD (given r)).
  { inversion d as [| |G k ix' r' s found' all args]. subst. cbn [TD term_rows with_definitions defs] in found'. cbn [TD term_rows with_definitions defs] in found.
    rewrite found in found'. injection found' as <-. exact all. }
  specialize (h defs defs_separate ix r found all).
  assert (term_rows K KT (structure lc) (map_data (unfold KT defs) ix) = Some (map_row (unfold KT defs) r)) as h' by exact h.
  rewrite after in h'. discriminate h'.
Qed.
