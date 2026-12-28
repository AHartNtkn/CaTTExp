(* "Full over ⋆", for Design/OverSort.v: the object X ↓ X of arrows of ⋆ between two points of X, and the first full
   part of ⋆ that has a given object N as a point, which is the smallest example of a universe. For it the signature,
   the generators and one (lift) are checked, not (unit) and the other lifts. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators.
Import ListNotations.
Local Notation v := (@var name).
(* a row for a last structure, at its own arity *)
Definition ok_last k i q ix := remembers star_table (match star_rows (mk_st k false q i) ix with
  | Some r => [is_tm (arity r) (former (n_st (mk_st k false q i)) ix (ids (len (arity r)))) (result r)]
  | None => [is_ctx (extend empty (arr star (v 0) (v 0)))] end).

(* 1. X ↓ X over X and El: 9 W, 10 11 a b : W → X, 12 13 the map a ; El → b ; El and its cell over X. Its third
   entry starts from the total object of a ; El, that is ⊤ ↓ W. The kernel's own test refuses such a source *)
Example hom_signature : ok_ctx_ hom_sig && last_signature 9 hom_sig && negb (signature n_st n_cell Kernel.bare_same Kernel.multimap false 9 hom_sig) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example hom_formed : ok_last s_form 9 9 (sig hom_sig) && forallb (fun i => ok_last s_gen i 9 (sig hom_sig)) [10; 11; 12; 13] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example hom_lift : ok_last s_lift 9 9 (sig hom_sig) && forallb (fun i => ok_last s_lift_cell i 9 (sig hom_sig)) [10; 11; 12; 13] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* 2. μ(X full over ⋆;  z : ⊤ → X over N): 2 X, 3–10 El, 11 12 "full", 13 z, 14–17 o_z. That the entries 11 and 12 are
   well typed says that the map from the arrows of X to X ↓ X, by transport, is one *)
Definition full_ E x : Ctx name := fold_left extend (full_types x) E.
Definition V1 := op_ (full_ (over_star_ G1) 2) 2 top0 (v 0) (v 1).
Example universe_context : ok_ctx_ V1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example universe_signature : star_signature 2 V1 && full_at 2 V1 2 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* so its first structure U is one: U, its family and its point have their types, and U is full. Its arrows are the
   maps between its objects *)
Theorem universe_generators : ok_sub name star_table G1 (gens true 2 V1) V1.
Proof.
  apply (generators_ok true 2 V1).
  - pose proof (remembers_sound star_table _ universe_context) as h. inversion h as [|? ? p _]; subst. now inversion p.
  - exact (proj1 (proj1 (andb_true_iff _ _) universe_signature)).
  - intros k i [->| ->]; vm_compute; reflexivity.
Qed.
Example universe_lift : ok_row s_lift 2 2 (sig V1) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* half of "full" is refused *)
Example refused_half : refused 2 (extend (over_star_ G1) (nth 0 (full_types 2) star)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
