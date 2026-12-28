(* "Full over ⋆", for Design/OverSort.v: the object X ↓ X of arrows of ⋆ between two points of X, and the first full
   part of ⋆ that has a given object N as a point, which is the smallest example of a universe. For it the signature,
   the generators and one (lift) are checked, not (unit) and the other lifts.
   Then the first of the two entries that the sheet has for "full", d : a → b over g ([full_d]), and the lemma that the second
   one needs: what h ◃ d lies over. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators.
From CaTTExp Require Core.TransportBaseChange.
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

(* 3. The entry d : a → b over g, with source X ↓ X, and o_d: the transport along d is g, as for every r over ω *)
Definition full_d (E : Ctx name) x : Ctx name :=
  let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in let g i := hom_head s_gen i (map v (seq x 9)) in
  let H := hom_head s_form 9 (map v (seq x 9)) in let P := pull n_st e X p H (g 10) in let w := comp P H (p_down n_st e X p H (g 10)) X (g 11) in
  let t := transport x true H (g 10) (g 11) (v j) in
  let c1 := eqn P X (comp P e t X p) w (transport_over x true H (g 10) (g 11) (v j)) in
  let c2 := turn n_cell (eqn P X (comp P e (g 12) X p) w (g 13)) in
  fold_left extend [arr (arr star H X) (g 10) (g 11); eqv (arr star P e) t (g 12);
    eqv (eqv (arr star P X) (comp P e t X p) (comp P e (g 12) X p)) (whisk_at n_cell false [false] [P; e; X; p] [(t, g 12)] (v (1 + j))) (pf (thn n_cell c1 c2))] E.
Definition Dfull := full_d (over_star_ (ctx [])) 0.
Example d_context : ok_ctx_ Dfull = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* it is an entry like the others: a morphism has a component at it. Only the context and the signature are checked here, and
   not (lift), (unit) and (nat) *)
Example d_signature : star_signature 0 Dfull && cell_over 0 Dfull 9 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example d_roles : map (role_at 0 Dfull) (seq 9 3) = [plain; plain; plain]. Proof. vm_compute. reflexivity. Qed.
Example d_with_a_point : star_signature 2 (op_ (full_d (over_star_ G1) 2) 2 top0 (v 0) (v 1)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.

(* 4. The transport along h ◃ r is the base change of h followed by the one along r, for r : u → w between maps S → X and
   h : W → S (Core/TransportBaseChange.v): over X and El (0 to 8), with S, u, w, r at 9 to 12 and W, h at 13, 14 *)
Theorem transport_base_change : let u := v 10 in let w := v 11 in let h f := comp (v 13) (v 9) (v 14) (v 0) f in
  let P := pull n_st (v 1) (v 0) (v 2) (v 9) u in let P' := pull n_st (v 1) (v 0) (v 2) (v 13) (h u) in
  ok_tm name Kernel.bare_kernel TransportBaseChange.Bc (pf TransportBaseChange.base_change)
    (eqv (arr star P' (v 1)) (transport 0 true (v 13) (h u) (h w) (lwhisker (v 13) (v 9) (v 14) (v 0) u w (v 12)))
      (comp P' P TransportBaseChange.hb (v 1) (transport 0 true (v 9) u w (v 12)))).
Proof. intros u w h P P'. exact TransportBaseChange.base_change_ok. Qed.
