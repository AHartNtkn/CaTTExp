(* The image of a map a : G → H (spec/kernel-summary.md §6, (fill)),
     Im(a) := μ(M over H; η : G → M over a; t : pr₁ ≡ pr₂ : M ×_H M → M over H),
   as a first structure of the kernel's table: M ×_H M is a former at entries that are not
   carriers, along p : M → H, an entry; M is over the object H (Core/Structures.v, [over_base]).
   S(h) at M ×_H M is 1⟨h⟩ over the entries M and p ([image_prefix]). *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.StructureNames Core.Structures Core.Kernel Core.Brep Core.Desc Core.StructuresExamples.
Import ListNotations.
Local Abbreviation rows := (term_rows name T).
(* 0 G, 1 H, 2 a : G → H, then 3 M, 4 p, 5 η, 6 o_η : η ; p ≡ a, 7 t, 8 o_t : t ▹ p ≡ the cell of the pullback *)
Definition MM : Tm name := pull n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition pr1 : Tm name := p_up n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition pr2 : Tm name := p_down n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition join : Tm name := p_cell n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition join_over : Tm name := whisk_at n_cell false [false] [MM; var 3; var 1; var 4] [(pr1, pr2)] (var 7).
Definition Eimage := ctx [star; star; ar 0 1; star; ar 3 1; ar 0 3; eqv (ar 0 1) (comp (var 0) (var 3) (var 5) (var 1) (var 4)) (var 2);
  eqv (arr star MM (var 3)) pr1 pr2;
  eqv (eqv (arr star MM (var 1)) (comp MM (var 3) pr1 (var 1) (var 4)) (comp MM (var 3) pr2 (var 1) (var 4))) join_over join].
Example image_context : ctx_ok Eimage = true.
Proof. vm_compute. reflexivity. Qed.
Example image_signature : any_signature (K := name) n_st bare_same Kernel.multimap 3 Eimage = true.
Proof. vm_compute. reflexivity. Qed.
Example image_prefix : classify (K := name) n_st bare_same Kernel.multimap 3 Eimage MM = Some p_open /\ open_top 3 MM = 5.
Proof. vm_compute. split; reflexivity. Qed.
Example image_nat_context : ctx_ok (ncx 3 Eimage 9) = true.
Proof. vm_compute. reflexivity. Qed.
Definition st_im k i : name := n_st (mk_st k true 3 i).
Example image_formed : at_arity (st_im s_form 3) (sig Eimage) = true.
Proof. vm_compute. reflexivity. Qed.
Example image_gens : forallb (fun i => at_arity (st_im s_gen i) (sig Eimage)) [4; 5; 6; 7; 8] = true.
Proof. vm_compute. reflexivity. Qed.
Example image_lift : at_arity (st_im s_lift 3) (sig Eimage) = true.
Proof. vm_compute. reflexivity. Qed.
Example image_lift_cells : forallb (fun i => at_arity (st_im s_lift_cell i) (sig Eimage)) [4; 5; 6; 7; 8] = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit) at the image, in the usual form: the lift of M's own entries to M is 1 *)
Definition UM := hd s_form true 3 3 Eimage (ids 3).
Example image_unit : checks (Brep.take 3 Eimage) (uunit true 3 3 (sig Eimage))
  (eqv (arr star UM UM) (hd s_lift true 3 3 Eimage (gen_sub n_st true 3 (sig Eimage) Eimage)) (one UM)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Without the cell over H, or with another cell in its place, t is refused. The other cells are the right one
   with its sides exchanged, and refl of either side; each of the three contexts is well typed. *)
Example image_uncovered : rows (st_im s_form 3) (sig (Brep.take 8 Eimage)) = None.
Proof. vm_compute. reflexivity. Qed.
Definition with_cell a b := extend (Brep.take 8 Eimage)
  (eqv (eqv (arr star MM (var 1)) (comp MM (var 3) pr1 (var 1) (var 4)) (comp MM (var 3) pr2 (var 1) (var 4))) a b).
Example image_wrong_cell : map (fun E => (ctx_ok E, rows (st_im s_form 3) (sig E))) [with_cell join join_over; with_cell join_over join_over; with_cell join join] =
  repeat (true, None) 3.
Proof. vm_compute. reflexivity. Qed.
(* An argument that is no entry: M ×_H M along the composite 1 ; p is refused *)
Definition along : Tm name := comp (var 3) (var 3) (one (var 3)) (var 1) (var 4).
Definition Eimage_term := ctx [star; star; ar 0 1; star; ar 3 1; arr star (pull n_st (var 3) (var 1) along (var 3) along) (var 3)].
Example image_term_refused : ctx_ok Eimage_term = true /\ any_signature (K := name) n_st bare_same Kernel.multimap 3 Eimage_term = false.
Proof. vm_compute. split; reflexivity. Qed.
