(* Initial models as first structures (Core/Structures.v), restating what
   Core/BrepExamples.v showed for BREP at Φ = X_i: several sorts, operations
   between them, loops and cells between operations, and the refusals. The
   table is the one of Core/StructuresExamples.v. Cells of cells (BREP's b_lam_hi
   and b_beta_hi) are not in the fragment of Structures.v yet; one refusal below
   records that. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.Structures Core.StructuresExamples.
Import ListNotations.

(* Two sorts: (X, Y, x : P → X, f : X → Y, g : Y → X), over a parameter P *)
Definition E2 := ctx [star; star; star; ar 0 1; ar 1 2; ar 2 1].
Definition UX := hd s_form true 1 1 E2 (ids 1).
Definition UY := hd s_form true 1 2 E2 (ids 1).
Example two_sorts_X : checks P1 UX star = true. Proof. vm_compute. reflexivity. Qed.
Example two_sorts_Y : checks P1 UY star = true. Proof. vm_compute. reflexivity. Qed.
Example two_sorts_f : checks P1 (hd s_gen true 1 4 E2 (ids 1)) (arr star UX UY) = true. Proof. vm_compute. reflexivity. Qed.
Example two_sorts_g : checks P1 (hd s_gen true 1 5 E2 (ids 1)) (arr star UY UX) = true. Proof. vm_compute. reflexivity. Qed.
(* The lift has one map at each sort *)
Example two_sorts_lift_Y : checks E2 (hd s_lift true 1 2 E2 (ids 6)) (arr star UY (var 2)) = true. Proof. vm_compute. reflexivity. Qed.
(* An operation of the generic structure has the generic sorts as ends, not the variable ones *)
Example two_sorts_f_wrong : checks P1 (hd s_gen true 1 4 E2 (ids 1)) (arr star UY UX) = false. Proof. vm_compute. reflexivity. Qed.

(* A directed loop: (X, b : P → X, l : b ⇒ b), the free object on a loop over P *)
Definition El := ctx [star; star; ar 0 1; arr (ar 0 1) (var 2) (var 2)].
Definition Ul := hd s_form true 1 1 El (ids 1).
Definition ub := hd s_gen true 1 2 El (ids 1).
Example loop_formed : checks P1 Ul star = true. Proof. vm_compute. reflexivity. Qed.
Example loop_cell : checks P1 (hd s_gen true 1 3 El (ids 1)) (arr (arr star (var 0) Ul) ub ub) = true. Proof. vm_compute. reflexivity. Qed.

(* Refusals *)
(* An operation into a parameter needs the base, which is not encoded: (X, x : P → X, f : X → P) *)
Definition Ep := ctx [star; star; ar 0 1; ar 1 0].
Example into_parameter_refused : rows (n_st (mk_st s_form true 1 1)) (d_ctx Ep [] d_nil) = None. Proof. reflexivity. Qed.
(* A cell between operations into a parameter: the same *)
Definition Epc := ctx [star; star; ar 1 0; ar 1 0; arr (ar 1 0) (var 2) (var 3)].
Example cell_into_parameter_refused : rows (n_st (mk_st s_form true 1 1)) (d_ctx Epc [] d_nil) = None. Proof. reflexivity. Qed.
(* A cell of cells: (X, a b : P → X, r s : a ⇒ b, t : r ⇛ s), not in the fragment yet *)
Definition Ehi := ctx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (var 2) (var 3); arr (ar 0 1) (var 2) (var 3);
                       arr (arr (ar 0 1) (var 2) (var 3)) (var 4) (var 5)].
Example cell_of_cells_not_yet : rows (n_st (mk_st s_form true 1 1)) (d_ctx Ehi [] d_nil) = None. Proof. reflexivity. Qed.
(* A sort that is a parameter is not a sort of the signature *)
Example no_form_at_parameter : rows (n_st (mk_st s_form true 1 0)) (d_ctx E2 [] d_nil) = None. Proof. reflexivity. Qed.
