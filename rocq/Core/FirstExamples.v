(* Initial models as first structures (Core/Structures.v), restating some of
   what Core/BrepExamples.v showed for BREP at Φ = X_i, with one new case of
   two sorts: operations between sorts, a loop, and refusals. The
   table is the one of Core/StructuresExamples.v. Not restated here:
   zero_is_not_succ, zero_wrong_body (a failed premise), labelled_rejected,
   no_op_at_sort, the lift at a loop, η and its β, the whiskerings, and the
   refusals of lifted higher cells (wrong body, odd, empty, bad boundary).
   Labels have left the kernel; the rest is to come with the lift and (nat)
   at cells, once the type of a morphism is settled
   (notes/morphisms-by-contraction.md). Refusals of `rows` are turned into
   "no derivation" by no_row; `checks … = false` is the checker's verdict
   only. *)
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
Example two_sorts_lift_X : checks E2 (hd s_lift true 1 1 E2 (ids 6)) (arr star UX (var 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example two_sorts_lift_Y : checks E2 (hd s_lift true 1 2 E2 (ids 6)) (arr star UY (var 2)) = true. Proof. vm_compute. reflexivity. Qed.
(* The ends of a generic operation are in order: f is UX → UY, not UY → UX (checker verdict) *)
Example two_sorts_f_wrong : checks P1 (hd s_gen true 1 4 E2 (ids 1)) (arr star UY UX) = false. Proof. vm_compute. reflexivity. Qed.

(* A directed loop: (X, b : P → X, l : b ⇒ b), the free object on a loop over P *)
Definition Eloop := ctx [star; star; ar 0 1; arr (ar 0 1) (var 2) (var 2)].
Definition Ul := hd s_form true 1 1 Eloop (ids 1).
Definition uloop := hd s_gen true 1 2 Eloop (ids 1).
Example loop_formed : checks P1 Ul star = true. Proof. vm_compute. reflexivity. Qed.
Example loop_cell : checks P1 (hd s_gen true 1 3 Eloop (ids 1)) (arr (arr star (var 0) Ul) uloop uloop) = true. Proof. vm_compute. reflexivity. Qed.

(* Refusals *)
(* An operation into a parameter is refused after other entries: (X, x : P → X, f : X → P).
   Only a map right after X puts X over an object (Core/OverObjectExamples.v).
   No term is formed at this index, of any type. *)
Definition Epar := ctx [star; star; ar 0 1; ar 1 0].
Example into_parameter_refused G s A : ok_tm name T G (former (n_st (mk_st s_form true 1 1)) (d_ctx Epar [] d_nil) s) A -> False.
Proof. apply no_row. reflexivity. Qed.
(* A sort that is a parameter is not a sort of the signature (E2 itself is accepted above) *)
Example no_form_at_parameter G s A : ok_tm name T G (former (n_st (mk_st s_form true 1 0)) (d_ctx E2 [] d_nil) s) A -> False.
Proof. apply no_row. reflexivity. Qed.
