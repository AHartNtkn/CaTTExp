(* Checks of Core/Image.v in the kernel's table (Core/Kernel.v's bare_kernel). *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.StructureNames Core.Structures Core.Kernel Core.Brep Core.StructuresExamples Core.FullOver Core.FullOverExamples Core.Image.
Import ListNotations.
Local Abbreviation v := (@var name).

(* the signature is the one checked in Core/FullOverExamples.v (e_signature: a first signature
   over L, with the (form) row) *)
Example image_sig_checked : image_sig n_st n_cell = Ee. Proof. reflexivity. Qed.
(* over G, L, g : G → L, Img(g) is an object, p : Img(g) → L, j : G → Img(g), and o_j : j ; p ≡ g *)
Definition C3 := ctx [star; star; ar 0 1].
Definition I := Img n_st n_cell (v 0) (v 1) (v 2).
Example img_typed : checks C3 I star && checks C3 (img_p n_st n_cell (v 0) (v 1) (v 2)) (arr star I (v 1)) &&
  checks C3 (img_j n_st n_cell (v 0) (v 1) (v 2)) (arr star (v 0) I) &&
  checks C3 (img_oj n_st n_cell (v 0) (v 1) (v 2)) (eqv (arr star (v 0) (v 1)) (comp (v 0) I (img_j n_st n_cell (v 0) (v 1) (v 2)) (v 1) (img_p n_st n_cell (v 0) (v 1) (v 2))) (v 2)) = true.
Proof. vm_compute. reflexivity. Qed.
(* the (gen) row at j and the (lift) row. The (gen) rows at p, o_j, d, o_d (about 2 minutes) and at
   e, o_e (about 25 minutes) hold too, checked outside the build *)
Example img_rows : forallb (fun i => at_arity (n_st (mk_st s_gen true 3 i)) (sig (image_sig n_st n_cell))) [5] &&
  at_arity (n_st (mk_st s_lift true 3 3)) (sig (image_sig n_st n_cell)) = true.
Proof. vm_compute. reflexivity. Qed.
(* a typed instance of the lift: over a structure (Y, q, k, o_k, d_Y, o_dY, e_Y, o_eY) of the same
   signature, which is image_sig itself read as a context, the lift is a map Img(g) → Y *)
Definition img_lift_typed_ctx : Ctx name := image_sig n_st n_cell.
Example img_lift_typed : checks img_lift_typed_ctx (img_lift n_st n_cell (v 0) (v 1) (v 2) (map v [3; 4; 5; 6; 7; 8; 9; 10]))
  (arr star (Img n_st n_cell (v 0) (v 1) (v 2)) (v 3)) = true.
Proof. vm_compute. reflexivity. Qed.
