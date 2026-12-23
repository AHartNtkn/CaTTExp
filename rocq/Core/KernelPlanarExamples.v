(* Multimaps in the kernel's one table (Core/Kernel.v): planar composites are
   coherences there, and the cells of type ≡ between them are used by the same
   induction as every other cell. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.Kernel.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation rl := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Definition accepts G t A := checks K T 40 G t A.
Definition ctx_ok G := check_ctx K T (check_premises K T 40) G.
Definition ty_ok G A := andb (ctx_ok G) (check_ty K T (check_premises K T 40) G A).
Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition c_ D A := coh_ rl D A (ids (len D)).
Definition cs D A ts := coh_ rl D A (sl ts).
Definition hom vs z : Ty K := arr star (objlist mm vs) (var z).

(* X Y Z A B = 0 … 4, f : (X, Y ▸ Z) (5), g : (A ▸ X) (6), h : (B ▸ Y) (7) *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
Definition bin : Ctx K := extend (extend (stars 4) (hom [0; 1] 2)) (hom [3] 0).
Definition binR : Ctx K := extend (extend (stars 4) (hom [0; 1] 2)) (hom [3] 1).
Definition in_left x y z w f g := cs bin (hom [3; 1] 2) [var x; var y; var z; var w; f; g].
Definition in_right x y z w f g := cs binR (hom [0; 3] 2) [var x; var y; var z; var w; f; g].
Definition g_first := in_right 3 1 2 4 (in_left 0 1 2 3 (var 5) (var 6)) (var 7).
Definition h_first := in_left 0 4 2 3 (in_right 0 1 2 4 (var 5) (var 7)) (var 6).
Definition B : Ty K := hom [3; 4] 2.
Definition swap : Tm K := c_ P (eqv B g_first h_first).
Example composite_typed : accepts P g_first B = true. Proof. vm_compute. reflexivity. Qed.
Example wrong_order : accepts P g_first (hom [4; 3] 2) = false. Proof. vm_compute. reflexivity. Qed.
Example wrong_order_control : ty_ok P (hom [4; 3] 2) = true. Proof. vm_compute. reflexivity. Qed.
(* The two orders agree by a coherence of type ≡, *)
Example swap_typed : accepts P swap (eqv B g_first h_first) = true. Proof. vm_compute. reflexivity. Qed.
(* and its arrow is typed, as KernelCells.v's [cell_arrow] says of every cell of
   type ≡ *)
Example swap_arrow : accepts P (arrow_of rl B g_first h_first swap) (arr B g_first h_first) = true. Proof. vm_compute. reflexivity. Qed.
