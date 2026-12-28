(* The operation symbol (img) (spec/kernel-summary.md §8; notes/ad-hoc-primitives.md §2.4), as rows
   of a table in the kernel without marks (port item N16 of notes/port-scope.md).

     (img)    L, G : ⋆,  g₀ : G → Core(L),  i : Inv(G → G ×_{Core L} G)   ⟹   Inv(G → Core(Img(ι ∘ g₀)))

   The other symbol of §8, (fill), is in the kernel's table (Core/FillRows.v).

   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, with |c| the
   arrow coherence `arrow_of` of Core/Contract.v. The rule is one operation
   symbol for each component of Inv, img_c and img_d. A symbol is a row with no
   premises other than its own arity and result: an operation symbol has a finite
   arity Γ_h and a type A_h (sheet §5), and Typing.v checks both (`given`) wherever
   the symbol is used. The second symbol takes the same arity and its type mentions
   the first symbol applied to that arity.

   The formers that the arity mentions (Core, ι, Img, the fibre product
   G ×_{Core L} G with its diagonal, and the map G → Core(Img(ι ∘ g₀))) are
   parameters here: functions from their arguments to terms. Core(–) is a last structure
   of Core/Structures.v (Core/CoreCan.v) and the fibre product is one too (Core/Desc.v,
   `pull`), but Img has a source with two carriers over a base, which the rows do not take.
   ImgCellsExamples.v instantiates all of them with opaque heads, whose arities and types the
   checker checks, so the arities of the two symbols are checked against the real
   rules for ≡ and only the formers are stand-ins.

   Not here: the formers themselves, the validity test of the symbols
   beyond typing, and soundness. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract.
Import ListNotations.

Inductive op_name := img_c | img_d.
Definition op_eqb a b := match a, b with
  | img_c, img_c | img_d, img_d => true | _, _ => false end.
Lemma op_eqb_sound a b : op_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Section ImgCells.
Context {K : Type} (cell : coh_name -> K) (op : op_name -> K).
(* The formers, by their arguments *)
Variables (core : Tm K -> Tm K)                       (* Core(L) *)
          (iota : Tm K -> Tm K)                       (* ι : Core(L) → L *)
          (img : Tm K -> Tm K -> Tm K -> Tm K)        (* Img(g) for L, G, g : G → L *)
          (pb : Tm K -> Tm K -> Tm K -> Tm K)         (* G ×_{Core L} G for L, G, g₀ *)
          (diag : Tm K -> Tm K -> Tm K -> Tm K)       (* G → G ×_{Core L} G *)
          (fact : Tm K -> Tm K -> Tm K -> Tm K).      (* G → Core(Img(ι ∘ g₀)) *)

Definition ctx_of (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition o (x y : Tm K) : Ty K := arr star x y.
Definition e (x y : Tm K) : Ty K := eqv star x y.
Definition bar_ (x y c : Tm K) : Tm K := arrow_of cell star x y c.

(* (img): L = 0, G = 1, g₀ = 2, c = 3, d = 4 *)
Definition img_arity : Ctx K :=
  let L := var 0 in let G := var 1 in let g0 := var 2 in
  ctx_of [star; star; o G (core L); e G (pb L G g0); eqv (o G (pb L G g0)) (bar_ G (pb L G g0) (var 3)) (diag L G g0)].
Definition img_target : Tm K :=
  let L := var 0 in let G := var 1 in let g0 := var 2 in
  core (img L G (then_ star G (core L) L g0 (iota L))).
Definition img_c_ty : Ty K := e (var 1) img_target.
Definition img_c_tm : Tm K := former (op img_c) d_nil (ids 5).
Definition img_d_ty : Ty K :=
  eqv (o (var 1) img_target) (bar_ (var 1) img_target img_c_tm) (fact (var 0) (var 1) (var 2)).

Definition op_row (k : op_name) : row K := match k with
  | img_c => {| premises := []; arity := img_arity; result := img_c_ty |}
  | img_d => {| premises := []; arity := img_arity; result := img_d_ty |} end.
(* The symbols take no index *)
Definition op_rows (k : op_name) (ix : Data K) : option (row K) :=
  match ix with d_nil => Some (op_row k) | _ => None end.
End ImgCells.
