(* The operation symbols (img) and (cubes) (spec/kernel-summary.md §8;
   notes/ad-hoc-primitives.md §2.4), as rows of a table in the kernel without
   marks (port items N16 and N17 of notes/port-scope.md).

     (img)    L, G : ⋆,  g₀ : G → Core(L),  i : Inv(G → G ×_{Core L} G)   ⟹   Inv(G → Core(Img(ι ∘ g₀)))
     (cubes)  X, Y : ⋆,  f : X → Y,  i : Inv(Cube(f))                     ⟹   Inv(f)

   (cubes) is the sheet's assumption 10 (spec/kernel-summary.md §8; notes/cubes-in-place-of-disks.md,
   S131, read): Cube(X) := Core([Q, X]), with Q the family of cubes Q₀ = ⊤,
   Q_{k+1} = Q_k ⊗ I. Cubes have no side of ⊗. It replaces (cells), the form with disks
   and Inv(Cell(f)), which is now derived (§11).

   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, with |c| the
   arrow coherence `arrow_of` of Core/Contract.v. Each rule is one operation
   symbol for each component of Inv, so four symbols: img_c, img_d, cubes_c,
   cubes_d. A symbol is a row with no premises other than its own arity and
   result: an operation symbol has a finite arity Γ_h and a type A_h (sheet
   §5), and Typing.v checks both (`given`) wherever the symbol is used. The
   second symbol of each pair takes the same arity and its type mentions the
   first symbol applied to that arity.

   The formers that the arities mention (Core, ι, Img, the fibre product
   G ×_{Core L} G with its diagonal, the map G → Core(Img(ι ∘ g₀)), and Cube
   on objects and on maps) are parameters here: functions from their
   arguments to terms. They are not yet in Core. What each waits on in Core/Structures.v:
     Core(–)      last entries whose source is the list (X, I) (sheet §8, S122);
     Cube(–)      Q, a first structure over ℕ with the multimap entry m : (X, I ▸ X),
                  and [Q, X], whose entry e has the source Q ↓ W;
     Img          limit sources and targets;
     ×_{Core L}   the linear source N ×_P X.
   (Port items N16, N17, N19.) ImgCellsExamples.v instantiates them with opaque heads, whose arities and types the checker
   checks, so the arities of the four symbols are checked against the real
   rules for ≡ and only the formers are stand-ins.

   Not here: the formers themselves, the validity tests of the symbols
   beyond typing, soundness (notes/reviews/cells-rule-soundness-2026-12-23.md
   is at argument level), and the derived rules (E′), (FULL-uni),
   (FULL-lift), (FULL-pr). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract.
Import ListNotations.

Inductive op_name := img_c | img_d | cubes_c | cubes_d.
Definition op_eqb a b := match a, b with
  | img_c, img_c | img_d, img_d | cubes_c, cubes_c | cubes_d, cubes_d => true | _, _ => false end.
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
          (fact : Tm K -> Tm K -> Tm K -> Tm K)       (* G → Core(Img(ι ∘ g₀)) *)
          (cubeobj : Tm K -> Tm K)                    (* Cube(X) := Core([Q, X]) *)
          (cubemap : Tm K -> Tm K -> Tm K -> Tm K).   (* Cube(f) : Cube(X) → Cube(Y) *)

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

(* (cubes): X = 0, Y = 1, f = 2, c = 3, d = 4 *)
Definition cubes_arity : Ctx K :=
  let X := var 0 in let Y := var 1 in let f := var 2 in
  ctx_of [star; star; o X Y; e (cubeobj X) (cubeobj Y);
          eqv (o (cubeobj X) (cubeobj Y)) (bar_ (cubeobj X) (cubeobj Y) (var 3)) (cubemap X Y f)].
Definition cubes_c_ty : Ty K := e (var 0) (var 1).
Definition cubes_c_tm : Tm K := former (op cubes_c) d_nil (ids 5).
Definition cubes_d_ty : Ty K := eqv (o (var 0) (var 1)) (bar_ (var 0) (var 1) cubes_c_tm) (var 2).

Definition op_row (k : op_name) : row K := match k with
  | img_c => {| premises := []; arity := img_arity; result := img_c_ty |}
  | img_d => {| premises := []; arity := img_arity; result := img_d_ty |}
  | cubes_c => {| premises := []; arity := cubes_arity; result := cubes_c_ty |}
  | cubes_d => {| premises := []; arity := cubes_arity; result := cubes_d_ty |} end.
(* The symbols take no index *)
Definition op_rows (k : op_name) (ix : Data K) : option (row K) :=
  match ix with d_nil => Some (op_row k) | _ => None end.
End ImgCells.
