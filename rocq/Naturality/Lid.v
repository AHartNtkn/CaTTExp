From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks DesArity DesHeads Kernel.Names
  Kernel.Marks Kernel.Typing Naturality.Glue Naturality.DimOne.
Import ListNotations.

(* Lids of invertible cylinders (notes/mark-schemes.md §9.6, Lemma F), as terms
   of the kernel with (DES). First piece of port part R10.

   An inv cylinder over the boundary of a disc goes from (A⁻, A⁺) to (B⁻, B⁺).
   For a cell F : A⁻ → A⁺ the lid is a cell F′ : B⁻ → B⁺, and the filler is an
   inv cell that completes the cylinder.

   Here: the lid with its filler for 1-cells, in both directions, each one term
   over a generic context, with a typing theorem and its marks. The filler is
   inv, and the lid is inv when F is. For any instance, kernel_substitution
   gives the typing and judge_subst the marks. Also the generic boundary for
   2-cells, whose lid and filler are in LidTwo.v. Triangle.v has the triangle
   cell they need. *)
(* A cell with its type *)
Section Cells.
Context {K : Type}.
Definition cell_over := (Tm K * Ty K)%type.

(* Composites along dimension k, with their types *)
Definition cc k (a b : cell_over) : cell_over :=
  (comp k (fst a) (snd a) (fst b) (snd b), comp_type k (fst a) (snd a) (fst b) (snd b)).
Definition ident (x : cell_over) : cell_over :=
  let n := dim K (snd x) in
  (identity n (of_list sub_empty (bd (snd x))) (fst x), arr (snd x) (fst x) (fst x)).
Definition from (c : cell_over) : Tm K := match snd c with arr _ a _ => a | star => var 0 end.
Definition to (c : cell_over) : Tm K := match snd c with arr _ _ b => b | star => var 0 end.
Definition base (c : cell_over) : Ty K := match snd c with arr B _ _ => B | star => star end.
End Cells.
Arguments cell_over : clear implicits.
Local Notation K := kernel_name.
Definition cell := cell_over K.

(* The (DES) heads at a cell c : a → b *)
Definition des_at op (c : cell) : Tm K :=
  apply_des primitive (Build_des_name op (dim K (base c))) (of_list sub_empty (bd (snd c) ++ [fst c])).
Definition inverse op (c : cell) : cell := (des_at op c, arr (base c) (to c) (from c)).
Definition linv := inverse left_inverse.
Definition rinv := inverse right_inverse.
(* λ : c⁻ˡ ; c ⇛ 1 and ρ : c ; c⁻ʳ ⇛ 1 *)
Definition lcancel (c : cell) : cell :=
  let whole := cc (dim K (base c)) (linv c) c in
  (des_at left_cancel c, arr (snd whole) (fst whole) (fst (ident (to c, base c)))).
Definition rcancel (c : cell) : cell :=
  let whole := cc (dim K (base c)) c (rinv c) in
  (des_at right_cancel c, arr (snd whole) (fst whole) (fst (ident (from c, base c)))).

(* Rebracketing. A tree over a chain of m arrows, whose leaves are the arrows
   (counted from 0) and identities (at a vtx). *)
Inductive tree := leaf (i : nat) | unit_at (v : nat) | node (l r : tree).
Fixpoint read (edge : nat -> cell) (object : nat -> Tm K) t : cell :=
  match t with
  | leaf i => edge i
  | unit_at v => ident (object v, star)
  | node l r => cc 0 (read edge object l) (read edge object r)
  end.
Definition generic := read
  (fun i => (var (2 * i + 2), arr star (var (vtx i)) (var (vtx (S i))))) (fun v => var (vtx v)).
Definition rebracket (cells : list cell) (s t : tree) : cell :=
  let nothing : cell := (var 0, star) in
  let edge i := nth i cells nothing in
  let object v := match v with 0 => from (edge 0) | S i => to (edge i) end in
  let args := of_list sub_empty (object 0 :: flat_map (fun c => [to c; fst c]) cells) in
  (coh (chain (length cells)) (arr (snd (generic s)) (fst (generic s)) (fst (generic t))) args,
   arr (snd (read edge object s)) (fst (read edge object s)) (fst (read edge object t))).

(* Vertical composite of a list of 2-cells *)
Fixpoint pasted (c : cell) (rest : list cell) : cell :=
  match rest with [] => c | d :: more => pasted (cc 1 c d) more end.

Local Notation "a # b" := (node a b) (at level 40, left associativity).

(* Dimension 1. A⁻ A⁺ B⁻ B⁺ = 0 1 2 3, e_a : A⁻ → B⁻ and e_b : A⁺ → B⁺ inv. *)
Definition square : Ctx K :=
  extend (extend (extend (extend (extend (extend empty star) star) star) star)
    (arr star (var 0) (var 2))) (arr star (var 1) (var 3)).
Definition square_marks : marks := [(4, inv); (5, inv)].
Definition ea : cell := (var 4, arr star (var 0) (var 2)).
Definition eb : cell := (var 5, arr star (var 1) (var 3)).

Definition lid1 (F : cell) : cell := cc 0 (cc 0 (rinv ea) F) eb.
(* F ; e_b ⇛ e_a ; F′ *)
Definition lid1_filler (F : cell) : cell :=
  pasted (rebracket [F; eb] (leaf 0 # leaf 1) (unit_at 0 # (leaf 0 # leaf 1)))
    [cc 0 (linv (rcancel ea)) (cc 0 F eb);
     rebracket [ea; rinv ea; F; eb] ((leaf 0 # leaf 1) # (leaf 2 # leaf 3))
       (leaf 0 # ((leaf 1 # leaf 2) # leaf 3))].

Definition colid1 (F' : cell) : cell := cc 0 (cc 0 ea F') (linv eb).
Definition colid1_filler (F' : cell) : cell :=
  pasted (rebracket [ea; F'; linv eb; eb] (((leaf 0 # leaf 1) # leaf 2) # leaf 3)
      ((leaf 0 # leaf 1) # (leaf 2 # leaf 3)))
    [cc 0 (cc 0 ea F') (lcancel eb);
     rebracket [ea; F'] ((leaf 0 # leaf 1) # unit_at 2) (leaf 0 # leaf 1)].

(* The boundary for dimension 2. A⁻ A⁺ : A-side arrows 6 7, B⁻ B⁺ : B-side
   arrows 8 9, and the inv cells e⁻ e⁺ : A ; e_b ⇛ e_a ; B at 10 and 11. *)
Definition over (l : nat) (a b : nat) : cell := (var l, arr star (var a) (var b)).
Definition front := over 6 0 1. Definition back := over 7 0 1.
Definition front' := over 8 2 3. Definition back' := over 9 2 3.
Definition side (l : nat) (a b : cell) : cell :=
  let s := cc 0 a eb in (var l, arr (snd s) (fst s) (fst (cc 0 ea b))).
Definition boundary : Ctx K :=
  let G := extend (extend (extend (extend square (snd front)) (snd back)) (snd front')) (snd back') in
  extend (extend G (snd (side 10 front front'))) (snd (side 11 back back')).
Definition boundary_marks : marks := (10, inv) :: (11, inv) :: square_marks.

(* The theorems. Each lid is over the generic context of its own data. *)
Local Notation typed := (kernel_typed no_definitions).
Definition inverted ms G t := jinv (judge_term no_definitions ms G t).
(* The evaluation runs once, when Qed checks the cast. *)
Ltac checked := split; [apply (infer_term_sound 1)|];
  match goal with |- _ = ?b => vm_cast_no_check (@eq_refl _ b) end.

Definition arrow : Ctx K := extend (extend (extend empty star) star) (arr star (var 0) (var 1)).
Definition u : cell := (var 2, arr star (var 0) (var 1)).

Definition F1 : cell := over 6 0 1.
Definition over_front : Ctx K := extend square (snd F1).
Theorem lid1_typed :
  typed square_marks over_front (fst (lid1 F1)) (arr star (var 2) (var 3)) *
  (inverted ((6, inv) :: square_marks) over_front (fst (lid1 F1)) = true).
Proof. checked. Qed.
Theorem lid1_filler_typed :
  typed square_marks over_front (fst (lid1_filler F1))
    (arr (arr star (var 0) (var 3)) (fst (cc 0 F1 eb)) (fst (cc 0 ea (lid1 F1)))) *
  (inverted square_marks over_front (fst (lid1_filler F1)) = true).
Proof. checked. Qed.

(* The converse: from B⁻ → B⁺ to A⁻ → A⁺ *)
Definition F1' : cell := over 6 2 3.
Definition over_back : Ctx K := extend square (snd F1').
Theorem colid1_typed :
  typed square_marks over_back (fst (colid1 F1')) (arr star (var 0) (var 1)) *
  (inverted ((6, inv) :: square_marks) over_back (fst (colid1 F1')) = true).
Proof. checked. Qed.
Theorem colid1_filler_typed :
  typed square_marks over_back (fst (colid1_filler F1'))
    (arr (arr star (var 0) (var 3)) (fst (cc 0 (colid1 F1') eb)) (fst (cc 0 ea F1'))) *
  (inverted square_marks over_back (fst (colid1_filler F1')) = true).
Proof. checked. Qed.

Definition F2 : cell := (var 12, arr (arr star (var 0) (var 1)) (var 6) (var 7)).
Definition over_boundary : Ctx K := extend boundary (snd F2).
(* The marks of the cylinder are needed. *)
Example lid1_needs_marks :
  refuted_term 1 no_definitions [] over_front (fst (lid1 F1)) (arr star (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
