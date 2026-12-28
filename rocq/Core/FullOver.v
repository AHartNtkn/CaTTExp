(* "Full over a base" (spec/kernel-summary.md §8), the part shared by the full image
   Img(g) := μ(X full over L; j : G → X over g) and the universes over ⋆
   (on the branch of "Check the researchers' universe formalization", Design/OverSort.v, not on
   main yet), over any heads:
     (1) the arrow object A(X) := ∀(W; s, t : W → X; r : s → t), entries in this order; it is the
         repo's [⟦D¹⟧, X] at the side ◁, the same object as C₁X of Core/CarrierData.v (`cot`), and
         the source of e and of c;
     (2) X ↓ X over a base map p : X → B, the last structure ∀(W; a, b : W → X; γ : a ; p → b ; p);
     (3) c : A(X) → X ↓ X, the lift at (s, t, r ▹ p), which sends an arrow of X to its image;
     (4) the two forms of "full": the inverse of a map c : A → H ([full_inverse], the form of the
         universe branch, with H its own X ↓ X over ⋆), and the sheet's first entry d : a → b over γ
         with its cell ([d_entry], [d_over]).
   The sheet's second entry e : d(r ▹ p) ≡ r over 1 and its cell are not here yet, nor the
   statement that the two forms agree (notes/structures-over-a-base.md §2 has it on paper).
   (2) is not shared with ⋆: over ⋆ the base is the family El, so a ; El is a pullback.
   Checked in the kernel's table in Core/FullOverExamples.v. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.StructureNames Core.Structures Core.Desc.
Import ListNotations.

Section FullOver.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Abbreviation Tm := (Tm K). Local Abbreviation Ty := (Ty K).
Local Abbreviation v := (@var K).
Definition cx_ (As : list Ty) : Ctx K := fold_left extend As empty.

(* (1) 0 X, 1 W, 2 s, 3 t, 4 r : s → t *)
Definition arrow_sig : Ctx K := cx_ [star; star; arr star (v 1) (v 0); arr star (v 1) (v 0); arr (arr star (v 1) (v 0)) (v 2) (v 3)].
Definition arrow_head k i (X : Tm) : Tm := at_head st k false 1 i (d_ctx arrow_sig [] d_nil) (subs [X]).
Definition arrows (X : Tm) : Tm := arrow_head s_form 1 X.
Definition a_src (X : Tm) : Tm := arrow_head s_gen 2 X.
Definition a_tgt (X : Tm) : Tm := arrow_head s_gen 3 X.
Definition a_cell (X : Tm) : Tm := arrow_head s_gen 4 X.

(* (2) 0 X, 1 B, 2 p : X → B, 3 W, 4 a, 5 b, 6 γ : a ; p → b ; p *)
Definition over_sig : Ctx K := cx_ [star; star; arr star (v 0) (v 1); star; arr star (v 3) (v 0); arr star (v 3) (v 0);
  arr (arr star (v 3) (v 1)) (comp (v 3) (v 0) (v 4) (v 1) (v 2)) (comp (v 3) (v 0) (v 5) (v 1) (v 2))].
Definition over_head k i (X B p : Tm) (rest : list Tm) : Tm := at_head st k false 3 i (d_ctx over_sig [] d_nil) (subs ([X; B; p] ++ rest)).
Definition comma_over (X B p : Tm) : Tm := over_head s_form 3 X B p [].
Definition co_a (X B p : Tm) : Tm := over_head s_gen 4 X B p [].
Definition co_b (X B p : Tm) : Tm := over_head s_gen 5 X B p [].
Definition co_cell (X B p : Tm) : Tm := over_head s_gen 6 X B p [].

(* (3) r ▹ p, and c : A(X) → X ↓ X *)
Definition image_cell (X B p : Tm) : Tm := whisk_at cell false [true] [arrows X; X; B; p] [(a_src X, a_tgt X)] (a_cell X).
Definition to_comma (X B p : Tm) : Tm := over_head s_lift 3 X B p [arrows X; a_src X; a_tgt X; image_cell X B p].

(* (4) the inverse of c : A → H, as two entries at levels n, n + 1 (Core/Desc.v) *)
Definition full_inverse (A H c : Tm) (n : nat) : list Ty := [inverse1 A H; inverse2 cell A H c (v n)].
(* the sheet's d : a → b over γ, for X, p, B, and its cell d ▹ p ≡ γ when d is the variable n *)
Definition d_entry (X B p : Tm) : Ty := arr (arr star (comma_over X B p) X) (co_a X B p) (co_b X B p).
Definition d_over (X B p : Tm) (n : nat) : Ty :=
  let H := comma_over X B p in
  eqv (arr (arr star H B) (comp H X (co_a X B p) B p) (comp H X (co_b X B p) B p))
      (whisk_at cell false [true] [H; X; B; p] [(co_a X B p, co_b X B p)] (v n)) (co_cell X B p).
End FullOver.
