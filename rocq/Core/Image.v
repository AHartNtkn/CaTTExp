(* The full image Img(g) := μ(X full over L; j : G → X over g), for g : G → L
   (spec/kernel-summary.md §8, notes/structures-over-a-base.md §2), over any heads, as a first
   structure with the parameters G, L, g. Its entries, from Core/FullOver.v:
     3 X, 4 p : X → L, 5 j : G → X, 6 o_j : j ; p ≡ g,
     7 d : a → b on X ↓ X, 8 o_d : d ▹ p ≡ γ, 9 e : h ◃ d ≡ r on E, 10 o_e : e ▹ p ≡ push ; κ.
   Checked in the kernel's table in Core/ImageExamples.v. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.StructureNames Core.Structures Core.FullOver.
Import ListNotations.

Section Image.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Abbreviation Tm := (Tm K).
Local Abbreviation v := (@var K).

Definition image_sig : Ctx K :=
  cx_ [star; star; arr star (v 0) (v 1); star; arr star (v 3) (v 1); arr star (v 0) (v 3);
       eqv (arr star (v 0) (v 1)) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (v 2);
       d_entry st (v 3) (v 1) (v 4); d_over st cell (v 3) (v 1) (v 4) 7;
       e_entry st cell (v 3) (v 1) (v 4) 7; e_over st cell (v 3) (v 1) (v 4) 7].
Definition image_head k i (G L g : Tm) (rest : list Tm) : Tm := at_head st k true 3 i (d_ctx image_sig [] d_nil) (subs ([G; L; g] ++ rest)).
(* Img(g), its generators, and the lift into a structure (Y, q, …) of the same signature *)
Definition Img (G L g : Tm) : Tm := image_head s_form 3 G L g [].
Definition img_gen (i : nat) (G L g : Tm) : Tm := image_head s_gen i G L g [].
Definition img_p := img_gen 4. Definition img_j := img_gen 5. Definition img_oj := img_gen 6.
Definition img_d := img_gen 7. Definition img_od := img_gen 8. Definition img_e := img_gen 9. Definition img_oe := img_gen 10.
Definition img_lift (G L g : Tm) (rest : list Tm) : Tm := image_head s_lift 3 G L g rest.
End Image.
