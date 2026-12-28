(* "Full over a base" (spec/kernel-summary.md §8), the part shared by the full image
   Img(g) := μ(X full over L; j : G → X over g) and the universes over ⋆
   (on the branch of "Check the researchers' universe formalization", Design/OverSort.v, not on
   main yet), over any heads:
     (1) the arrow object A(X) := ∀(W; s, t : W → X; r : s → t), entries in this order; it is the
         repo's [⟦D¹⟧, X] at the side ◁, the same object as C₁X of Core/CarrierData.v (`cot`), and
         the source of c;
     (2) X ↓ X over a base map p : X → B, the last structure ∀(W; a, b : W → X; γ : a ; p → b ; p);
     (3) c : A(X) → X ↓ X, the lift at (s, t, r ▹ p), which sends an arrow of X to its image;
     (4) the two forms of "full": the inverse of a map c : A → H ([full_inverse], the form of the
         universe branch, with H its own X ↓ X over ⋆), and the sheet's first entry d : a → b over γ
         with its cell ([d_entry], [d_over]).
     (5) the sheet's second entry e : h ◃ d ≡ r over κ, with source E, and its cell o_e.
   The statement that the forms agree is not here (notes/structures-over-a-base.md §2 has it on
   paper).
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
(* (5) the sheet's second entry e : h ◃ d ≡ r over κ (notes/structures-over-a-base.md §2), whose
   source is E := ∀(W; h : W → X ↓ X; r : h ; a → h ; b; κ : h ◃ g ≡ r ▹ p). The ends of h ◃ g
   are h ; (a ; p) and those of r ▹ p are (h ; a) ; p, so κ compares r ▹ p with h ◃ g moved
   along the two associativity cells. E has the parameters X, B, p only: X ↓ X is a former
   inside it, since a former's arguments are leaves and a, b, γ are not. *)
(* (u ; v) ; k ≡ u ; (v ; k): 0 x, 1 y, 2 z, 3 w, 4 u, 5 v, 6 k *)
Definition assoc_ctx : Ctx K := cx_ [star; star; star; star; arr star (v 0) (v 1); arr star (v 1) (v 2); arr star (v 2) (v 3)].
Definition assoc_ty : Ty :=
  eqv (arr star (v 0) (v 3)) (comp (v 0) (v 2) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 3) (v 6)) (comp (v 0) (v 1) (v 4) (v 3) (comp (v 1) (v 2) (v 5) (v 3) (v 6))).
Definition assoc (x y z w u u' k : Tm) : Tm := coh_ cell assoc_ctx assoc_ty (subs [x; y; z; w; u; u'; k]).
(* ρ : f' → g' moved along α : f ≡ f' and β : g ≡ g' to f → g: 0 x, 1 y, 2 f', 3 f, 4 α, 5 g', 6 ρ, 7 g, 8 β *)
Definition move_ctx : Ctx K := cx_ [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); eqv (arr star (v 0) (v 1)) (v 3) (v 2);
  arr star (v 0) (v 1); arr (arr star (v 0) (v 1)) (v 2) (v 5); arr star (v 0) (v 1); eqv (arr star (v 0) (v 1)) (v 7) (v 5)].
Definition move (x y f' f al g' rho g be : Tm) : Tm := coh_ cell move_ctx (arr (arr star (v 0) (v 1)) (v 3) (v 7)) (subs [x; y; f'; f; al; g'; rho; g; be]).
(* h ◃ c and c ▹ p, for a cell c : u → w *)
Definition lwhisk (W H h Y u w c : Tm) : Tm := whisk_at cell true [true] [W; H; h; Y] [(u, w)] c.
Definition rwhisk (S X B p u w c : Tm) : Tm := whisk_at cell false [true] [S; X; B; p] [(u, w)] c.
(* h ◃ g, for g : a ; p → b ; p, moved to the ends (h ; a) ; p and (h ; b) ; p *)
Definition moved_whisker (W H X B h a b p g : Tm) : Tm :=
  move W B (comp W H h B (comp H X a B p)) (comp W X (comp W H h X a) B p) (assoc W H X B h a p)
       (comp W H h B (comp H X b B p)) (lwhisk W H h B (comp H X a B p) (comp H X b B p) g) (comp W X (comp W H h X b) B p) (assoc W H X B h b p).
(* E: 0 X, 1 B, 2 p : X → B, 3 W, 4 h : W → X ↓ X, 5 r : h ; a → h ; b, 6 κ *)
Definition every_sig : Ctx K :=
  let H := comma_over (v 0) (v 1) (v 2) in let a := co_a (v 0) (v 1) (v 2) in let b := co_b (v 0) (v 1) (v 2) in
  let ha := comp (v 3) H (v 4) (v 0) a in let hb := comp (v 3) H (v 4) (v 0) b in
  cx_ [star; star; arr star (v 0) (v 1); star; arr star (v 3) H; arr (arr star (v 3) (v 0)) ha hb;
       eqv (arr (arr star (v 3) (v 1)) (comp (v 3) (v 0) ha (v 1) (v 2)) (comp (v 3) (v 0) hb (v 1) (v 2)))
           (moved_whisker (v 3) H (v 0) (v 1) (v 4) a b (v 2) (co_cell (v 0) (v 1) (v 2))) (rwhisk (v 3) (v 0) (v 1) (v 2) ha hb (v 5))].
Definition every_head k i (X B p : Tm) : Tm := at_head st k false 3 i (d_ctx every_sig [] d_nil) (subs [X; B; p]).
Definition every_over (X B p : Tm) : Tm := every_head s_form 3 X B p.
Definition ev_h (X B p : Tm) : Tm := every_head s_gen 4 X B p.
Definition ev_r (X B p : Tm) : Tm := every_head s_gen 5 X B p.
Definition ev_k (X B p : Tm) : Tm := every_head s_gen 6 X B p.
(* e : h ◃ d ≡ r, when d is the variable n *)
Definition e_entry (X B p : Tm) (n : nat) : Ty :=
  let E := every_over X B p in let H := comma_over X B p in let h := ev_h X B p in
  eqv (arr (arr star E X) (comp E H h X (co_a X B p)) (comp E H h X (co_b X B p))) (lwhisk E H h X (co_a X B p) (co_b X B p) (v n)) (ev_r X B p).
(* (h ◃ d) ▹ p ≡ h ◃ g moved, from o : d ▹ p ≡ g, a coherence that contracts o:
   0 W, 1 H, 2 X, 3 B, 4 h, 5 a, 6 b, 7 p, 8 d : a → b, 9 g, 10 o *)
Definition push_ctx : Ctx K :=
  let ap := comp (v 1) (v 2) (v 5) (v 3) (v 7) in let bp := comp (v 1) (v 2) (v 6) (v 3) (v 7) in
  cx_ [star; star; star; star; arr star (v 0) (v 1); arr star (v 1) (v 2); arr star (v 1) (v 2); arr star (v 2) (v 3);
       arr (arr star (v 1) (v 2)) (v 5) (v 6); arr (arr star (v 1) (v 3)) ap bp;
       eqv (arr (arr star (v 1) (v 3)) ap bp) (rwhisk (v 1) (v 2) (v 3) (v 7) (v 5) (v 6) (v 8)) (v 9)].
Definition push_ty : Ty :=
  let ha := comp (v 0) (v 1) (v 4) (v 2) (v 5) in let hb := comp (v 0) (v 1) (v 4) (v 2) (v 6) in
  eqv (arr (arr star (v 0) (v 3)) (comp (v 0) (v 2) ha (v 3) (v 7)) (comp (v 0) (v 2) hb (v 3) (v 7)))
      (rwhisk (v 0) (v 2) (v 3) (v 7) ha hb (lwhisk (v 0) (v 1) (v 4) (v 2) (v 5) (v 6) (v 8)))
      (moved_whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9)).
(* α ; β for α : u ≡ w, β : w ≡ z, cells f → g: 0 x, 1 y, 2 f, 3 g, 4 u, 5 w, 6 z, 7 α, 8 β *)
Definition vcomp_ctx : Ctx K := let C := arr (arr star (v 0) (v 1)) (v 2) (v 3) in
  cx_ [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); C; C; C; eqv C (v 4) (v 5); eqv C (v 5) (v 6)].
Definition vcomp (x y f g u w z al be : Tm) : Tm :=
  coh_ cell vcomp_ctx (eqv (arr (arr star (v 0) (v 1)) (v 2) (v 3)) (v 4) (v 6)) (subs [x; y; f; g; u; w; z; al; be]).
(* o_e : e ▹ p ≡ (push at o_d) ; κ, when d, o_d, e are the variables n, n + 1, n + 2 *)
Definition e_over (X B p : Tm) (n : nat) : Ty :=
  let E := every_over X B p in let H := comma_over X B p in let h := ev_h X B p in
  let a := co_a X B p in let b := co_b X B p in
  let ha := comp E H h X a in let hb := comp E H h X b in
  let hd := lwhisk E H h X a b (v n) in let r := ev_r X B p in
  let hdp := rwhisk E X B p ha hb hd in let rp := rwhisk E X B p ha hb r in
  let La := comp E X ha B p in let Lb := comp E X hb B p in
  let mg := moved_whisker E H X B h a b p (co_cell X B p) in
  eqv (eqv (arr (arr star E B) La Lb) hdp rp)
      (whisk_at cell false [true; false] [E; X; B; p] [(ha, hb); (hd, r)] (v (S (S n))))
      (vcomp E B La Lb hdp mg rp (coh_ cell push_ctx push_ty (subs [E; H; X; B; h; a; b; p; v n; co_cell X B p; v (S n)])) (ev_k X B p)).
End FullOver.
