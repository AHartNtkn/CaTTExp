From Stdlib Require Import Lists.List Bool.Bool PArith.BinPos.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks Kernel.Names Kernel.Marks Kernel.Registry
  Kernel.Library Naturality.Glue Naturality.Cylinder Naturality.Lid Naturality.Triangle Naturality.LidTwo
  Naturality.TopFiller Naturality.Named.
Import ListNotations.

(* Lemma F for 3-cells (notes/mark-schemes.md §9.6, m = 3): the lid of a 3-cell
   along an inv cylinder over the boundary of the 3-disc, and its inv filler.
   It follows the uniform recursion of §9.6 from level 2 to level 3.

   Throughout, L = u ∗ –, for an arrow u with its adjoint data (LidTwo.v).
   At level 2, P H = [pulled] H : b ⇛ d for H : L b ⇛ L d, with ψ_H : L P H ⇛ H
   ([psi_with]) and ω_B : P L B ⇛ B ([omega]). Both are natural ([Psi_nat],
   [Omega_nat]): these are the actions of the two composites on a 3-cell.
   - [corrected]: ω′_B = ω_{PLB}⁻ · P ψ_{LB} · ω_B, with L ω′_B ⇛ ψ_{LB}
     ([Omega_triangle]).
   - Level 3: P′ 𝒢 = ω′_B⁻ · P 𝒢 · ω′_{B′} ([pulled3]), with L P′ 𝒢 ⇛ 𝒢 ([Psi3]).
   - The lid: the lid for 2-cells, suspended, gives 𝒢 : L B ⇛ L B′, and F′ = P′ 𝒢.

   The definitions are in [table3]. This file states them; the entries are
   checked in LidThreeCheck*.v. *)
Local Notation K := kernel_name.
Local Notation "a ∗ b" := (cc 0 a b) (at level 40, left associativity).
Local Notation rb := rebracket.

(* The generic adjoint: x y u v ρ c t at 0 to 6, with u, ρ, c and t inv *)
Definition gx : cell := V 0 star.
Definition gy : cell := V 1 star.
Definition gu : cell := V 2 (arr star (var 0) (var 1)).
Definition gv : cell := V 3 (arr star (var 1) (var 0)).
Definition grho : cell := V 4 (between (gu ∗ gv) (ident gx)).
Definition gc : cell := V 5 (between (gv ∗ gu) (ident gy)).
Definition gt : cell := V 6 (between (gu ∗ gc) (triangle_target gu gv grho)).
Definition ga : adjoint :=
  {| arrow_of := gu; back_of := gv; rho_of := grho; c_of := gc; triangle_of := gt |}.
Definition adjoint_ctx : list cell := [gx; gy; gu; gv; grho; gc; gt].
Definition adjoint_marks : marks := marked [2; 4; 5; 6].
Definition adjoint_args (a : adjoint) : list (Tm K) :=
  [from (arrow_of a); to (arrow_of a); fst (arrow_of a); fst (back_of a); fst (rho_of a); fst (c_of a);
   fst (triangle_of a)].
(* then z and b d : y → z at 7 to 9, and at 10 11 12 two 2-cells and a 3-cell *)
Definition gb : cell := V 8 (arr star (var 1) (var 7)).
Definition gd : cell := V 9 (arr star (var 1) (var 7)).
Definition gH i : cell := V i (between (gu ∗ gb) (gu ∗ gd)).
Definition gB i : cell := V i (between gb gd).
Definition hom_ctx : list cell := adjoint_ctx ++ [V 7 star; gb; gd].
Definition hom_args a (b d : cell) : list (Tm K) := adjoint_args a ++ [to b; fst b; fst d].
Definition moved_args a (b d H H' G : cell) : list (Tm K) := hom_args a b d ++ [fst H; fst H'; fst G].
Definition top_sel := only 11 [10].

(* ψ, with [absorb] as a definition, and its action on a 3-cell *)
Definition absorb_body : cell := result (absorb ga gb).
Definition absorbed (a : adjoint) (b : cell) : cell := use 1 absorb_body (adjoint_args a ++ [to b; fst b]).
Definition psi_steps a (b d H : cell) : list cell := snd (psi_with a (absorbed a) b d H).
Definition psi3cell a b d H : cell := composite3 (psi_steps a b d H).
Definition psi_nat_body : cell := action top_sel (psi_steps ga gb gd (gH 10)) (psi_steps ga gb gd (gH 11)).
(* ψ_H · 𝒢 ⇛ L P 𝒢 · ψ_H′ for 𝒢 : H ⇛ H′ *)
Definition Psi_nat a b d H H' G : cell := use 4 psi_nat_body (moved_args a b d H H' G).

(* P on 3-cells *)
Definition pulled_body : cell := act top_sel (pulled ga gb gd (gH 10)).
Definition pulled_on a b d H H' G : cell := inst pulled_body (moved_args a b d H H' G).

(* ω : P L B ⇛ B, by interchange of c with B and a cancellation *)
Definition omega_steps (a : adjoint) (b d B : cell) : list cell :=
  let u := arrow_of a in let v := back_of a in let c := c_of a in
  snd (start (enter a b ++ [v ∗ (u ∗ B)] ++ leave a d)
  |> apply_at 2 3 (by_coh [plain v; plain u; face B]
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0] left3 right3; fst e 0 0 ∗ (fst e 1 0 ∗ snd e 2 0);
                  rb [fst e 0 0; fst e 1 0; fst e 2 1] right3 left3])
       (fun e => [(fst e 0 0 ∗ fst e 1 0) ∗ snd e 2 0]))
  |> apply_at 2 2 (by_coh [face c; face B]
       (fun e => [fst e 0 0 ∗ snd e 1 0; snd e 0 0 ∗ fst e 1 1])
       (fun e => [snd e 0 0 ∗ fst e 1 0; fst e 0 1 ∗ snd e 1 0]))
  |> apply_at 1 2 (by_coh [stack [linv c; c]; plain b]
       (fun e => [snd e 0 0 ∗ fst e 1 0; snd e 0 1 ∗ fst e 1 0])
       (fun e => [cc 1 (snd e 0 0) (snd e 0 1) ∗ fst e 1 0]))
  |> apply_at 1 1 (lcancel c ∗ b, [ident (ident (to u, star)) ∗ b])
  |> apply_at 2 2 (by_coh [face B]
       (fun e => [ident (from (fst e 0 0), star) ∗ snd e 0 0; lunit (fst e 0 1)])
       (fun e => [lunit (fst e 0 0); snd e 0 0]))
  |> apply_at 0 3 (by_coh [plain b]
       (fun e => let f := fst e 0 0 in
          [rb [f] (leaf 0) (node (unit_at 0) (leaf 0)); ident (ident (from f, star)) ∗ f; lunit f])
       (fun e => [ident (fst e 0 0)]))
  |> apply_at 0 2 (skip_unit B)).
Definition omega a b d B : cell := composite3 (omega_steps a b d B).
Definition omega_nat_body : cell := action top_sel (omega_steps ga gb gd (gB 10)) (omega_steps ga gb gd (gB 11)).
(* ω_B · 𝒳 ⇛ P L 𝒳 · ω_B′ for 𝒳 : B ⇛ B′ *)
Definition Omega_nat a b d B B' X : cell := use 6 omega_nat_body (moved_args a b d B B' X).

(* Rewriting of vertical composites of 3-cells, by 4-cells. The formal part of
   the recursion is done over variables, in three definitions. *)
Definition at3 := rewrite_at (K:=K) 2.
Definition begin (cs : list cell) : list cell * list cell := (cs, []).
Definition finish (s : list cell * list cell) : cell := along 3 (snd s).
Definition nth_cell (cs : list cell) i := nth i cs nothing.
Definition coh3 (cs : list cell) (S T : list cell -> list cell) : cell * list cell :=
  (stack_coh 2 cs (fun l => along 2 (S l)) (fun l => along 2 (T l)), T cs).
Definition ident_to (f : cell) := ident (to f, base f).
Definition ident_from (f : cell) := ident (from f, base f).
Definition three i a b : cell := V i (between (two a) (two b)).

(* f g : a ⇛ b, e : b ⇛ c inv, and n : f · e ⇛ g · e give f ⇛ g *)
Definition cancel_core (f g e n : cell) : cell := finish (
  let s := at3 0 1 (coh3 [f] (fun l => l) (fun l => l ++ [ident_to (nth_cell l 0)])) (begin [f]) in
  let s := at3 1 1 (linv (rcancel e), [e; rinv e]) s in
  let s := at3 0 2 (n, [g; e]) s in
  let s := at3 1 2 (rcancel e, [ident_from e]) s in
  at3 0 2 (coh3 [g] (fun l => l ++ [ident_to (nth_cell l 0)]) (fun l => l)) s).
Definition cancel_data :=
  let f := three 7 4 5 in let g := three 8 4 5 in let e := three 9 5 6 in
  let n := V 10 (between (cc 2 f e) (cc 2 g e)) in
  (disc2 ++ [two 4; two 5; two 6; f; g; e; n], cancel_core f g e n).
Definition cancel_right (f g e n : cell) : cell :=
  use 7 (snd cancel_data) (bd (base f) ++ [from f; to f; to e; fst f; fst g; fst e; fst n]).

(* L distributes over composites of 3-cells: coherences over u and a stack.
   x y u z b d at 0 to 5, and the stack from 6 *)
Definition under : list cell :=
  [gx; gy; gu; V 3 star; V 4 (arr star (var 1) (var 3)); V 5 (arr star (var 1) (var 3))].
Definition under2 i : cell := V i (arr (arr star (var 1) (var 3)) (var 4) (var 5)).
Definition under3 i a b : cell := V i (between (under2 a) (under2 b)).
Fixpoint tower (source next n : nat) : list cell :=
  match n with
  | 0 => []
  | S m => under2 next :: under3 (S next) source next :: tower next (S (S next)) m
  end.
Definition whiskered (u : cell) (cs : list cell) (S T : cell -> list cell -> list cell) : cell * list cell :=
  let G := under ++ under2 6 :: tower 6 7 (length cs) in
  let vars := map (fun i => nth_cell G (2 * i + 8)) (seq 0 (length cs)) in
  let S' u l := along 2 (S u l) in let T' u l := along 2 (T u l) in
  let first := nth_cell cs 0 in
  (coherence (ctx_of G)
     (bd (snd u) ++ fst u :: tl (bd (base first)) ++ from first :: flat_map (fun c => [to c; fst c]) cs)
     (S' gu vars) (T' gu vars) (S' u cs) (T' u cs), T u cs).
Definition spread u cs := whiskered u cs (fun u l => [u ∗ along 2 l]) (fun u l => map (cc 0 u) l).
Definition gather u cs := whiskered u cs (fun u l => map (cc 0 u) l) (fun u l => [u ∗ along 2 l]).
(* [L 1_p; θ] ⇛ [θ] *)
Definition drop_ident (u p theta : cell) (s : list cell * list cell) : list cell * list cell :=
  let S u p := u ∗ ident p in let T u p := ident (u ∗ p) in
  let one := coherence (ctx_of (under ++ [under2 6]))
    (bd (snd u) ++ fst u :: tl (bd (snd p)) ++ [fst p]) (S gu (under2 6)) (T gu (under2 6)) (S u p) (T u p) in
  at3 0 2 (coh3 [theta] (fun l => ident_from (nth_cell l 0) :: l) (fun l => l)) (at3 0 1 (one, [T u p]) s).

(* The correction. For w₂ k m : q ⇛ p, w : p ⇛ B, ψ₁ : L q ⇛ L p, ψ₂ : L p ⇛ L B,
   n₁ : ψ₁ · ψ₂ ⇛ L k · ψ₂, n₂ : ψ₁ · L w ⇛ L m · ψ₂ and n₃ : w₂ · w ⇛ m · w,
   L (w₂⁻ · k · w) ⇛ ψ₂. *)
Definition corrected (w2 k w : cell) : cell := along 2 [linv w2; k; w].
Definition correction_core (u w2 k w m p1 p2 n1 n2 n3 : cell) : cell := finish (
  let s := at3 0 1 (spread u [linv w2; k; w]) (begin [u ∗ corrected w2 k w]) in
  let s := at3 1 1 (linv (cancel_right p1 (u ∗ k) p2 n1), [p1]) s in
  let s := at3 1 2 (n2, [u ∗ m; p2]) s in
  let s := at3 1 1 (u ∗ linv (cancel_right w2 m w n3), [u ∗ w2]) s in
  let s := at3 0 2 (gather u [linv w2; w2]) s in
  let s := at3 0 1 (u ∗ lcancel w2, [u ∗ ident_to w2]) s in
  drop_ident u (to w2, base w2) p2 s).
Definition correction_data :=
  let L := cc 0 gu in
  let w2 := under3 9 6 7 in let k := under3 10 6 7 in let w := under3 11 7 8 in let m := under3 12 6 7 in
  let p1 := V 13 (between (L (under2 6)) (L (under2 7))) in
  let p2 := V 14 (between (L (under2 7)) (L (under2 8))) in
  let n1 := V 15 (between (cc 2 p1 p2) (cc 2 (L k) p2)) in
  let n2 := V 16 (between (cc 2 p1 (L w)) (cc 2 (L m) p2)) in
  let n3 := V 17 (between (cc 2 w2 w) (cc 2 m w)) in
  (under ++ [under2 6; under2 7; under2 8; w2; k; w; m; p1; p2; n1; n2; n3],
   correction_core gu w2 k w m p1 p2 n1 n2 n3).

(* The next level. For w : p ⇛ B, w′ : p′ ⇛ B′, g : p ⇛ p′, ψ : L p ⇛ L B,
   ψ′ : L p′ ⇛ L B′, 𝒢 : L B ⇛ L B′, t : L w ⇛ ψ, t′ : L w′ ⇛ ψ′ and
   n : ψ · 𝒢 ⇛ L g · ψ′, L (w⁻ · g · w′) ⇛ 𝒢. *)
Definition conjugated (w g w' : cell) : cell := along 2 [linv w; g; w'].
Definition next_core (u w g w' p p' G t t' n : cell) : cell := finish (
  let s := at3 0 1 (spread u [linv w; g; w']) (begin [u ∗ conjugated w g w']) in
  let s := at3 2 1 (t', [p']) s in
  let s := at3 1 2 (linv n, [p; G]) s in
  let s := at3 1 1 (linv t, [u ∗ w]) s in
  let s := at3 0 2 (gather u [linv w; w]) s in
  let s := at3 0 1 (u ∗ lcancel w, [u ∗ ident_to w]) s in
  drop_ident u (to w, base w) G s).
Definition next_data :=
  let L := cc 0 gu in
  let w := under3 10 6 7 in let w' := under3 11 8 9 in let g := under3 12 6 8 in
  let p := V 13 (between (L (under2 6)) (L (under2 7))) in
  let p' := V 14 (between (L (under2 8)) (L (under2 9))) in
  let G := V 15 (between (L (under2 7)) (L (under2 9))) in
  let t := V 16 (between (L w) p) in let t' := V 17 (between (L w') p') in
  let n := V 18 (between (cc 2 p G) (cc 2 (L g) p')) in
  (under ++ [under2 6; under2 7; under2 8; under2 9; w; w'; g; p; p'; G; t; t'; n],
   next_core gu w g w' p p' G t t' n).

(* Level 3 *)
Section Level.
Context (a : adjoint) (b d : cell).
Let u := arrow_of a.
Let under_args : list (Tm K) := [from u; to u; fst u; to b; fst b; fst d].
Let PL (B : cell) : cell := pulled a b d (u ∗ B).
Definition omega' (B : cell) : cell :=
  corrected (omega a b d (PL B)) (pulled_on a b d (u ∗ PL B) (u ∗ B) (psi3cell a b d (u ∗ B))) (omega a b d B).
Definition omega_triangle (B : cell) : cell :=
  let p := PL B in let w := omega a b d B in let psi := psi3cell a b d (u ∗ B) in
  let P := pulled_on a b d (u ∗ p) (u ∗ B) in let N := Psi_nat a b d (u ∗ p) (u ∗ B) in
  use 8 (snd correction_data) (under_args ++
    [fst (PL p); fst p; fst B; fst (omega a b d p); fst (P psi); fst w; fst (P (u ∗ w));
     fst (psi3cell a b d (u ∗ p)); fst psi; fst (N psi); fst (N (u ∗ w)); fst (Omega_nat a b d p B w)]).
End Level.
Definition triangle_body : cell := omega_triangle ga gb gd (gB 10).
Definition Omega_triangle a (b d B : cell) : cell := use 10 triangle_body (hom_args a b d ++ [fst B]).

Definition pulled3 a b d (B B' G : cell) : cell :=
  let L := cc 0 (arrow_of a) in
  conjugated (omega' a b d B) (pulled_on a b d (L B) (L B') G) (omega' a b d B').
Definition psi3_with a b d (B B' G : cell) : cell :=
  let L := cc 0 (arrow_of a) in let P B := pulled a b d (L B) in
  use 9 (snd next_data) ([from (arrow_of a); to (arrow_of a); fst (arrow_of a); to b; fst b; fst d] ++
    [fst (P B); fst B; fst (P B'); fst B'; fst (omega' a b d B); fst (omega' a b d B');
     fst (pulled_on a b d (L B) (L B') G); fst (psi3cell a b d (L B)); fst (psi3cell a b d (L B')); fst G;
     fst (Omega_triangle a b d B); fst (Omega_triangle a b d B'); fst (Psi_nat a b d (L B) (L B') G)]).
Definition gG : cell := V 12 (between (gu ∗ gB 10) (gu ∗ gB 11)).
Definition psi3_body : cell := psi3_with ga gb gd (gB 10) (gB 11) gG.
(* L P′ 𝒢 ⇛ 𝒢 *)
Definition Psi3 a b d B B' G : cell := use 11 psi3_body (moved_args a b d B B' G).

(* The lid for 2-cells over any adjoint: for F : X₀ ⇛ X₁, e₀ : X₀ ⇛ u ∗ b and
   e₁ : X₁ ⇛ u ∗ d it is b ⇛ d, with a 3-cell e₀ · (u ∗ F′) ⇛ F · e₁. *)
Definition lid2_over a b d (e0 e1 F : cell) : cell := pulled a b d (whole [rinv e0; F; e1]).
Definition filler2_over a b d (e0 e1 F : cell) : cell :=
  let G := [rinv e0; F; e1] in
  result (start [e0; arrow_of a ∗ lid2_over a b d e0 e1 F]
  |> apply_at 1 1 (use 2 (result (psi_with ga (absorbed ga) gb gd (gH 10))) (hom_args a b d ++ [fst (whole G)]), [whole G])
  |> apply_at 1 1 (by_coh [stack G] (fun e => [whole (all_faces 3 e)]) (fun e => all_faces 3 e))
  |> apply_at 0 2 (rcancel e0, [ident (from e0, base e0)])
  |> apply_at 0 2 (skip_unit F)).
Definition two_data :=
  let X0 := V 10 (arr star (var 0) (var 7)) in let X1 := V 11 (arr star (var 0) (var 7)) in
  let e0 := V 12 (between X0 (gu ∗ gb)) in let e1 := V 13 (between X1 (gu ∗ gd)) in
  let F := V 14 (between X0 X1) in
  (hom_ctx ++ [X0; X1; e0; e1; F], (lid2_over ga gb gd e0 e1 F, filler2_over ga gb gd e0 e1 F)).
Definition lid2_body : cell := fst (snd two_data).
Definition filler2_body : cell := snd (snd two_data).

(* The last step. For e₀ : W₀ ⇛ D₀, e₁ : W₁ ⇛ D₁, F : W₀ ⇛ W₁, k g : D₀ ⇛ D₁,
   m : k ⇛ g and n : e₀ · g ⇛ F · e₁, there is F · e₁ ⇛ e₀ · k. *)
Definition last_data :=
  let e0 := three 8 4 6 in let e1 := three 9 5 7 in let F := three 10 4 5 in
  let k := three 11 6 7 in let g := three 12 6 7 in
  let m := V 13 (between k g) in let n := V 14 (between (cc 2 e0 g) (cc 2 F e1)) in
  (disc2 ++ [two 4; two 5; two 6; two 7; e0; e1; F; k; g; m; n],
   linv (finish (at3 0 2 (n, [F; e1]) (at3 1 1 (m, [g]) (begin [e0; k]))))).

(* Dimension 3, over an adjoint at u and, in the hom from x to z, an adjoint at a
   2-cell s : X ⇛ u ∗ b. For F : W₀ ⇛ W₁ and e : W ⇛ s · L B at both ends, the lid
   is B ⇛ B′, and the filler F · e₁ ⇛ e₀ · (s · L F′). *)
Section Three.
Context (a : adjoint) (b d : cell) (h : adjoint) (B B' W0 W1 e0 e1 F : cell).
Let L := cc 0 (arrow_of a).
Let suspended_args : list (Tm K) :=
  [from (arrow_of a); to b] ++ adjoint_args h ++
  [to (L B); fst (L B); fst (L B'); fst W0; fst W1; fst e0; fst e1; fst F].
Let G : cell := inst (susp lid2_body) suspended_args.
Definition lid3_over : cell := pulled3 a b d B B' G.
Definition filler3_over : cell :=
  let s := cc 1 (arrow_of h) in
  use 16 (snd last_data) (bd (base e0) ++
    [fst W0; fst W1; to e0; to e1; fst e0; fst e1; fst F; fst (s (L lid3_over)); fst (s G);
     fst (s (Psi3 a b d B B' G)); fst (use 112 (susp filler2_body) suspended_args)]).
End Three.
(* B B′ at 10 11, X at 12, s at 13, the rest of its adjoint data at 14 to 17, W₀ W₁ e₀ e₁ F at 18 to 22 *)
Definition three_data :=
  let s := V 13 (between (V 12 (arr star (var 0) (var 7))) (gu ∗ gb)) in
  let args := [var 0; var 7; var 12; fst (gu ∗ gb); var 13; var 14; var 15; var 16] in
  let more i := V (i + 11) (subst_ty (susp_ty (snd (nth_cell adjoint_ctx i))) (of_list sub_empty (firstn (i + 2) args))) in
  let h := {| arrow_of := s; back_of := more 3; rho_of := more 4; c_of := more 5; triangle_of := more 6 |} in
  let W i := V i (between (V 12 (arr star (var 0) (var 7))) (gu ∗ gd)) in
  let e i j B := V i (between (W j) (cc 1 s (gu ∗ B))) in
  let e0 := e 20 18 (gB 10) in let e1 := e 21 19 (gB 11) in let F := V 22 (between (W 18) (W 19)) in
  (hom_ctx ++ [gB 10; gB 11; V 12 (arr star (var 0) (var 7)); s; more 3; more 4; more 5; more 6; W 18; W 19; e0; e1; F],
   (lid3_over ga gb gd h (gB 10) (gB 11) (W 18) (W 19) e0 e1 F,
    filler3_over ga gb gd h (gB 10) (gB 11) (W 18) (W 19) e0 e1 F)).
Definition three_marks : marks := adjoint_marks ++ marked [13; 15; 16; 17; 20; 21].
Definition lid3_body : cell := fst (snd three_data).
Definition filler3_body : cell := snd (snd three_data).

(* The adjoint at an inv arrow, with the triangle as a definition *)
Definition tau_body : cell := triangle_of (inv_adjoint gu).
Definition adjoint_at (u : cell) : adjoint :=
  {| arrow_of := u; back_of := rinv u; rho_of := rcancel u; c_of := cancel u;
     triangle_of := use 13 tau_body [from u; to u; fst u] |}.
(* The same for a 2-cell s : f ⇛ g with f g : x → y *)
Definition adjoint_in_hom (s : cell) : adjoint :=
  let a := adjoint_at gu in let args := bd (snd s) ++ [fst s] in
  let at_s c := inst (susp c) args in
  {| arrow_of := s; back_of := at_s (back_of a); rho_of := at_s (rho_of a); c_of := at_s (c_of a);
     triangle_of := at_s (triangle_of a) |}.

(* The table, newest entry first *)
Definition tau_entry := defines 13 [gx; gy; gu] (marked [2]) tau_body.
Definition absorb_entry := defines 1 (adjoint_ctx ++ [V 7 star; gb]) adjoint_marks absorb_body.
Definition psi_entry :=
  defines 2 (hom_ctx ++ [gH 10]) adjoint_marks (result (psi_with ga (absorbed ga) gb gd (gH 10))).
Definition filler2_entry := defines 12 (fst two_data) (adjoint_marks ++ marked [12; 13]) filler2_body.
Definition psi_nat_entry :=
  defines 4 (hom_ctx ++ [gH 10; gH 11; V 12 (between (gH 10) (gH 11))]) adjoint_marks psi_nat_body.
Definition omega_nat_entry :=
  defines 6 (hom_ctx ++ [gB 10; gB 11; V 12 (between (gB 10) (gB 11))]) adjoint_marks omega_nat_body.
Definition cancel_entry := defines 7 (fst cancel_data) (marked [9; 10]) (snd cancel_data).
Definition correction_entry :=
  defines 8 (fst correction_data) (marked [9; 11; 14; 15; 16; 17]) (snd correction_data).
Definition next_entry := defines 9 (fst next_data) (marked [10; 16; 17; 18]) (snd next_data).
Definition triangle_entry := defines 10 (hom_ctx ++ [gB 10]) adjoint_marks triangle_body.
Definition psi3_entry := defines 11 (hom_ctx ++ [gB 10; gB 11; gG]) adjoint_marks psi3_body.
Definition last_entry := defines 16 (fst last_data) (marked [13; 14]) (snd last_data).
Definition lid3_entry := defines 15 (fst three_data) ((22, inv) :: three_marks) lid3_body.
(* The lid needs no mark on F, and is then not claimed to be inv. *)
Definition lid3_plain_entry : entry :=
  (17%positive, Build_request kernel_names (ctx_of (fst three_data)) three_marks (snd lid3_body) no_marks (fst lid3_body)).
Definition filler3_entry := defines 14 (fst three_data) three_marks filler3_body.

Definition table0 := filler2_entry :: psi_entry :: absorb_entry :: tau_entry ::
  last_entry :: next_entry :: correction_entry :: cancel_entry :: row_entries.
Definition table1 := susp_entry filler2_entry :: susp_entry psi_entry :: susp_entry absorb_entry ::
  susp_entry tau_entry :: table0.
Definition table2 := omega_nat_entry :: psi_nat_entry :: table1.
Definition table3 := filler3_entry :: lid3_plain_entry :: lid3_entry :: psi3_entry :: triangle_entry :: table2.

Lemma add_entry e es : check_library es = true -> check_entry es e = true -> check_library (e :: es) = true.
Proof. intros before here. cbn [check_library]. now rewrite before, here. Qed.
(* One evaluation, when Qed checks the cast *)
Ltac by_checker := vm_cast_no_check (@eq_refl bool true).

Lemma table0_checked : check_library table0 = true.
Proof. by_checker. Qed.
