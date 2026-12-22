From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks DesArity DesHeads Kernel.Names
  Kernel.Marks Kernel.Typing Naturality.Glue Naturality.DimOne Naturality.Lid Naturality.Triangle.
Import ListNotations.

(* Lemma F for 2-cells (notes/mark-schemes.md §9.6, m = 2), as terms of the
   kernel with (DES): the lid F′ : B⁻ ⇛ B⁺ of a 2-cell F : A⁻ ⇛ A⁺ along an inv
   cylinder over the boundary, and the inv 3-cell that fills the cylinder.

   The lid is λ′⁻ on B⁻, then u⁻ ; G, then λ′ on B⁺, where
   G = e⁻⁻¹ · (F ; e_b) · e⁺ and u = e_a ([pulled]). [psi] is step 3 of the
   lemma: u ; F′ ≅ G. It uses the triangle cell at both ends ([absorb]) and
   interchange of ρ with G.

   Not here: the converse (F from F′) for 2-cells, and dimension 3 and above.
   The theorems at the end take about a minute to check. *)
Local Notation K := kernel_name.
Local Notation "a ∗ b" := (cc 0 a b) (at level 40, left associativity).
Local Notation rb := rebracket.
Local Notation "! i" := (leaf i) (at level 5, format "! i").

(* What the construction uses of an inv 1-cell u: an arrow v back, inv 2-cells
   ρ : u ; v ⇛ 1 and c : v ; u ⇛ 1, and an inv 3-cell
   t : u ; c ⇛ assoc · (ρ ; u) · units, the triangle. *)
Record adjoint := { arrow_of : cell; back_of : cell; rho_of : cell; c_of : cell; triangle_of : cell }.
Definition inv_adjoint (u : cell) : adjoint :=
  {| arrow_of := u; back_of := rinv u; rho_of := rcancel u; c_of := cancel u; triangle_of := result (tau u) |}.
Definition triangle_target (u v rho : cell) : cell :=
  whole [rb [u; v; u] right3 left3; rho ∗ u; rb [u] (node (unit_at 0) !0) (node !0 (unit_at 1))].

Section Transport.
Context (a : adjoint).
Let u := arrow_of a.
Let v := back_of a.
Let rho := rho_of a.
Let c := c_of a.
Let one_x := ident (from u, star).
Let one_y := ident (to u, star).
Definition right_mid := node !0 (node (node !1 !2) !3).

(* λ′ whiskered back by u is ρ: u ; (λ′ ; b) against ρ ; (u ; b), for b out of the target of u *)
Definition absorb_start (b : cell) : list cell :=
  [rb [u; v; u; b] a4 right_mid; u ∗ (c ∗ b); u ∗ lunit b].
Definition absorb (b : cell) : state :=
  start (absorb_start b)
  |> apply_at 0 1 (by_coh [plain u; plain v; plain u; plain b]
       (fun e => let a i := fst e i 0 in [rb [a 0; a 1; a 2; a 3] a4 right_mid])
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; a 2; a 3] a4 (node (node !0 (node !1 !2)) !3); rb [a 0; a 1 ∗ a 2; a 3] left3 right3]))
  |> apply_at 1 2 (by_coh [plain u; face c; plain b]
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0] left3 right3; fst e 0 0 ∗ (snd e 1 0 ∗ fst e 2 0)])
       (fun e => [(fst e 0 0 ∗ snd e 1 0) ∗ fst e 2 0; rb [fst e 0 0; fst e 1 1; fst e 2 0] left3 right3]))
  |> apply_at 1 1 (triangle_of a ∗ b, [triangle_target u v rho ∗ b])
  |> apply_at 1 1 (by_coh [stack [rb [u; v; u] right3 left3; rho ∗ u; rb [u] (node (unit_at 0) !0) (node !0 (unit_at 1))]; plain b]
       (fun e => [whole (map (snd e 0) (seq 0 3)) ∗ fst e 1 0])
       (fun e => map (fun i => snd e 0 i ∗ fst e 1 0) (seq 0 3)))
  |> apply_at 0 2 (by_coh [plain u; plain v; plain u; plain b]
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; a 2; a 3] a4 (node (node !0 (node !1 !2)) !3); rb [a 0; a 1; a 2] right3 left3 ∗ a 3])
       (fun e => let a i := fst e i 0 in [rb [a 0 ∗ a 1; a 2; a 3] right3 left3]))
  |> apply_at 0 2 (by_coh [face rho; plain u; plain b]
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0] right3 left3; (snd e 0 0 ∗ fst e 1 0) ∗ fst e 2 0])
       (fun e => [snd e 0 0 ∗ (fst e 1 0 ∗ fst e 2 0); rb [fst e 0 1; fst e 1 0; fst e 2 0] right3 left3]))
  |> apply_at 1 4 (by_coh [plain u; plain b]
       (fun e => let a i := fst e i 0 in
          [rb [ident (from (a 0), star); a 0; a 1] right3 left3;
           rb [a 0] (node (unit_at 0) !0) (node !0 (unit_at 1)) ∗ a 1;
           rb [a 0; ident (to (a 0), star); a 1] left3 right3; a 0 ∗ lunit (a 1)])
       (fun e => [lunit (fst e 0 0 ∗ fst e 1 0)])).

(* b ⇛ v ; (u ; b) and back *)
Definition enter (b : cell) : list cell :=
  [rb [b] !0 (node (unit_at 0) !0); linv c ∗ b; rb [v; u; b] left3 right3].
Definition leave (b : cell) : list cell := [rb [v; u; b] right3 left3; c ∗ b; lunit b].

(* A 2-cell G : u ; b ⇛ u ; d comes from the 2-cell [pulled] : b ⇛ d *)
Definition pulled (b d G : cell) : cell := whole (enter b ++ [v ∗ G] ++ leave d).
Definition skip_unit (f : cell) : cell * list cell :=
  by_coh [stack [f]] (fun e => [ident (fst e 0 0); snd e 0 0]) (fun e => [snd e 0 0]).

(* ψ : u ; pulled G ≅ G. The 3-cells of [absorb] are a parameter: LidThree.v
   passes an opaque definition. *)
Definition psi_with (absorbed : cell -> cell) (b d G : cell) : state :=
  start [u ∗ pulled b d G]
  |> apply_at 0 1 (by_coh [plain u; stack (enter b ++ [v ∗ G] ++ leave d)]
       (fun e => [fst e 0 0 ∗ whole (map (snd e 1) (seq 0 7))])
       (fun e => map (fun i => fst e 0 0 ∗ snd e 1 i) (seq 0 7)))
  |> apply_at 3 1 (by_coh [plain u; plain v; face G]
       (fun e => [fst e 0 0 ∗ (fst e 1 0 ∗ snd e 2 0)])
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0] right3 left3; (fst e 0 0 ∗ fst e 1 0) ∗ snd e 2 0;
                  rb [fst e 0 0; fst e 1 0; fst e 2 1] left3 right3]))
  |> apply_at 5 2 (by_coh [plain u; plain v; plain u; plain d]
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; a 2 ∗ a 3] left3 right3; a 0 ∗ rb [a 1; a 2; a 3] right3 left3])
       (fun e => let a i := fst e i 0 in [rb [a 0; a 1; a 2; a 3] a4 right_mid]))
  |> apply_at 5 3 (absorbed d, fst (absorb d))
  |> apply_at 4 2 (by_coh [face rho; face G]
       (fun e => [fst e 0 0 ∗ snd e 1 0; snd e 0 0 ∗ fst e 1 1])
       (fun e => [snd e 0 0 ∗ fst e 1 0; fst e 0 1 ∗ snd e 1 0]))
  |> apply_at 5 2 (by_coh [face G]
       (fun e => [ident (from (fst e 0 0), star) ∗ snd e 0 0; lunit (fst e 0 1)])
       (fun e => [lunit (fst e 0 0); snd e 0 0]))
  |> apply_at 4 2 (linv (absorbed b), absorb_start b)
  |> apply_at 2 3 (by_coh [plain u; plain v; plain u; plain b]
       (fun e => let a i := fst e i 0 in
          [a 0 ∗ rb [a 1; a 2; a 3] left3 right3; rb [a 0; a 1; a 2 ∗ a 3] right3 left3;
           rb [a 0; a 1; a 2; a 3] a4 right_mid])
       (fun e => let a i := fst e i 0 in [ident (a 0 ∗ ((a 1 ∗ a 2) ∗ a 3))]))
  |> apply_at 2 2 (skip_unit (u ∗ (c ∗ b)))
  |> apply_at 1 2 (by_coh [plain u; stack [linv c; c]; plain b]
       (fun e => [fst e 0 0 ∗ (snd e 1 0 ∗ fst e 2 0); fst e 0 0 ∗ (snd e 1 1 ∗ fst e 2 0)])
       (fun e => [fst e 0 0 ∗ (cc 1 (snd e 1 0) (snd e 1 1) ∗ fst e 2 0)]))
  |> apply_at 1 1 (u ∗ (lcancel c ∗ b), [u ∗ (ident one_y ∗ b)])
  |> apply_at 0 3 (by_coh [plain u; plain b]
       (fun e => let a i := fst e i 0 in
          [a 0 ∗ rb [a 1] !0 (node (unit_at 0) !0);
           a 0 ∗ (ident (ident (to (a 0), star)) ∗ a 1); a 0 ∗ lunit (a 1)])
       (fun e => [ident (fst e 0 0 ∗ fst e 1 0)]))
  |> apply_at 0 2 (skip_unit G).
Definition psi := psi_with (fun b => result (absorb b)).
End Transport.

(* Dimension 2. A⁻ A⁺ at 6 7, B⁻ B⁺ at 8 9, e⁻ e⁺ : A ; e_b ⇛ e_a ; B at 10 and 11. *)
Definition lid2 (F : cell) : cell :=
  pulled (inv_adjoint ea) front' back' (whole [rinv (side 10 front front'); cc 0 F eb; side 11 back back']).
Definition closing (F : cell) : state :=
  let e0 := side 10 front front' in let e1 := side 11 back back' in
  let G := whole [rinv e0; F ∗ eb; e1] in
  start [e0; ea ∗ lid2 F]
  |> apply_at 1 1 (result (psi (inv_adjoint ea) front' back' G), [G])
  |> apply_at 1 1 (by_coh [stack [rinv e0; F ∗ eb; e1]]
       (fun e => [whole (all_faces 3 e)]) (fun e => all_faces 3 e))
  |> apply_at 0 2 (rcancel e0, [ident (from e0, base e0)])
  |> apply_at 0 2 (skip_unit (F ∗ eb)).
Definition lid2_filler (F : cell) : cell := result (closing F).

(* The theorems, over the generic context of an inv cylinder on the boundary of
   the 2-disc, with a 2-cell F : A⁻ ⇛ A⁺. *)
Local Notation typed := (kernel_typed no_definitions).
Theorem triangle_typed :
  typed [(2, inv)] arrow (fst (result (tau Lid.u)))
    (arr (arr (arr star (var 0) (var 1)) (fst (Lid.u ∗ (rinv Lid.u ∗ Lid.u))) (fst (Lid.u ∗ ident (var 1, star))))
      (fst (Lid.u ∗ cancel Lid.u))
      (fst (whole [rb [Lid.u; rinv Lid.u; Lid.u] right3 left3; rcancel Lid.u ∗ Lid.u;
                   rb [Lid.u] (node (unit_at 0) !0) (node !0 (unit_at 1))]))) *
  (inverted [(2, inv)] arrow (fst (result (tau Lid.u))) = true).
Proof. checked. Qed.

Theorem lid2_typed :
  typed boundary_marks over_boundary (fst (lid2 F2)) (arr (arr star (var 2) (var 3)) (var 8) (var 9)) *
  (inverted ((12, inv) :: boundary_marks) over_boundary (fst (lid2 F2)) = true).
Proof. checked. Qed.

(* The filler e⁻ · (e_a ; F′) ⇛ (F ; e_b) · e⁺ *)
Theorem lid2_filler_typed :
  typed boundary_marks over_boundary (fst (lid2_filler F2))
    (arr (arr (arr star (var 0) (var 3)) (fst (front ∗ eb)) (fst (ea ∗ back')))
      (fst (cc 1 (side 10 front front') (ea ∗ lid2 F2)))
      (fst (cc 1 (F2 ∗ eb) (side 11 back back')))) *
  (inverted boundary_marks over_boundary (fst (lid2_filler F2)) = true).
Proof. checked. Qed.

Example lid2_needs_marks :
  refuted_term 1 no_definitions square_marks over_boundary (fst (lid2 F2))
    (arr (arr star (var 2) (var 3)) (var 8) (var 9)) = true.
Proof. vm_compute. reflexivity. Qed.
