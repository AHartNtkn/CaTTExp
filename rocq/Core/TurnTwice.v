(* A cell turned twice is joined to itself: over (X, Y : ⋆, f g : X → Y, c : f ≡ g),
   a term [twice] : turn(turn(c)) ≡ c, built from the rows of Core/Contract.v alone.
   The D-images of the lift cell, (unit) and (nat) need it (notes/structures-duality-d.md §2, item 3, S129):
   D turns the components h_e, the image of (nat) turns them back, and the type of
   a lift cell has (nat) at the components. turn is Core/ContractDual.v's [turn_cell].
   - [beta_turn] : turn(refl f) ≡ refl f, the row (con-β) at the motive of turn;
   - [cong_turn u u′ e] : turn(u) ≡ turn(u′) for e : u ≡ u′, the row (con) at refl;
   - [twice], by induction on c (Core/ContractInduction.v's [ind]) from
     turn(turn(refl f)) ≡ turn(refl f) ≡ refl f.
   It is checked in two tables, the rule alone (Core/ContractExamples.v) and the
   kernel's (Core/StructuresExamples.v), at the end of Core/StructuresDualExamples.v. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Contract Core.ContractInduction Core.ContractDual.
Import ListNotations.

Section Twice.
Context {K : Type} (cell : coh_name -> K).
Local Notation v := (@var K).
Local Notation ctx := (context (K := K)).
Local Notation args := (arguments (K := K)).
Definition tw_M : Ty K := arr star (v 0) (v 1).
Definition tw_E : Ty K := eqv tw_M (v 2) (v 3).
Definition tw_F : Ty K := eqv tw_M (v 2) (v 2).
Definition turn a b c : Tm K := turn_cell cell tw_M a b c.
Definition tw_P : Ctx K := ctx [star; star; tw_M].
Definition tw_refl : Tm K := refl_ cell tw_M (v 2).
(* composition of cells between cells: (X, Y, f, g, a b : f ≡ g, c : a ≡ b, d : f ≡ g, k : b ≡ d) ⊢ a ≡ d *)
Definition tw_C3 : Ctx K := ctx [star; star; tw_M; tw_M; tw_E; tw_E; eqv tw_E (v 4) (v 5); tw_E; eqv tw_E (v 5) (v 7)].
Definition trans3 f g a b c d k : Tm K := coh_ cell tw_C3 (eqv tw_E (v 4) (v 7)) (args [v 0; v 1; f; g; a; b; c; d; k]).
(* turn(refl f) ≡ refl f *)
Definition beta_turn : Tm K := ind cell tw_P tw_M (v 2) (eqv tw_M (v 3) (v 2)) true (args [v 0; v 1; v 2; tw_refl]).
(* turn moved along e : u ≡ u′, over (X, Y, f, u u′ : f ≡ f, e : u ≡ u′) *)
Definition tw_Dcg : Ctx K := ctx [star; star; tw_M; tw_F; tw_F; eqv tw_F (v 3) (v 4)].
Definition tw_Acg : Ty K := eqv tw_F (turn (v 2) (v 2) (v 3)) (turn (v 2) (v 2) (v 4)).
Definition cong_turn u u' e : Tm K := con cell false tw_Dcg tw_Acg (args [v 0; v 1; v 2; u; u'; e; refl_ cell tw_F (turn (v 2) (v 2) u)]).
(* turn(turn(refl f)) ≡ refl f *)
Definition tw_base : Tm K := trans3 (v 2) (v 2) (turn (v 2) (v 2) (turn (v 2) (v 2) tw_refl)) (turn (v 2) (v 2) tw_refl)
  (cong_turn (turn (v 2) (v 2) tw_refl) tw_refl beta_turn) tw_refl beta_turn.
(* over (X, Y, f, g, c : f ≡ g): turn(turn(c)) ≡ c *)
Definition tw_D : Ctx K := ctx [star; star; tw_M; tw_M; tw_E].
Definition tw_A : Ty K := eqv tw_E (turn (v 3) (v 2) (turn (v 2) (v 3) (v 4))) (v 4).
Definition twice : Tm K := ind cell tw_P tw_M (v 2) tw_A false (args [v 0; v 1; v 2; v 3; v 4; tw_base]).
End Twice.
