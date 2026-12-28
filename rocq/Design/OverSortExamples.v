(* Examples for Design/OverSort.v *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Design.OverSort.
Import ListNotations.
Local Notation v := (@var name).
(* 1. Writing signatures *)
Definition top0 : Tm name := CarrierData.top n_st.
Definition over_star_ (E : Ctx name) := fib_ctx n_st n_cell (extend E star) (v (len E)).
Definition op_ (E : Ctx name) x (S_ W pw : Tm name) := let j := len E in let e := v (S x) in let p := v (2 + x) in let X := v x in
  let P := pull n_st e X p S_ (v j) in
  fold_left extend [arr star S_ X; arr star W e; eqv (arr star W X) (comp W e (v (1 + j)) X p) (comp W S_ pw X (v j)); inverse1 W P;
    inverse2 n_cell W P (pair_ n_st e X p S_ (v j) W (v (1 + j)) pw (v (2 + j))) (v (3 + j))] E.
Definition ck (G : Ctx name) t A := Typing.checks name star_table 60 G t A.
Definition ckc (G : Ctx name) := ck G (unit_ star (v 0)) (arr star (v 0) (v 0)).
Definition row_of k i q (ix : Data name) := star_rows (mk_st k true q i) ix.
(* a head at its row's own arity *)
Definition arity_ok k i q ix := match row_of k i q ix with Some r => ck (arity r) (former (n_st (mk_st k true q i)) ix (ids (len (arity r)))) (result r) | None => false end.

(* 2. μ(X over ⋆;  z : ⊤ → X over N), for an object N over Γ *)
Definition G1 := ctx [star; arr star (v 0) top0].
Definition E1 := op_ (over_star_ G1) 2 top0 (v 0) (v 1).
Example ctx1 : ckc E1 = true. Proof. vm_compute. reflexivity. Qed.
Example sig1 : star_signature 2 E1 = true. Proof. vm_compute. reflexivity. Qed.
Compute (len E1, map (role_at 2 E1) (seq 0 16)).
Compute (map (fun i => arity_ok s_form i 2 (sig E1)) [2;3]).
Time Compute (map (fun i => arity_ok s_gen i 2 (sig E1)) (seq 4 12)).
Time Compute (map (fun i => arity_ok s_lift i 2 (sig E1)) [2;3]).
Time Compute (map (fun i => (i, arity_ok s_lift_cell i 2 (sig E1))) (comps 2 E1 16)).
