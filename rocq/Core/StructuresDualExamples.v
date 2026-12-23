(* The D-image of a lift cell exists, with the type that D asks for, at an example
   (notes/structures-duality-d.md §2 and §3 item 3, S129). For the first structure of
   (P, X, z : P → X, s : X → X) (Core/StructuresExamples.v), D of Core/ContractDual.v with
   images [img1]: (form), (gen), (lift) go to themselves; (nat) and (unit) to themselves with each
   component turned back (its arguments of type ≡ between maps); a lift cell to itself
   turned. Then:
   - at z, the turned lift cell has the dual type ([lc2_dual]);
   - at s, it does not ([lc3_turned_wrong]): the type has (nat) at the component of z,
     which D turns twice;
   - at s, the turned lift cell, composed with (nat) moved along turn(turn(c)) ≡ c
     ([twice], Core/TurnTwice.v) by the second form of the rule ([cong]), has the dual
     type ([lc3_dual]).
   [twice] is also checked here, in the table with the rule alone and in the kernel's. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.TurnTwice Core.StructuresExamples.
From CaTTExp Require Core.ContractExamples.
Import ListNotations.
Definition args := arguments (K := name).
Definition v := @var name.
Definition name_of (k : name) : option coh_name := match k with rule c => Some c | _ => None end.
(* The components turned back: an argument of type ≡ between maps is turned, with its ends
   read after the earlier arguments are turned *)
Fixpoint turned_at (G : Ctx name) : Sub name := match G with
  | empty => sub_empty
  | extend G' A => let s := turned_at G' in
      match A with
      | eqv B u w => if match B with star => true | _ => false end then sub_extend s (var (len G'))
                     else sub_extend s (turn_cell n_cell (subst_ty B s) (subst_tm w s) (subst_tm u s) (var (len G')))
      | _ => sub_extend s (var (len G')) end end.
Definition img1 (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure b, Some r => let n := len (arity r) in
      match s_kind b, result r with
      | s_nat, _ | s_unit, _ => Some (n, former k ix (turned_at (arity r)))
      | s_lift_cell, eqv B a c => Some (n, turn_cell n_cell B a c (former k ix (ids n)))
      | _, _ => Some (n, former k ix (ids n)) end
  | _, _ => None end.
Definition D1 := dual n_cell T name_of img1.
Definition r3 := match term_rows name T (lc true 1 3) (sig Enat) with Some r => r | None => {| premises := []; arity := empty; result := star |} end.
Definition r2 := match term_rows name T (lc true 1 2) (sig Enat) with Some r => r | None => {| premises := []; arity := empty; result := star |} end.
(* the lift cell at zero: its image is the turned cell *)
Definition t2 := match img1 (lc true 1 2) (sig Enat) (sig Enat) with Some (_, t) => t | None => v 0 end.
Example lc2_dual : checks (map_ctx D1 (arity r2)) t2 (map_ty D1 (result r2)) = true. Proof. vm_compute. reflexivity. Qed.
(* at succ, the turned cell alone has the wrong type *)
Definition t3 := match img1 (lc true 1 3) (sig Enat) (sig Enat) with Some (_, t) => t | None => v 0 end.
Example lc3_turned_wrong : checks (map_ctx D1 (arity r3)) t3 (map_ty D1 (result r3)) = false. Proof. vm_compute. reflexivity. Qed.
Definition dflt := v 0.
Definition parts := match result r3 with eqv R (former k ix s) b => (R, k, ix, s, b) | _ => (star, n_st (mk_st s_form true 0 0), d_nil, sub_empty, dflt) end.
Definition R := let '(R, _, _, _, _) := parts in R.
Definition nk := let '(_, k, _, _, _) := parts in k.
Definition nix := let '(_, _, ix, _, _) := parts in ix.
Definition sa := let '(_, _, _, s, _) := parts in s.
Definition b3 := let '(_, _, _, _, b) := parts in b.
Definition a3 := former nk nix sa.
Definition nr := match term_rows name T nk nix with Some r => r | None => r3 end.
Definition NA := arity nr.
Definition T6 := match lookup NA 6 with Some A => A | None => star end.
Definition F6 (t : Tm name) := former nk nix (subs [v 0; v 1; v 2; v 3; v 4; v 5; t; v 7]).
Definition Dk := extend (extend NA T6) (eqv T6 (v 8) (v 6)).
Definition Ak := eqv (result nr) (F6 (v 6)) (F6 (v 8)).
Definition Pm := context (K := name) [star; star; arr star (v 0) (v 1)].
Definition cong := via n_cell false Dk [9] Ak Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [v 1; v 3; F6 (v 6)]) (ids 10).
Example cong_ok : checks Dk cong Ak = true. Proof. vm_compute. reflexivity. Qed.
Definition Da := map_tm D1 a3.
Definition Da6 := match Da with former _ _ s => sub_lookup s 6 | _ => dflt end.
Definition sa6 := sub_lookup sa 6.
Definition f6 := match T6 with eqv _ f _ => subst_tm f sa | _ => dflt end.
Definition g6 := sub_lookup sa 4.
Definition tw := subst_tm (twice n_cell) (args [sub_lookup sa 0; sub_lookup sa 3; f6; g6; sa6]).
Definition congI := subst_tm cong (sub_extend (sub_extend sa Da6) tw).
Definition turned := turn_cell n_cell R (former nk nix sa) b3 (former (lc true 1 3) (sig Enat) (ids (len (arity r3)))).
Definition C2m := context (K := name) [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); eqv (arr star (v 0) (v 1)) (v 2) (v 3); arr star (v 0) (v 1); eqv (arr star (v 0) (v 1)) (v 3) (v 5)].
Definition ends := match R with arr _ x z => (x, z) | _ => (dflt, dflt) end.
Definition image3 := coh_ n_cell C2m (eqv (arr star (v 0) (v 1)) (v 2) (v 5)) (args [fst ends; snd ends; b3; a3; turned; Da; congI]).
Example lc3_dual : checks (map_ctx D1 (arity r3)) image3 (map_ty D1 (result r3)) = true. Proof. vm_compute. reflexivity. Qed.

(* [twice] and the β-cell of turn, in both tables *)
Example twice_rule : ContractExamples.in_ (tw_D (K := ContractExamples.name)) (twice ContractExamples.rule_) (tw_A ContractExamples.rule_) = true. Proof. vm_compute. reflexivity. Qed.
Example beta_rule : ContractExamples.in_ (tw_P (K := ContractExamples.name)) (beta_turn ContractExamples.rule_)
  (eqv tw_F (turn ContractExamples.rule_ (var 2) (var 2) (tw_refl ContractExamples.rule_)) (tw_refl ContractExamples.rule_)) = true. Proof. vm_compute. reflexivity. Qed.
Example twice_kernel : checks (tw_D (K := name)) (twice n_cell) (tw_A n_cell) = true. Proof. vm_compute. reflexivity. Qed.
(* refused: twice at c ≡ turn(turn(c)), the other way round *)
Example twice_wrong : checks (tw_D (K := name)) (twice n_cell) (match tw_A (K := name) n_cell with eqv B a b => eqv B b a | A => A end) = false. Proof. vm_compute. reflexivity. Qed.
(* the contexts are well formed, and D of the result is the swapped type with (nat) at the twice-turned component *)
Example dual_ctx_ok : ctx_ok (map_ctx D1 (arity r3)) = true. Proof. vm_compute. reflexivity. Qed.
Example dual_result_is : map_ty D1 (result r3) = eqv R b3 Da. Proof. vm_compute. reflexivity. Qed.
Example Da_differs : eqb_tm name (same_name name T) Da a3 = false. Proof. vm_compute. reflexivity. Qed.

(* (nat), at the index in the type of the lift cell at s, and (unit), at C := P → X: the former
   at the dual index with the components turned back has the dual type. In the arity of (unit),
   the component at s has (nat) at the component at z in its type, so the ends of a turn are
   read after the earlier turns. *)
Definition nat_image := match img1 nk nix (map_data D1 nix) with Some (_, t) => t | None => v 0 end.
Example nat_dual : checks (map_ctx D1 NA) nat_image (map_ty D1 (result nr)) = true. Proof. vm_compute. reflexivity. Qed.
Definition uk : name := n_st (mk_st s_unit true 1 0).
Definition uix := cix Enat (arr star (var 0) (var 1)).
Definition ur := match term_rows name T uk uix with Some r => r | None => r3 end.
Definition unit_image := match img1 uk uix (map_data D1 uix) with Some (_, t) => t | None => v 0 end.
Example unit_dual : checks (map_ctx D1 (arity ur)) unit_image (map_ty D1 (result ur)) = true. Proof. vm_compute. reflexivity. Qed.
Example unit_untouched_wrong : checks (map_ctx D1 (arity ur)) (former uk uix (ids (len (arity ur)))) (map_ty D1 (result ur)) = false. Proof. vm_compute. reflexivity. Qed.

(* The plain inverse: (X, Y, f g : X → Y, c : f ≡ g) ⊢ g ≡ f is a coherence of the first form,
   and so is inv(inv(c)) ≡ c. With it in place of turn, the cell [twice] is one coherence. *)
Definition Ci := context (K := name) [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); eqv (arr star (v 0) (v 1)) (v 2) (v 3)].
Definition inv_c f g c := coh_ n_cell Ci (eqv (arr star (v 0) (v 1)) (v 3) (v 2)) (args [v 0; v 1; f; g; c]).
Example inv_ok : checks Ci (inv_c (v 2) (v 3) (v 4)) (eqv (arr star (v 0) (v 1)) (v 3) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Definition inv_twice_ty := eqv (eqv (arr star (v 0) (v 1)) (v 2) (v 3)) (inv_c (v 3) (v 2) (inv_c (v 2) (v 3) (v 4))) (v 4).
Example inv_twice_ok : checks Ci (coh_ n_cell Ci inv_twice_ty (ids 5)) inv_twice_ty = true. Proof. vm_compute. reflexivity. Qed.
(* turn(turn(c)) ≡ c is not one: turn is induction, not a coherence of the first form *)
Example turn_twice_not_plain : checks Ci (coh_ n_cell Ci (tw_A n_cell) (ids 5)) (tw_A n_cell) = false. Proof. vm_compute. reflexivity. Qed.
