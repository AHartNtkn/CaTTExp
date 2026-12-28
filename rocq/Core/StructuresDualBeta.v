(* The D-image of (unit-β) exists, with the type that D asks for, at the example of
   Core/StructuresDualExamples.v (notes/structures-duality-d.md §3 item 3, S129). Here the
   turns are the plain inverse [invm], a coherence of the first form, so c ≡ inv(inv(c)) is
   one coherence ([ii]). The images [img]:
   - (nat) and (unit): the former at the dual index with its components inverted;
   - the lift cell at z: inverted; at s: inv(trans(congb, lc′)), where congb moves (nat) back
     along c ≡ inv(inv(c)) at its component ([lc3_dual3]).
   (unit-β) has (unit) at the lift cells in its type, so its image needs a move of (unit) along
   both components at once, the one at s depending on the one at z. That move ([cdep]) is one
   coherence of the second form over the context Dd: the component at z with a5′, k5 : h_z ≡ a5′,
   and at s with a6′, k6 : Y ≡ a6′, where Y transports h_s along k5. After both are contracted, the
   type is F[…, Y₀, …] ≡ F, the pattern c : x ≡ y at the non-dependent move along Y₀ ≡ h_s, which is
   made of the β-cell of congb, laws, compositions and inverses of the first form, and a
   non-dependent move of (unit) ([cu0]). Then the image of (unit-β) is
   inv(trans(cdep, ub′)) ([unit_beta_dual]). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.TurnTwice Core.StructuresExamples Core.StructuresDualExamples.
Open Scope bool_scope.
Import ListNotations.
Definition M := arr star (v 0) (v 1).
Definition invm x y f g c := coh_ n_cell Ci (eqv M (v 3) (v 2)) (args [x; y; f; g; c]).
Definition ii_ty := eqv (eqv M (v 2) (v 3)) (v 4) (invm (v 0) (v 1) (v 3) (v 2) (invm (v 0) (v 1) (v 2) (v 3) (v 4))).
Definition ii x y f g c := coh_ n_cell Ci ii_ty (args [x; y; f; g; c]).
Example ii_ok : checks Ci (ii (v 0) (v 1) (v 2) (v 3) (v 4)) ii_ty = true. Proof. vm_compute. reflexivity. Qed.
Definition trans2 x z a b c d k := coh_ n_cell C2m (eqv M (v 2) (v 5)) (args [x; z; a; b; c; d; k]).
(* components turned back by inv, ends read after the earlier turns *)
Fixpoint inv_at (G : Ctx name) : Sub name := match G with
  | empty => sub_empty
  | extend G' A => let s := inv_at G' in
      match A with
      | eqv (arr star x y) u w => sub_extend s (invm (subst_tm x s) (subst_tm y s) (subst_tm w s) (subst_tm u s) (var (len G')))
      | _ => sub_extend s (var (len G')) end end.
(* the move of (nat) back along k : c ≡ c′ at its component 6 (in the type of the lift cell at s) *)
Definition Dkb := extend (extend NA T6) (eqv T6 (v 6) (v 8)).
Definition Akb := eqv (result nr) (F6 (v 8)) (F6 (v 6)).
Definition Pm := context (K := name) [star; star; arr star (v 0) (v 1)].
Definition congb := via n_cell false Dkb [9] Akb Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [v 1; v 3; F6 (v 6)]) (ids 10).
Example congb_ok : checks Dkb congb Akb = true. Proof. vm_compute. reflexivity. Qed.
(* the image of the lift cell at s, over its arity: inv(trans(congb, lc′)) *)
Definition T6x := match T6 with eqv (arr star x y) f g => (x, y, f, g) | _ => (dflt, dflt, dflt, dflt) end.
Definition sa6' := let '(x, y, f, g) := T6x in invm (subst_tm x sa) (subst_tm y sa) (subst_tm g sa) (subst_tm f sa) (invm (subst_tm x sa) (subst_tm y sa) (subst_tm f sa) (subst_tm g sa) sa6).
Definition k5 := let '(x, y, f, g) := T6x in ii (subst_tm x sa) (subst_tm y sa) (subst_tm f sa) (subst_tm g sa) sa6.
Definition cnat3 := subst_tm congb (sub_extend (sub_extend sa sa6') k5).
Definition Da3 := former nk nix (subs [sub_lookup sa 0; sub_lookup sa 1; sub_lookup sa 2; sub_lookup sa 3; sub_lookup sa 4; sub_lookup sa 5; sa6'; sub_lookup sa 7]).
Definition lc3' := former (lc true 1 3) (sig Enat) (ids (len (arity r3))).
Definition Y3 := trans2 (fst ends) (snd ends) Da3 a3 cnat3 b3 lc3'.
Definition img3 := invm (fst ends) (snd ends) Da3 b3 Y3.
Definition img (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure b, Some r => let n := len (arity r) in
      match s_kind b, s_i b, result r with
      | s_nat, _, _ | s_unit, _, _ => Some (n, former k ix (inv_at (arity r)))
      | s_lift_cell, 3, _ => Some (n, img3)
      | s_lift_cell, _, eqv (arr star x y) a c => Some (n, invm x y a c (former k ix (ids n)))
      | _, _, _ => Some (n, former k ix (ids n)) end
  | _, _ => None end.
Definition D3 := dual n_cell T name_of img.

Example lc3_dual3 : checks (map_ctx D3 (arity r3)) img3 (map_ty D3 (result r3)) = true. Proof. vm_compute. reflexivity. Qed.
Definition UA := arity ur.
Definition Tj j := match lookup UA j with Some A => A | None => star end.

Definition ubk : name := n_st (mk_st s_unit_beta true 1 0).
Definition ubr := match term_rows name T ubk uix with Some r => r | None => r3 end.
Definition Fu (s : Sub name) := former uk uix s.
Definition Cu := result ur.
Definition sub8 (f : nat -> Tm name) := subs (map f [0;1;2;3;4;5;6;7]).
Definition T5 := Tj 5. Definition T6u := Tj 6.
Definition N6 := match T6u with eqv _ n _ => n | _ => dflt end.
Definition w6 := match T6u with eqv _ _ w => w | _ => dflt end.
Definition UX6 := match T6u with eqv (arr star x y) _ _ => (x, y) | _ => (dflt, dflt) end.
Definition s6 := match N6 with former _ _ s => s | _ => sub_empty end.
Definition sw := sub8 (fun j => if Nat.eqb j 5 then v 8 else v j).
Definition T6' := subst_ty T6u sw.
Definition N6' := subst_tm N6 sw.
Definition cnatg := subst_tm congb (sub_extend (sub_extend s6 (v 8)) (v 9)).
Definition Y := trans2 (fst UX6) (snd UX6) N6' N6 cnatg w6 (v 6).
Definition Dd := extend (extend (extend (extend UA T5) (eqv T5 (v 5) (v 8))) T6') (eqv T6' Y (v 10)).
Example Dd_ok : ctx_ok Dd = true. Proof. vm_compute. reflexivity. Qed.
Definition Ad := eqv Cu (Fu (sub8 (fun j => if Nat.eqb j 5 then v 8 else if Nat.eqb j 6 then v 10 else v j))) (Fu (ids 8)).
Definition kap := match contraction n_cell (marked [9; 11]) Dd with Some (G0, k, _) => Some (G0, k) | None => None end.
Example kap_ok : match kap with Some (G0, _) => eqb_ctx name (same_name name T) G0 UA | None => false end = true. Proof. vm_compute. reflexivity. Qed.
Definition kp := match kap with Some (_, k) => k | None => sub_empty end.
Definition Y0 := subst_tm Y kp.
Definition cnatg0 := subst_tm cnatg kp.
Definition beta_n := subst_tm (via n_cell true Dkb [9] Akb Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [v 1; v 3; F6 (v 6)]) (ids 8)) s6.
Definition ty_of G t := infer name T (check_premises name T 60) G t.
Example beta_n_ok : match ty_of UA beta_n with Some (eqv _ l _) => eqb_tm name (same_name name T) l cnatg0 | _ => false end = true. Proof. vm_compute. reflexivity. Qed.
Definition pat0 := match ty_of UA beta_n with Some (eqv _ _ r) => r | _ => dflt end.
Definition Mz := arr star (v 0) (v 1).
(* whiskering trans2 in its cell: (x, z, a b : x → z, c c' : a ≡ b, γ : c ≡ c', d, k : b ≡ d) *)
Definition Wt := context (K := name) [star; star; Mz; Mz; eqv Mz (v 2) (v 3); eqv Mz (v 2) (v 3); eqv (eqv Mz (v 2) (v 3)) (v 4) (v 5); Mz; eqv Mz (v 3) (v 7)].
Definition Wty := eqv (eqv Mz (v 2) (v 7)) (trans2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8)) (trans2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8)).
Example W_ok : checks Wt (coh_ n_cell Wt Wty (ids 9)) Wty = true. Proof. vm_compute. reflexivity. Qed.
(* the unit law: (x, z, a, d, k : a ≡ d) ⊢ trans2(pat a, k) ≡ k, with pat a the coherence a ≡ a of Pm *)
Definition patm x z a := coh_ n_cell Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [x; z; a]).
Example pat0_is : eqb_tm name (same_name name T) pat0 (patm (fst UX6) (snd UX6) N6) = true. Proof. vm_compute. reflexivity. Qed.
Definition Ut := context (K := name) [star; star; Mz; Mz; eqv Mz (v 2) (v 3)].
Definition Uty := eqv (eqv Mz (v 2) (v 3)) (trans2 (v 0) (v 1) (v 2) (v 2) (patm (v 0) (v 1) (v 2)) (v 3) (v 4)) (v 4).
Example U_ok : checks Ut (coh_ n_cell Ut Uty (ids 5)) Uty = true. Proof. vm_compute. reflexivity. Qed.
(* composition and inverse of cells between cells *)
Definition E2 := eqv Mz (v 2) (v 3).
Definition T3t := context (K := name) [star; star; Mz; Mz; E2; E2; E2; eqv E2 (v 4) (v 5); eqv E2 (v 5) (v 6)].
Definition T3ty := eqv E2 (v 4) (v 6).
Example T3_ok : checks T3t (coh_ n_cell T3t T3ty (ids 9)) T3ty = true. Proof. vm_compute. reflexivity. Qed.
Definition I3t := context (K := name) [star; star; Mz; Mz; E2; E2; eqv E2 (v 4) (v 5)].
Definition I3ty := eqv E2 (v 5) (v 4).
Example I3_ok : checks I3t (coh_ n_cell I3t I3ty (ids 7)) I3ty = true. Proof. vm_compute. reflexivity. Qed.
Definition xx := fst UX6. Definition zz := snd UX6.
Definition wh0 := coh_ n_cell Wt Wty (args [xx; zz; N6; N6; cnatg0; pat0; beta_n; w6; v 6]).
Definition ul0 := coh_ n_cell Ut Uty (args [xx; zz; N6; w6; v 6]).
Definition Yp := trans2 xx zz N6 N6 pat0 w6 (v 6).
Definition e0 := coh_ n_cell T3t T3ty (args [xx; zz; N6; w6; Y0; Yp; v 6; wh0; ul0]).
Example e0_ok : checks UA e0 (eqv T6u Y0 (v 6)) = true. Proof. vm_compute. reflexivity. Qed.
Definition e0' := coh_ n_cell I3t I3ty (args [xx; zz; N6; w6; Y0; v 6; e0]).
(* the move of (unit) at its component at s, back: F[6 ↦ Y0] ≡ F *)
Definition Dk2 := extend (extend UA T6u) (eqv T6u (v 6) (v 8)).
Definition A2 := eqv Cu (Fu (sub8 (fun j => if Nat.eqb j 6 then v 8 else v j))) (Fu (ids 8)).
Definition cu0 := via n_cell false Dk2 [9] A2 Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [v 0; v 1; Fu (ids 8)]) (ids 10).
Example cu0_ok : checks Dk2 cu0 A2 = true. Proof. vm_compute. reflexivity. Qed.
Definition C0 := subst_tm cu0 (sub_extend (sub_extend (ids 8) Y0) e0').
(* the dependent move: over Dd, F[5 ↦ a5', 6 ↦ a6'] ≡ F, contracting k5 and k6 *)
Definition Pc := context (K := name) [star; star; Mz; Mz; eqv Mz (v 2) (v 3)].
Definition Bc := eqv Mz (v 2) (v 3).
Definition rc := args [v 0; v 1; Fu (sub8 (fun j => if Nat.eqb j 6 then Y0 else v j)); Fu (ids 8); C0].
Definition cdep := via n_cell false Dd [9; 11] Ad Pc Bc rc (ids 12).
Example cdep_ok : checks Dd cdep Ad = true. Proof. vm_compute. reflexivity. Qed.
(* the image of (unit-β) *)
Definition su := match result ubr with eqv _ (former _ _ s) _ => s | _ => sub_empty end.
Definition pu := match result ubr with eqv _ _ p => p | _ => dflt end.
Definition Dres := map_ty D3 (result ubr).
Definition sD := match Dres with eqv _ _ (former _ _ s) => s | _ => sub_empty end.
Example Dres_shape : match Dres with eqv _ q (former k ix _) => eqb_tm name (same_name name T) q pu && eqb_data name (same_name name T) ix uix | _ => false end = true. Proof. vm_compute. reflexivity. Qed.
Definition pol (A : Ty name) := match A with eqv (arr star x y) f g => (x, y, f, g) | _ => (dflt, dflt, dflt, dflt) end.
Definition k5v := let '(x, y, f, g) := pol (subst_ty T5 su) in ii x y f g (sub_lookup su 5).
Definition sY := sub_extend (sub_extend (sub_extend su (sub_lookup sD 5)) k5v) (sub_lookup sD 6).
Definition Ys := subst_tm Y sY.
Definition k6v := let '(x, y, f, g) := pol (subst_ty T6' sY) in ii x y f g Ys.
(* the D-arguments are the doubly inverted components *)
Example sD_is : (let '(x, y, f, g) := pol (subst_ty T6' sY) in eqb_tm name (same_name name T) (invm x y g f (invm x y f g Ys)) (sub_lookup sD 6))
  && (let '(x, y, f, g) := pol (subst_ty T5 su) in eqb_tm name (same_name name T) (invm x y g f (invm x y f g (sub_lookup su 5))) (sub_lookup sD 5)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cd := subst_tm cdep (sub_extend (sub_extend (sub_extend (sub_extend su (sub_lookup sD 5)) k5v) (sub_lookup sD 6)) k6v).
Definition ub' := former ubk uix (ids (len (arity ubr))).
Definition CuB := match result ubr with eqv (arr star x y) _ _ => (x, y) | _ => (dflt, dflt) end.
Definition img_ub := invm (fst CuB) (snd CuB) (Fu sD) pu (trans2 (fst CuB) (snd CuB) (Fu sD) (Fu su) cd pu ub').
Example unit_beta_dual : checks (map_ctx D3 (arity ubr)) img_ub Dres = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the row's own cell, and its inverse without the move *)
Example unit_beta_plain_wrong : checks (map_ctx D3 (arity ubr)) ub' Dres = false. Proof. vm_compute. reflexivity. Qed.
Example unit_beta_inverted_wrong : checks (map_ctx D3 (arity ubr)) (invm (fst CuB) (snd CuB) (Fu su) pu ub') Dres = false. Proof. vm_compute. reflexivity. Qed.
