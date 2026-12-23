(* The D-image of (nat-β) exists, with the type that D asks for, at the example of
   Core/StructuresDualExamples.v: (nat-β) at C := P → B over (P, X, z, s)
   (notes/structures-duality-d.md §3 item 3, S129). Its result has (nat) at the components
   of the identity, which are (nat-β) cells at smaller indexes: the one at z is inverted, the
   one at s has (nat) at z in its type, so its image is moved like the lift cell at s
   ([moved], [img4]). The image of the outer (nat-β) is then inv(trans(cdep, nb′)), with cdep
   the dependent move of (nat) along both components, built as for (unit-β) in
   Core/StructuresDualBeta.v ([nat_beta_dual]). With Core/StructuresDualExamples.v and
   Core/StructuresDualBeta.v, each kind of structure former has an image of the dual type at
   one index of this example. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.TurnTwice Core.StructuresExamples Core.StructuresDualExamples Core.StructuresDualBeta.
Import ListNotations.
Open Scope bool_scope.
(* a cell F′ : a ≡ b between maps, with (nat) at nix at a, moved back along its component 6 *)
Definition moved (Fp : Tm name) (A : Ty name) : Tm name :=
  match A with
  | eqv (arr star x y) a b =>
      match a with
      | former k ix sa => if eqb_tm name (same_name name T) (former k ix sub_empty) (former nk nix sub_empty) then
          let '(x6, y6, f, g) := pol (subst_ty T6 sa) in let sa6 := sub_lookup sa 6 in
          let s6' := invm x6 y6 g f (invm x6 y6 f g sa6) in
          let Da := former k ix (subs [sub_lookup sa 0; sub_lookup sa 1; sub_lookup sa 2; sub_lookup sa 3; sub_lookup sa 4; sub_lookup sa 5; s6'; sub_lookup sa 7]) in
          let cn := subst_tm congb (sub_extend (sub_extend sa s6') (ii x6 y6 f g sa6)) in
          invm x y Da b (trans2 x y Da a cn b Fp)
        else invm x y a b Fp
      | _ => invm x y a b Fp end
  | _ => Fp end.
Definition img4 (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure b, Some r => let n := len (arity r) in
      match s_kind b with
      | s_nat | s_unit => Some (n, former k ix (inv_at (arity r)))
      | s_lift_cell | s_nat_beta => Some (n, moved (former k ix (ids n)) (result r))
      | _ => Some (n, former k ix (ids n)) end
  | _, _ => None end.
Definition D4 := dual n_cell T name_of img4.
Example lc3_dual4 : checks (map_ctx D4 (arity r3)) (moved lc3' (result r3)) (map_ty D4 (result r3)) = true. Proof. vm_compute. reflexivity. Qed.
Definition nbix := cix Enat CPB.
Definition nbr := match term_rows name T (natb 1) nbix with Some r => r | None => r3 end.
Definition ok_ := match result nbr with eqv _ (former k _ _) _ => k | _ => uk end.
Definition oix := match result nbr with eqv _ (former _ ix _) _ => ix | _ => uix end.
Definition orow := match term_rows name T ok_ oix with Some r => r | None => r3 end.
Definition CX0 := match result orow with arr star x _ => x | _ => dflt end.
Definition CX1 := match result orow with arr star _ y => y | _ => dflt end.
Definition UA := arity orow.
Definition Tj j := match lookup UA j with Some A => A | None => star end.

Definition Fu (s : Sub name) := former ok_ oix s.
Definition Cu := result orow.
Definition sub11 (f : nat -> Tm name) := subs (map f (seq 0 11)).
Definition T5 := Tj 8. Definition T6u := Tj 9.
Definition N6 := match T6u with eqv _ n _ => n | _ => dflt end.
Definition w6 := match T6u with eqv _ _ w => w | _ => dflt end.
Definition UX6 := match T6u with eqv (arr star x y) _ _ => (x, y) | _ => (dflt, dflt) end.
Definition s6 := match N6 with former _ _ s => s | _ => sub_empty end.
Definition sw := sub11 (fun j => if Nat.eqb j 8 then v 11 else v j).
Definition T6' := subst_ty T6u sw.
Definition N6' := subst_tm N6 sw.
Definition cnatg := subst_tm congb (sub_extend (sub_extend s6 (v 11)) (v 12)).
Definition Y := trans2 (fst UX6) (snd UX6) N6' N6 cnatg w6 (v 9).
Definition Dd := extend (extend (extend (extend UA T5) (eqv T5 (v 8) (v 11))) T6') (eqv T6' Y (v 13)).
Example Dd_ok : ctx_ok Dd = true. Proof. vm_compute. reflexivity. Qed.
Definition Ad := eqv Cu (Fu (sub11 (fun j => if Nat.eqb j 8 then v 11 else if Nat.eqb j 9 then v 13 else v j))) (Fu (ids 11)).
Definition kap := match contraction n_cell (marked [12; 14]) Dd with Some (G0, k, _) => Some (G0, k) | None => None end.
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
Definition wh0 := coh_ n_cell Wt Wty (args [xx; zz; N6; N6; cnatg0; pat0; beta_n; w6; v 9]).
Definition ul0 := coh_ n_cell Ut Uty (args [xx; zz; N6; w6; v 9]).
Definition Yp := trans2 xx zz N6 N6 pat0 w6 (v 9).
Definition e0 := coh_ n_cell T3t T3ty (args [xx; zz; N6; w6; Y0; Yp; v 9; wh0; ul0]).
Example e0_ok : checks UA e0 (eqv T6u Y0 (v 9)) = true. Proof. vm_compute. reflexivity. Qed.
Definition e0' := coh_ n_cell I3t I3ty (args [xx; zz; N6; w6; Y0; v 9; e0]).
(* the move of (nat) at its component at s, back: F[9 ↦ Y0] ≡ F *)
Definition Dk2 := extend (extend UA T6u) (eqv T6u (v 9) (v 11)).
Definition A2 := eqv Cu (Fu (sub11 (fun j => if Nat.eqb j 9 then v 11 else v j))) (Fu (ids 11)).
Definition cu0 := via n_cell false Dk2 [12] A2 Pm (eqv (arr star (v 0) (v 1)) (v 2) (v 2)) (args [CX0; CX1; Fu (ids 11)]) (ids 13).
Example cu0_ok : checks Dk2 cu0 A2 = true. Proof. vm_compute. reflexivity. Qed.
Definition C0 := subst_tm cu0 (sub_extend (sub_extend (ids 11) Y0) e0').
(* the dependent move: over Dd, F[8 ↦ a8', 9 ↦ a9'] ≡ F, contracting k5 and k6 *)
Definition Pc := context (K := name) [star; star; Mz; Mz; eqv Mz (v 2) (v 3)].
Definition Bc := eqv Mz (v 2) (v 3).
Definition rc := args [CX0; CX1; Fu (sub11 (fun j => if Nat.eqb j 9 then Y0 else v j)); Fu (ids 11); C0].
Definition cdep := via n_cell false Dd [12; 14] Ad Pc Bc rc (ids 15).
Example cdep_ok : checks Dd cdep Ad = true. Proof. vm_compute. reflexivity. Qed.
(* the image of (nat-β) *)
Definition su := match result nbr with eqv _ (former _ _ s) _ => s | _ => sub_empty end.
Definition pu := match result nbr with eqv _ _ p => p | _ => dflt end.
Definition Dres := map_ty D4 (result nbr).
Definition sD := match Dres with eqv _ _ (former _ _ s) => s | _ => sub_empty end.
Example Dres_shape : match Dres with eqv _ q (former k ix _) => eqb_tm name (same_name name T) q pu && eqb_data name (same_name name T) ix nbix | _ => false end = true. Proof. vm_compute. reflexivity. Qed.
Definition pol (A : Ty name) := match A with eqv (arr star x y) f g => (x, y, f, g) | _ => (dflt, dflt, dflt, dflt) end.
Definition k5v := let '(x, y, f, g) := pol (subst_ty T5 su) in ii x y f g (sub_lookup su 8).
Definition sY := sub_extend (sub_extend (sub_extend su (sub_lookup sD 8)) k5v) (sub_lookup sD 9).
Definition Ys := subst_tm Y sY.
Definition k6v := let '(x, y, f, g) := pol (subst_ty T6' sY) in ii x y f g Ys.
(* the D-arguments are the doubly inverted components *)
Example sD_is : (let '(x, y, f, g) := pol (subst_ty T6' sY) in eqb_tm name (same_name name T) (invm x y g f (invm x y f g Ys)) (sub_lookup sD 9))
  && (let '(x, y, f, g) := pol (subst_ty T5 su) in eqb_tm name (same_name name T) (invm x y g f (invm x y f g (sub_lookup su 8))) (sub_lookup sD 8)) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cd := subst_tm cdep (sub_extend (sub_extend (sub_extend (sub_extend su (sub_lookup sD 8)) k5v) (sub_lookup sD 9)) k6v).
Definition ub' := former (natb 1) nbix (ids (len (arity nbr))).
Definition CuB := match result nbr with eqv (arr star x y) _ _ => (x, y) | _ => (dflt, dflt) end.
Definition img_nb := invm (fst CuB) (snd CuB) (Fu sD) pu (trans2 (fst CuB) (snd CuB) (Fu sD) (Fu su) cd pu ub').
Example nat_beta_dual : checks (map_ctx D4 (arity nbr)) img_nb Dres = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the row's own cell, and its inverse without the move *)
Example nat_beta_plain_wrong : checks (map_ctx D4 (arity nbr)) ub' Dres = false. Proof. vm_compute. reflexivity. Qed.
Example nat_beta_inverted_wrong : checks (map_ctx D4 (arity nbr)) (invm (fst CuB) (snd CuB) (Fu su) pu ub') Dres = false. Proof. vm_compute. reflexivity. Qed.
