(* The D-images of the structure formers by one construction (S129;
   notes/comparing-translations.md §§2, 3, and the case of §6 where the base of each ≡ or →
   type is the same on both sides, which is all that is built here (the case where it moves,
   with comparisons the other way, is not); notes/structures-duality-d.md §3).

   For a head F with arity Δ and result R, and F′ the head at the dual index with Δ′, R′:
   Δ̂ lists each entry x of Δ as x : DA, and, where DA and A′ differ, also x′ : A′ and
   x̂ : T_A(x) ≡ x′ ([step]). T_A transports along the comparisons of the ends of A
   ([tdata], [trans]): at ≡ with the inverse when D exchanged the ends and A′ did not, at →
   with the ends in order. The comparison t̂ of a term is by recursion on t ([cmp]): x̂ at a
   variable, refl where the two readings agree, and F̂ at the comparisons of the arguments at a
   head, for raw coherences too. Contracting all x̂ leaves DΔ, with κ ([make_gen]). The image
   is T_R⁻¹(F′[e]) at κ; F̂ is one term of the second form over Δ̂ whose value at κ is the
   cancellation T_R(T_R⁻¹(y)) ≡ y (one coherence, [cancel], [cancelA]), or refl where DR and R′
   agree, for a structure head,
   and a coherence of the first form for a coherence head. [level f] iterates this f times,
   starting from images that are the identity, so that heads inside arities and results get
   their images first.

   The construction is computed, not proved: each Example below checks with the kernel's
   checker that D, with these images, sends the row of a head over its arity to a term of the
   dual type ([svD] of Core/StructuresDualSurvey.v). The rows checked here are a sample, at four
   levels of [level]. Core/StructuresDualGeneralTable.v computes each comparison once, with a
   table, and checks the survey's rows there. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.Cells Core.StructuresExamples Core.StructuresDualExamples Core.StructuresDualBeta Core.StructuresDualSurvey.
Import ListNotations.
Open Scope bool_scope.
Definition eqt := eqb_tm name (same_name name T).
Definition eqT := eqb_ty name (same_name name T).
Definition cc (P : Ctx name) (B : Ty name) (s : Sub name) : Tm name := coh_ n_cell P B s.
(* generic coherences over a type M *)
Definition npo (M : Ty name) := len (poles M).
Definition Gm (M : Ty name) := generic M.
Definition bd (M : Ty name) := boundary M.
Definition ext_all (G : Ctx name) (As : list (Ty name)) := fold_left extend As G.
Definition withb (M : Ty name) (ts : list (Tm name)) := fold_left (@sub_extend name) ts (bd M).
Definition W (M : Ty name) i : Tm name := var (npo M + i).
Definition inv_ M a b c := let G := Gm M in
  cc (ext_all (poles M) [G; G; eqv G (W M 0) (W M 1)]) (eqv G (W M 1) (W M 0)) (withb M [a; b; c]).
Definition c3 M a b c d p q r := let G := Gm M in
  cc (ext_all (poles M) [G; G; G; G; eqv G (W M 0) (W M 1); eqv G (W M 1) (W M 2); eqv G (W M 2) (W M 3)]) (eqv G (W M 0) (W M 3)) (withb M [a; b; c; d; p; q; r]).
Definition rfl (M : Ty name) (a : Tm name) : Tm name := refl_ n_cell M a.
(* transport along the comparisons cu : Du ≡ u′, cw : Dw ≡ w′ of the ends; crossed when D
   exchanged the ends of the entry and the dual row did not *)
Definition fwdT (cr : bool) M Du Dw u' w' cu cw y :=
  c3 M u' Du Dw w' (inv_ M Du u' cu) (if cr then inv_ M Dw Du y else y) cw.
Definition backT (cr : bool) M Du Dw u' w' cu cw z :=
  let t := c3 M Du u' w' Dw cu z (inv_ M Dw w' cw) in if cr then inv_ M Du Dw t else t.
(* the same at a directed cell y : Du → Dw (not crossed) *)
Definition fwdA M Du Dw u' w' cu cw y := let G := Gm M in let w i := W M i in
  cc (ext_all (poles M) [G; G; G; G; eqv G (w 0) (w 1); eqv G (w 2) (w 3); arr G (w 0) (w 2)]) (arr G (w 1) (w 3)) (withb M [Du; u'; Dw; w'; cu; cw; y]).
Definition backA M Du Dw u' w' cu cw z := let G := Gm M in let w i := W M i in
  cc (ext_all (poles M) [G; G; G; G; eqv G (w 0) (w 1); eqv G (w 2) (w 3); arr G (w 1) (w 3)]) (arr G (w 0) (w 2)) (withb M [Du; u'; Dw; w'; cu; cw; z]).
Definition cancelA M Du Dw u' w' cu cw z := let G := Gm M in let w i := W M i in
  let Cn := ext_all (poles M) [G; G; G; G; eqv G (w 0) (w 1); eqv G (w 2) (w 3); arr G (w 1) (w 3)] in
  cc Cn (eqv (arr G (w 1) (w 3)) (fwdA G (w 0) (w 2) (w 1) (w 3) (w 4) (w 5) (backA G (w 0) (w 2) (w 1) (w 3) (w 4) (w 5) (w 6))) (w 6))
    (withb M [Du; u'; Dw; w'; cu; cw; z]).
(* the cancellation T(T⁻¹(z)) ≡ z, one coherence of the first form *)
Definition cancel (cr : bool) M Du Dw u' w' cu cw z :=
  let G := Gm M in let w i := W M i in
  let Cn := ext_all (poles M) [G; G; G; G; eqv G (w 0) (w 1); eqv G (w 2) (w 3); eqv G (w 1) (w 3)] in
  cc Cn (eqv (eqv G (w 1) (w 3)) (fwdT cr G (w 0) (w 2) (w 1) (w 3) (w 4) (w 5) (backT cr G (w 0) (w 2) (w 1) (w 3) (w 4) (w 5) (w 6))) (w 6))
    (withb M [Du; u'; Dw; w'; cu; cw; z]).
Example cancel_shape : let M := arr star (v 0) (v 1) in
  checks (ext_all (context (K := name) [star; star]) [M; M; M; M; eqv M (v 2) (v 3); eqv M (v 4) (v 5); eqv M (v 3) (v 5)])
    (cancel true M (v 2) (v 4) (v 3) (v 5) (v 6) (v 7) (v 8)) (eqv (eqv M (v 3) (v 5)) (fwdT true M (v 2) (v 4) (v 3) (v 5) (v 6) (v 7) (backT true M (v 2) (v 4) (v 3) (v 5) (v 6) (v 7) (v 8))) (v 8)) = true.
Proof. vm_compute. reflexivity. Qed.
Fixpoint sub_terms (s : Sub name) : list (Tm name) := match s with sub_empty => [] | sub_extend s t => sub_terms s ++ [t] end.
(* sizes, for the fuels: the recursions of [cmp], [tdata] and [trans] go to strict parts of their
   inputs; for [ty_of2] the size is only a choice, not shown to suffice *)
Fixpoint szY (A : Ty name) : nat := match A with star => 1 | arrg B t u _ | eqv B t u => S (szY B + szT t + szT u) end
with szT (t : Tm name) : nat := match t with var _ => 1 | coh G A s => S (szC G + szY A + szS s) | former _ d s => S (szD d + szS s) end
with szC (G : Ctx name) : nat := match G with empty => 1 | extend G A => S (szC G + szY A) end
with szS (s : Sub name) : nat := match s with sub_empty => 1 | sub_extend s t => S (szS s + szT t) end
with szD (d : Data name) : nat := match d with d_nil => 1 | d_ctx G _ d => S (szC G + szD d) | d_ty A d => S (szY A + szD d)
  | d_tm t d => S (szT t + szD d) | d_sub s d => S (szS s + szD d) end.
Definition ty_of2 (G : Ctx name) t := infer name T (check_premises name T (szC G + szT t)) G t.
(* the comparison of a head at its indexes: Δ̂, F̂ over Δ̂, the layout (x_i, and x′_i, x̂_i
   where tripled), and the image over DΔ *)
Record hat := { h_ctx : Ctx name; h_term : Tm name; h_lay : list (nat * option (nat * nat)); h_img : Tm name }.
Section Build.
Variable Dm : @table_map name name.
Variable H : Tm name -> Tm name -> option hat.
Definition Dt t := map_tm Dm t. Definition DT A := map_ty Dm A.
(* the state of Δ̂ during its construction *)
Record st := { s_G : Ctx name; s_D : Sub name; s_P : Sub name; s_hats : list (option (Tm name)); s_marks : list nat; s_lay : list (nat * option (nat * nat)) }.
Fixpoint cmp (f : nat) (q : st) (t0 t0' : Tm name) : option (Tm name) :=
  let Dside := subst_tm (Dt t0) (s_D q) in let Pside := subst_tm t0' (s_P q) in
  match f with 0 => None | S f =>
  match t0, t0' with
  | var i, var j => if Nat.eqb i j then match nth i (s_hats q) None with
      | Some h => Some h
      | None => match ty_of2 (s_G q) Dside with Some B => Some (rfl B Dside) | None => None end end else None
  | former _ _ s, former _ _ s' | coh _ _ s, coh _ _ s' =>
      if eqt Dside Pside then match ty_of2 (s_G q) Dside with Some B => Some (rfl B Dside) | None => None end else
      let hd t := match t with former k a _ => former k a sub_empty | coh D A _ => coh D A sub_empty | t => t end in
      match H (hd t0) (hd t0') with None => None | Some h =>
        let fix inst (l : list (nat * option (nat * nat))) (ss ss' : list (Tm name)) (acc : Sub name) :=
          match l, ss, ss' with
          | [], _, _ => Some acc
          | (_, None) :: l, x :: ss, x' :: ss' => if eqt (subst_tm (Dt x) (s_D q)) (subst_tm x' (s_P q)) then inst l ss ss' (sub_extend acc (subst_tm (Dt x) (s_D q))) else None
          | (_, Some _) :: l, x :: ss, x' :: ss' => match cmp f q x x' with
              | Some c => inst l ss ss' (sub_extend (sub_extend (sub_extend acc (subst_tm (Dt x) (s_D q))) (subst_tm x' (s_P q))) c)
              | None => None end
          | _, _, _ => None end in
        match inst (h_lay h) (sub_terms s) (sub_terms s') sub_empty with Some r => Some (subst_tm (h_term h) r) | None => None end end
  | _, _ => None end end.
(* transport at a type, forward (D side to dual side) or back *)
(* the data of the transport at a cell type: base M, crossed or not, the D-side ends Du, Dw
   (the type of a D-side cell is Du ≡ Dw, or Dw ≡ Du when crossed), the dual-side ends u′, w′
   in the order of A′, and the comparisons cu : Du ≡ u′, cw : Dw ≡ w′. The ends of A′ are paired
   with those of D(A0) in order if the comparisons exist so, else crossed. *)
Definition tdata (f : nat) (q : st) (A0 A' : Ty name) : option (bool * Ty name * bool * Tm name * Tm name * Tm name * Tm name * Tm name * Tm name) :=
  let AD := subst_ty (DT A0) (s_D q) in
  let go (dir : bool) (M0 : Ty name) (u0 w0 : Tm name) (M0' : Ty name) (u0' w0' : Tm name) : option (bool * Ty name * bool * Tm name * Tm name * Tm name * Tm name * Tm name * Tm name) :=
      let M := subst_ty (DT M0) (s_D q) in let M' := subst_ty M0' (s_P q) in
      if negb (eqT M M') then None else
      let Du0 := subst_tm (Dt u0) (s_D q) in
      let p := match AD with eqv _ p _ | arrg _ p _ _ => p | _ => dflt end in
      let '(a0, b0) := if eqt p Du0 then (u0, w0) else (w0, u0) in
      let Da := subst_tm (Dt a0) (s_D q) in let Db := subst_tm (Dt b0) (s_D q) in
      let u' := subst_tm u0' (s_P q) in let w' := subst_tm w0' (s_P q) in
      match cmp f q a0 u0', cmp f q b0 w0' with
      | Some ca, Some cb => Some (dir, M, false, Da, Db, u', w', ca, cb)
      | _, _ => if dir then None else match cmp f q b0 u0', cmp f q a0 w0' with
          | Some cb, Some ca => Some (dir, M, true, Db, Da, u', w', cb, ca)
          | _, _ => None end end in
  match A0, A' with
  | eqv M0 u0 w0, eqv M0' u0' w0' => go false M0 u0 w0 M0' u0' w0'
  | arrg M0 u0 w0 0, arrg M0' u0' w0' 0 => go true M0 u0 w0 M0' u0' w0'
  | _, _ => None end.
(* transport at a type, forward (D side to dual side) or back *)
Definition trans (f : nat) (q : st) (back : bool) (A0 A' : Ty name) (y : Tm name) : option (Tm name) :=
  let AD := subst_ty (DT A0) (s_D q) in let AP := subst_ty A' (s_P q) in
  if eqT AD AP then Some y else
  match tdata f q A0 A' with
  | Some (false, M, cr, Du, Dw, u', w', cu, cw) => Some (if back then backT cr M Du Dw u' w' cu cw y else fwdT cr M Du Dw u' w' cu cw y)
  | Some (true, M, _, Du, Dw, u', w', cu, cw) => Some (if back then backA M Du Dw u' w' cu cw y else fwdA M Du Dw u' w' cu cw y)
  | None => None end.
Definition entryT (G : Ctx name) i := match lookup G i with Some A => A | None => star end.
(* add entry i of Δ0 (and of Δ′) to Δ̂ *)
Definition step (q : st) (A0 A' : Ty name) : option st :=
  let G := s_G q in let x := len G in
  let AD := subst_ty (DT A0) (s_D q) in let AP := subst_ty A' (s_P q) in
  if eqT AD AP then Some {| s_G := extend G AD; s_D := sub_extend (s_D q) (var x); s_P := sub_extend (s_P q) (var x);
                              s_hats := s_hats q ++ [None]; s_marks := s_marks q; s_lay := s_lay q ++ [(x, None)] |}
  else
    match trans (S (szY A0)) q false A0 A' (var x) with None => None | Some Tx =>
      Some {| s_G := extend (extend (extend G AD) AP) (eqv AP Tx (var (S x)));
              s_D := sub_extend (s_D q) (var x); s_P := sub_extend (s_P q) (var (S x));
              s_hats := s_hats q ++ [Some (var (S (S x)))]; s_marks := s_marks q ++ [S (S x)];
              s_lay := s_lay q ++ [(x, Some (S x, S (S x)))] |} end.
Fixpoint steps (q : st) (n i : nat) (D0 D' : Ctx name) : option st := match n with 0 => Some q | S n =>
  match step q (entryT D0 i) (entryT D' i) with Some q => steps q n (S i) D0 D' | None => None end end.
Definition is_coh (k : name) := match k with n_cell _ => true | _ => false end.
(* the comparison of a head: Δ0, R0 at the index, Δ′, R′ at the dual index; [F'] the head at
   the dual index applied; [img0] the D-image over DΔ0 when it is fixed (coherences), else the
   image is T_R⁻¹(F′[e]) *)
Definition make_gen (D0 : Ctx name) (R0 : Ty name) (D' : Ctx name) (R' : Ty name) (F' : Sub name -> Tm name) (fixed : option (Tm name)) : option hat :=
    let n := len D0 in
    let q0 := {| s_G := empty; s_D := sub_empty; s_P := sub_empty; s_hats := []; s_marks := []; s_lay := [] |} in
    match steps q0 n 0 D0 D' with None => None | Some q =>
      let F' := F' (s_P q) in
      let RD := subst_ty (DT R0) (s_D q) in let RP := subst_ty R' (s_P q) in
      match contraction n_cell (marked (s_marks q)) (s_G q) with None => None | Some (G0, kap, _) =>
        match (match fixed with Some t => Some t | None => option_map (fun b => subst_tm b kap) (trans (S (szY R0)) q true R0 R' F') end) with None => None | Some img =>
          match trans (S (szY R0)) q false R0 R' (subst_tm img (s_D q)) with None => None | Some lhs =>
            let A := eqv RP lhs F' in
            let Ak := subst_ty A kap in
            let val := match fixed with Some _ => cc G0 Ak (ids (len G0)) | None =>
              if eqT RD RP then rfl (subst_ty RP kap) (subst_tm F' kap) else
              match tdata (S (szY R0)) q R0 R' with
              | Some (dir, M, cr, Du, Dw, u', w', cu, cw) => let k t := subst_tm t kap in
                  (if dir then cancelA (subst_ty M kap) (k Du) (k Dw) (k u') (k w') (k cu) (k cw) (k F')
                   else cancel cr (subst_ty M kap) (k Du) (k Dw) (k u') (k w') (k cu) (k cw) (k F'))
              | None => dflt end end in
            let RPk := subst_ty RP kap in
            let Pc := ext_all (poles RP) [Gm RP; Gm RP; eqv (Gm RP) (W RP 0) (W RP 1)] in
            let Bc := eqv (Gm RP) (W RP 0) (W RP 1) in
            let rc := withb RPk [subst_tm lhs kap; subst_tm F' kap; val] in
            Some {| h_ctx := s_G q; h_term := via n_cell false (s_G q) (s_marks q) A Pc Bc rc (ids (len (s_G q))); h_lay := s_lay q; h_img := img |}
          end end end end.
Definition make (t t' : Tm name) : option hat := match t, t' with
  | former k ix0 _, former _ ix _ => match term_rows name T k ix0, term_rows name T k ix with
      | Some r0, Some r' => make_gen (arity r0) (result r0) (arity r') (result r') (former k ix)
          (if is_coh k then Some (Dt (former k ix0 (ids (len (arity r0))))) else None)
      | _, _ => None end
  | coh D0 A0 _, coh D' A' _ => make_gen D0 A0 D' A' (coh D' A') (Some (Dt (coh D0 A0 (ids (len D0)))))
  | _, _ => None end.
End Build.
Definition img_of (H : Tm name -> Tm name -> option hat) (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure _, Some r => match H (former k ix0 sub_empty) (former k ix sub_empty) with Some h => Some (len (arity r), h_img h) | None => Some (len (arity r), dflt) end
  | _, _ => None end.
Definition img0 (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with structure _, Some r => Some (len (arity r), former k ix (ids (len (arity r)))) | _, _ => None end.
Fixpoint level (f : nat) : (@table_map name name) * (Tm name -> Tm name -> option hat) := match f with
  | 0 => (dual n_cell T name_of img0, fun _ _ => None)
  | S f => let '(Dp, Hp) := level f in let H := make Dp Hp in (dual n_cell T name_of (img_of H), H) end.
Definition DG f := fst (level f).
Definition svG f k ix := svD (DG f) k ix.
Definition gen_ok k ix := svG 4 k ix = (true, true).
(* (nat) at ℕ over P → B, the lift cell at s of ℕ (which needs a move), (nat-β) at P → B
   (depth 2) and at the interval, the lift cell at the interval's cell, and (unit-β) *)
Example nat_PB_gen : gen_ok (nat_ 1) (cix Enat CPB). Proof. vm_compute. reflexivity. Qed.
Example lift_s_gen : gen_ok (lc true 1 3) (sig Enat). Proof. vm_compute. reflexivity. Qed.
Example nat_beta_PB_gen : gen_ok (natb 1) (cix Enat CPB). Proof. vm_compute. reflexivity. Qed.
Example nat_beta_r_gen : gen_ok (natb 1) (nat_head 1 Er 4 rty). Proof. vm_compute. reflexivity. Qed.
Example lift_r_gen : gen_ok (lc true 1 4) (sig Er). Proof. vm_compute. reflexivity. Qed.
Example unit_beta_gen : gen_ok (n_st (mk_st s_unit_beta true 1 0)) StructuresExamples.uix. Proof. vm_compute. reflexivity. Qed.
(* the identity images (level 0) do not have the dual type there *)
Example level0_wrong : map (fun p => svG 0 (fst p) (snd p)) [(lc true 1 3, sig Enat); (natb 1, cix Enat CPB)] = [(true, false); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(* The order of comparing-translations §3 on heads with their indexes: G at j comes before F
   at i when G at j occurs in the arity or the result of the row of F at i. [rank] is the
   length of the longest chain below, and None if the fuel runs out, so a cycle is None. *)
Fixpoint occ_ty (A : Ty name) : list (name * Data name) := match A with
  | star => [] | arrg B t u _ | eqv B t u => occ_ty B ++ occ_tm t ++ occ_tm u end
with occ_tm (t : Tm name) : list (name * Data name) := match t with
  | var _ => [] | coh _ _ s => occ_sub s | former k ix s => (k, ix) :: occ_sub s end
with occ_sub (s : Sub name) : list (name * Data name) := match s with sub_empty => [] | sub_extend s t => occ_sub s ++ occ_tm t end.
Fixpoint occ_ctx (G : Ctx name) := match G with empty => [] | extend G A => occ_ctx G ++ occ_ty A end.
Definition children (k : name) (ix : Data name) := match term_rows name T k ix with
  | Some r => occ_ctx (arity r) ++ occ_ty (result r) | None => [] end.
Fixpoint rank (f : nat) (k : name) (ix : Data name) : option nat := match f with 0 => None | S f =>
  fold_left (fun acc p => match acc, rank f (fst p) (snd p) with Some a, Some b => Some (Nat.max a (S b)) | _, _ => None end) (children k ix) (Some 0) end.
(* over the 38 rows of the survey, the order on heads that occur as formers in arities and
   results (not inside indexes, nor in the context and type of a raw coherence) has no cycle
   within the fuel; its chains have length at most 6 *)
Example order_ok : map (fun p => rank 12 (fst p) (snd p)) (Linv ++ Lmv ++ Llast ++ [(lc true 1 2, sig Enat)]) =
  [Some 2; Some 2; Some 2; Some 2; Some 2; Some 2; Some 2; Some 0; Some 0; Some 3; Some 3; Some 3; Some 3; Some 3; Some 5; Some 5; Some 5; Some 5;
   Some 4; Some 3; Some 4; Some 6; Some 3; Some 4; Some 4; Some 4; Some 4; Some 6; Some 2; Some 2; Some 4; Some 4; Some 6; Some 3; Some 4; Some 5; Some 6; Some 2].
Proof. vm_compute. reflexivity. Qed.
