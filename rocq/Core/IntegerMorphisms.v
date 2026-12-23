(* Morphisms out of ℤ, the first structure with a point z : O → ℤ and a map suc with a left and
   a right inverse (`Z_sig` of Core/CircleExamples.v; O is any object).

     [cells_usual]  the raw component of a morphism h : σ → τ at the two cells is the usual one:
                    (a ; b) ; h ≡ h ; (a′ ; b′) from the components at a and b, and 1 ; h ≡ h ; 1
     [fused]        [σ] ; h ≡ [τ] for a morphism h
     [fused_suc]    what this cell is after suc
     [mor_args]     h : ℤ → X with z ; h ≡ x₀ and u : suc ; h ≡ h is a morphism to the structure
                    (X, x₀, 1, 1, 1). Its component at the right inverse comes from
                    Core/FullyFaithful.v, so both cells hold ([CE])
     [mor_fused], [mor_suc]   the first two results for it
   The maps into X are to the structure with successor 1; the general target is the same proof. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.FullyFaithful.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 1. Morphisms of structures of Z_sig: components in the usual form.
   ps = [O]; sg = [X; z; s; l; r; ls; sr]; hs = [h; hz; hs; hl; hr; ..] *)
Definition ZS := Z_sig.
Definition srZ k := if Nat.eqb k 2 then v 0 else v 1.
Definition srcZ k (ps sg : list (Tm name)) := if Nat.eqb k 2 then nt ps 0 else nt sg 0.
Definition pZ k (ps sg : list (Tm name)) : map_ := let X := nt sg 0 in let x := mp (srcZ k ps sg) X (nt sg (k - 1)) in if Nat.eqb k 2 then x else cmp (id_ X) x.
Definition onZ n ps sg := map (fun t => subst_tm t (list_sub (ps ++ sg))) (ones 1 ZS n).
Definition FZ k (ps sg ta hs : list (Tm name)) : eq_ := let F := srcZ k ps sg in let m := k - 1 in let E0 := Brep.take k ZS in let p := pZ k ps sg in
  let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in
  eqn F (nt ta 0) (along n_st 1 E0 (into_tau 1 E0 (srZ k) 1) (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (tm p)) (tm (cmp p h))
    (carried n_st n_cell 1 E0 (srZ k) 1 (ps ++ firstn m sg) (firstn m ta) (firstn m hs) (tm p) (onZ k ps sg)).
(* z ; h ≡ z′ and s ; h ≡ h ; s′ *)
Definition tgZ k (ps sg ta hs : list (Tm name)) : map_ := let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in let x' := mp (if Nat.eqb k 2 then nt ps 0 else nt ta 0) (nt ta 0) (nt ta (k - 1)) in if Nat.eqb k 2 then x' else cmp h x'.
Definition stZ k (ps sg ta hs : list (Tm name)) : eq_ := let h := mp (nt sg 0) (nt ta 0) (nt hs 0) in let x := mp (srcZ k ps sg) (nt sg 0) (nt sg (k - 1)) in
  if Nat.eqb k 2 then rfl (nt ps 0) (nt ta 0) (tm (cmp x h)) else turn (post_ (one_l x) h).
Definition uZ k ps sg ta hs : eq_ := let c := FZ k ps sg ta hs in path (stZ k ps sg ta hs) [turn c; eqn (from c) (to c) (lhs c) (tm (tgZ k ps sg ta hs)) (nt hs (k - 1))].
Definition rawZ k ps sg ta hs (u : eq_) : Tm name := pf (path (FZ k ps sg ta hs) [turn (stZ k ps sg ta hs); u]).
Definition ZM n := fold_left (@extend name) (map (fun i => mor_ty n_st n_cell Kernel.bare_same Kernel.multimap 1 ZS 8 (1 + i)) (seq 0 n)) (instantiate (Brep.take 8 ZS) 1 (ids 1) (Brep.take 8 ZS)).
(* The cells at 6 (l ; s ≡ 1) and 7 (s ; r ≡ 1). [p] is the cell of σ carried by 1 *)
Definition fsZ e := if Nat.eqb e 6 then (4, 3) else (3, 5).
Definition oZ (sg : list (Tm name)) k := let X := nt sg 0 in mp X X (nt sg (k - 1)).
Section CellZ.
Context (e : nat) (sg ta : list (Tm name)) (h0 : Tm name).
Let X := nt sg 0. Let X' := nt ta 0. Let h := mp X X' h0. Let a := oZ sg (fst (fsZ e)). Let b := oZ sg (snd (fsZ e)). Let a' := oZ ta (fst (fsZ e)). Let b' := oZ ta (snd (fsZ e)).
Definition pcZ (p : Tm name) : eq_ := eqn X X (tm (cmp (id_ X) (cmp a b))) (tm (cmp (id_ X) (id_ X))) p.
Definition celZ (p : Tm name) : eq_ := path (turn (one_l (cmp a b))) [pcZ p; one_l (id_ X)].
Definition lefZ (us : nat -> eq_ (K := name)) : eq_ := path (assoc a b h) [pre_ a (us (snd (fsZ e))); turn (assoc a h b'); post_ (us (fst (fsZ e))) b'; assoc h a' b'].
Definition rigZ : eq_ := path (one_l h) [turn (one_r h)].
Definition nicZ (us : nat -> eq_ (K := name)) (p : Tm name) : eq_ := let c := post_ (celZ p) h in let l := lefZ us in
  eqn X X' (rhs l) (rhs rigZ) (cv X X' (lhs c) (rhs c) (pf c) (rhs l) (pf l) (rhs rigZ) (pf rigZ)).
(* the cells of σ and τ *)
Definition ceZ := eqn X X (tm (cmp a b)) (unit_ star X) (nt sg (e - 1)).
Definition ceZ' := eqn X' X' (tm (cmp a' b')) (unit_ star X') (nt ta (e - 1)).
End CellZ.
Definition whK (h : map_ (K := name)) (c : eq_ (K := name)) := subst_tm (WN (v 4) (v 5) (v 6)) (list_sub [dom h; cod_ h; tm h; to c; lhs c; rhs c; pf c]).
Definition ASZ e := match lookup ZS e with Some A => A | None => star end.
(* the raw component at p over E₀, p, τ, h *)
Definition BpZ e := eq_ty (pcZ e (Row 1 7) (v e)).
Definition genZ e := let m := e - 1 in (Row 1 m, Row (S e) m, Row (S e + m) m).
Definition rawcZ e : Tm name := former (n_st (mk_st s_nat true 1 0)) (raw_head 1 ZS e (ASZ e)) (list_sub (v 0 :: (let '(s, t, h) := genZ e in s ++ t ++ h) ++ [v e])).
Definition usZ e k := let '(s, t, h) := genZ e in uZ k [v 0] s t h.
Definition nicg e : eq_ := let '(s, t, h) := genZ e in nicZ e s t (nt h 0) (usZ e) (v e).
Definition CZ e : Ty name := let n := nicg e in eqv (eq_ty n) (rawcZ e) (pf n).
(* the usual component of 1 at an operation: s ; 1 ≡ s ≡ 1 ; s *)
Definition can_op (s : map_ (K := name)) : eq_ (K := name) := path (one_r s) [turn (one_l s)].
Definition FZ_beta k := let E0 := Brep.take k ZS in
  former (n_st (mk_st s_nat_beta true 1 0)) (d_ctx E0 [] (d_ctx (extend E0 (arr star (srZ k) (v 1))) [] (d_sub (ids k) (d_ty (carried_C n_st 1 E0 (srZ k) 1) d_nil)))).
Definition sg7 := Row 1 7. Definition ps1 := [v 0].
Definition onS_ n := ones 1 ZS n.
Definition u1Z k := uZ k ps1 sg7 sg7 (onS_ 6).
Definition uf1Z k := let p := tm (pZ k ps1 sg7) in let E0 := Brep.take k ZS in let F := v 1 in let c := FZ k ps1 sg7 sg7 (onS_ 6) in let o := nt (onS_ 6) (k - 1) in
  let base := then_one n_cell F (v 1) (along n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) (Row 1 (k - 1)) (ones 1 ZS k) p) p (along_one n_st 1 E0 (into_tau 1 E0 F 1) (Row 0 k) p) in
  let s := mpv 0 1 2 in let xs := cmp (id_ (v 0)) s in let i1 := tm (cmp xs (id_ (v 1))) in
  let c' := eqvv 0 1 (v 3) i1 5 in let o' := eqvv 0 1 (v 3) (tm xs) 4 in let R := path (turn (post_ (one_l s) (id_ (v 1)))) [turn c'; o'] in
  under [star; star; ob 0 1; ob 0 1; eq_ty o'; eq_ty c'; eqv (eq_ty c') (v 5) (then_one n_cell (v 0) (v 1) (v 3) (tm xs) (v 4))] (eq_ty R) (pf R) (pf (can_op s))
    [F; v 1; v k; lhs c; o; pf c; FZ_beta k (list_sub (Row 0 k ++ [p; base]))].
(* at h = 1 with the components of 1, both are p *)
Definition NBt : list (Tm name) -> Tm name := fun args => let i0 := id_ (K := name) (v 0) in let i1 := id_ (K := name) (v 1) in let i2 := id_ (K := name) (v 2) in let a := mpv 0 1 3 in let b := mpv 1 2 4 in let t := mpv 0 2 5 in let ab := cmp a b in let c := eqvv 0 2 (tm ab) (v 5) 6 in
  let ub := eqvv 1 2 (tm (cmp b i2)) (tm (cmp i1 b)) 7 in let ua := eqvv 0 1 (tm (cmp a i1)) (tm (cmp i0 a)) 9 in let rt := eqvv 0 2 (tm (cmp t i2)) (tm (cmp i0 t)) 11 in
  let l := path (assoc a b i2) [pre_ a ub; turn (assoc a i1 b); post_ ua b; assoc i0 a b] in let pc := post_ c i2 in
  let D := [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty c; eq_ty ub; eqv (eq_ty ub) (v 7) (pf (can_op b)); eq_ty ua; eqv (eq_ty ua) (v 9) (pf (can_op a)); eq_ty rt; eqv (eq_ty rt) (v 11) (pf (can_op t))] in
  let e := path (one_l ab) [c; turn (one_l t)] in
  under D (eq_ty e) (cv (v 0) (v 2) (lhs pc) (rhs pc) (pf pc) (rhs l) (pf l) (rhs rt) (pf rt)) (pf e) args.
Definition rig1 : list (Tm name) -> Tm name := fun args => let i := id_ (K := name) (v 0) in let r := path (one_l i) [turn (one_r i)] in under [star] (eq_ty r) (pf r) (pf (can_op i)) args.
Definition onC e := list_sub (Row 0 (S e) ++ Row 1 (e - 1) ++ onS_ e).
Definition baseZ e := let X := v 1 in let p := pcZ e sg7 (v e) in let c := celZ e sg7 (v e) in let i := id_ X in let a := oZ sg7 (fst (fsZ e)) in let b := oZ sg7 (snd (fsZ e)) in
  let n := se_ (nicg e) (Row 0 (S e) ++ Row 1 (e - 1) ++ onS_ e) in let r := rigZ sg7 sg7 (unit_ star X) in
  let nb := kn_beta 1 (raw_head 1 ZS e (ASZ e)) (Row 0 e ++ [v e]) in let k y := eqn (from p) (to p) (lhs p) (rhs p) y in let raw := k (subst_tm (rawcZ e) (onC e)) in
  let ol := one_l (cmp a b) in let o1 := one_l i in let q := cj ol o1 c in
  let ua := u1Z (fst (fsZ e)) in let ub := u1Z (snd (fsZ e)) in
  let stA := NBt [X; X; X; tm a; tm b; tm i; pf c; pf ub; uf1Z (snd (fsZ e)); pf ua; uf1Z (fst (fsZ e)); pf r; rig1 [X]] in
  ctr nb (csy n p (ctr stA (cj1 ol o1 p) n q p)) raw p n.
Definition RZg e := former (n_st (mk_st s_nat true 1 0)) (over_frame (Brep.take e ZS) (BpZ e) (CZ e)) (list_sub (Row 0 (S e) ++ Row (S e) (e - 1) ++ Row (S e + (e - 1)) (e - 1) ++ [baseZ e])).
Definition genctx e := let E0 := Brep.take e ZS in let m := e - 1 in let sh i := if Nat.eqb i 0 then v 0 else v (e + i) in
  let c1 := extend E0 (BpZ e) in let c2 := fold_left (@extend name) (map (fun i => subst_ty (ASZ (1 + i)) (list_sub (map sh (seq 0 (1 + i))))) (seq 0 m)) c1 in
  let mv i := v (if Nat.leb i m then i else S i) in
  fold_left (@extend name) (map (fun i => subst_ty (mor_ty n_st n_cell Kernel.bare_same Kernel.multimap 1 (Brep.take e ZS) e (1 + i)) (list_sub (map mv (seq 0 (e + m + i))))) (seq 0 m)) c2.
(* 2. Lifts out of the structure, and [σ] ; h ≡ [τ] *)
Definition Zf ps := at_head n_st s_form true 1 1 (sig_ix ZS) (list_sub ps).
Definition recZ ps sg := at_head n_st s_lift true 1 1 (sig_ix ZS) (list_sub (ps ++ sg)).
Definition rmZ ps sg := mp (Zf ps) (nt sg 0) (recZ ps sg).
Definition upsZ ps := map (fun j => at_head n_st (if Nat.eqb j 1 then s_form else s_gen) true 1 j (sig_ix ZS) (list_sub ps)) (seq 1 7).
Definition lcZ ps sg := map (fun j => at_head n_st (if Nat.eqb j 1 then s_lift else s_lift_cell) true 1 j (sig_ix ZS) (list_sub (ps ++ sg))) (seq 1 7).
Definition uniZ ps := usual_unit_at n_st n_cell Kernel.bare_same Kernel.multimap true 1 1 (sig_ix ZS) (list_sub ps).
Definition fusCZ := eqv (hom (Zf ps1) (v 8)) (tm (cmp (rmZ ps1 sg7) (mpv 1 8 15))) (recZ ps1 (Row 8 7)).
Definition fusI := d_ctx ZS [] (d_ty fusCZ d_nil).
Definition fusB := pf (one_r (rmZ ps1 sg7)).
Definition fusZ ps sg ta hs := eqn (Zf ps) (nt ta 0) (tm (cmp (rmZ ps sg) (mp (nt sg 0) (nt ta 0) (nt hs 0)))) (recZ ps ta)
  (subst_tm (former (n_st (mk_st s_nat true 1 0)) fusI (list_sub (Row 0 22 ++ [fusB]))) (list_sub (ps ++ sg ++ ta ++ hs))).
(* suc ; [σ] ≡ [σ] ; s_σ *)
Definition kZ ps sg k : eq_ := uZ k ps (upsZ ps) sg (lcZ ps sg).
(* the fused cell after suc *)
Definition ATr ps sg ta (h : map_) (phi us : eq_) : eq_ := let R := rmZ ps sg in let s := oZ (upsZ ps) 3 in
  path (turn (assoc s R h)) [post_ (kZ ps sg 3) h; path (assoc R (oZ sg 3) h) [pre_ R us; turn (assoc R h (oZ ta 3)); post_ phi (oZ ta 3)]; turn (kZ ps ta 3)].
Definition ATc := let phi := fusZ ps1 sg7 (Row 8 7) (Row 15 7) in let l := pre_ (oZ (upsZ ps1) 3) phi in
  eqv (eq_ty l) (pf l) (pf (ATr ps1 sg7 (Row 8 7) (mpv 1 8 15) phi (uZ 3 ps1 sg7 (Row 8 7) (Row 15 7)))).
Definition QQ1 : list (Tm name) -> Tm name := fun args => let F := mpv 0 1 3 in let s := mpv 1 2 4 in let i1 := id_ (K := name) (v 1) in let i2 := id_ (K := name) (v 2) in
  let ph := eqvv 0 1 (tm (cmp F i1)) (v 3) 5 in let u := eqvv 1 2 (tm (cmp s i2)) (tm (cmp i1 s)) 7 in
  let q := path (assoc F s i2) [pre_ F u; turn (assoc F i1 s); post_ ph s] in
  under [star; star; star; ob 0 1; ob 1 2; eq_ty ph; eqv (eq_ty ph) (v 5) (pf (one_r F)); eq_ty u; eqv (eq_ty u) (v 7) (pf (can_op s))] (eq_ty q) (pf q) (pf (one_r (cmp F s))) args.
Definition AT1 : list (Tm name) -> Tm name := fun args => let s := mpv 0 1 3 in let F := mpv 1 2 4 in let y := mpv 0 2 5 in let i2 := id_ (K := name) (v 2) in let k := eqvv 0 2 (tm (cmp s F)) (v 5) 6 in
  let Q := eqvv 0 2 (tm (cmp y i2)) (v 5) 7 in let ph := eqvv 1 2 (tm (cmp F i2)) (v 4) 9 in let l := pre_ s ph in let r := path (turn (assoc s F i2)) [post_ k i2; Q; turn k] in
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty k; eq_ty Q; eqv (eq_ty Q) (v 7) (pf (one_r y)); eq_ty ph; eqv (eq_ty ph) (v 9) (pf (one_r F))] (eq_ty l) (pf l) (pf r) args.
Definition ATb := let P := Zf ps1 in let R := rmZ ps1 sg7 in let s := oZ sg7 3 in let k := kZ ps1 sg7 3 in let phi := fusZ ps1 sg7 sg7 (onS_ 8) in
  let bt := former (n_st (mk_st s_nat_beta true 1 0)) fusI (list_sub (Row 0 8 ++ [fusB])) in let u := u1Z 3 in
  let q := path (assoc R s (id_ (v 1))) [pre_ R u; turn (assoc R (id_ (v 1)) s); post_ phi s] in
  AT1 [P; P; v 1; tm (oZ (upsZ ps1) 3); tm R; tm (cmp R s); pf k; pf q; QQ1 [P; v 1; v 1; tm R; tm s; pf phi; bt; pf u; uf1Z 3]; pf phi; bt].
Definition ATZ := former (n_st (mk_st s_nat true 1 0)) (d_ctx ZS [] (d_ty ATc d_nil)) (list_sub (Row 0 22 ++ [ATb])).
(* 3. h : ℤ → X with z ; h ≡ x₀ and suc ; h ≡ h is a morphism to X with the maps 1 *)
Definition ZO := Zf [v 0]. Definition ys := upsZ [v 0].
Definition MZl : list (Ty name) := [star; star; hom ZO (v 1); ob 0 1; eqv (ob 0 1) (comp (v 0) ZO (nt ys 1) (v 1) (v 2)) (v 3); eqv (hom ZO (v 1)) (comp ZO ZO (nt ys 2) (v 1) (v 2)) (v 2)].
Definition mh := mp ZO (v 1) (v 2). Definition mu := eqn ZO (v 1) (tm (cmp (oZ ys 3) mh)) (v 2) (v 5).
Definition ystr k := mp ZO ZO (nt ys (k - 1)).
Definition yls := eqn ZO ZO (tm (cmp (ystr 4) (ystr 3))) (unit_ star ZO) (nt ys 5). Definition ysr := eqn ZO ZO (tm (cmp (ystr 3) (ystr 5))) (unit_ star ZO) (nt ys 6).
Definition i1X := id_ (K := name) (v 1).
Definition taX x := [v 1; x; tm i1X; tm i1X; tm i1X; pf (one_l i1X); pf (one_l i1X)].
Definition m_l := path (turn (pre_ (ystr 4) mu)) [turn (assoc (ystr 4) (ystr 3) mh); post_ yls mh; one_l mh].
Definition Pr := path (turn (assoc (ystr 3) (ystr 5) mh)) [post_ ysr mh; one_l mh].
Definition m_K := path Pr [turn mu].
Definition urA := [ZO; ZO; tm (ystr 3); tm (ystr 4); tm (ystr 5); pf yls; pf ysr; v 1; tm (cmp (ystr 5) mh); v 2; pf m_K].
Definition m_r := eqn ZO (v 1) (tm (cmp (ystr 5) mh)) (v 2) (sub_ (pf ur_) urA).
Definition m_rt := sub_ urt urA.
Definition usM k := match k with 2 => eqn (v 0) (v 1) (comp (v 0) ZO (nt ys 1) (v 1) (v 2)) (v 3) (v 4) | 3 => path mu [turn (one_r mh)] | 4 => path m_l [turn (one_r mh)] | _ => path m_r [turn (one_r mh)] end.
Definition ops_ := let r k hs := rawZ k [v 0] ys (taX (v 3)) hs (usM k) in let a := [v 2] in let a := a ++ [r 2 a] in let a := a ++ [r 3 a] in let a := a ++ [r 4 a] in a ++ [r 5 a].
Definition uh k := uZ k [v 0] ys (taX (v 3)) ops_.
Definition uoZ k := let c := FZ k [v 0] ys (taX (v 3)) ops_ in let s := stZ k [v 0] ys (taX (v 3)) ops_ in let u := usM k in
  let S := eqvv 0 1 (v 2) (v 3) 4 in let C := eqvv 0 1 (v 5) (v 3) 6 in let U := eqvv 0 1 (v 2) (v 7) 8 in
  under [star; star; ob 0 1; ob 0 1; eq_ty S; ob 0 1; eq_ty C; ob 0 1; eq_ty U] (eq_ty U) (pf (path S [turn C; path C [turn S; U]])) (v 8) [from s; to s; lhs s; rhs s; pf s; lhs c; pf c; rhs u; pf u].
Definition MZ := ctx_of MZl.
(* Its components at the two cells: one lemma, with (l, s) or (s, r) for (a, b) *)
Definition CE : list (Tm name) -> Tm name := fun args =>
  let a := mpv 0 1 4 in let b := mpv 1 2 5 in let t := mpv 0 2 6 in let c i := eqvv 0 2 (tm (cmp a b)) (v 6) i in let h1 := mpv 2 3 10 in let h0 := mpv 1 3 11 in let h2 := mpv 0 3 13 in let i := id_ (K := name) (v 3) in
  let u := eqvv 1 3 (tm (cmp b h1)) (v 11) 12 in let e := eqvv 0 3 (tm (cmp t h1)) (v 13) 14 in let wb := eqvv 1 3 (tm (cmp b h1)) (tm (cmp h0 i)) 15 in let wa := eqvv 0 3 (tm (cmp a h0)) (tm (cmp h2 i)) 17 in
  let sa := path (path (turn (pre_ a u)) [turn (assoc a b h1); post_ (c 7) h1; e]) [turn (one_r h2)] in
  let D := [star; star; star; star; ob 0 1; ob 1 2; ob 0 2; eq_ty (c 7); eq_ty (c 7); eqv (eq_ty (c 7)) (v 8) (v 7); ob 2 3; ob 1 3; eq_ty u; ob 0 3; eq_ty e;
     eq_ty wb; eqv (eq_ty wb) (v 15) (pf (path u [turn (one_r h0)])); eq_ty wa; eqv (eq_ty wa) (v 17) (pf sa)] in
  let p := post_ (c 8) h1 in let l := path (assoc a b h1) [pre_ a wb; turn (assoc a h0 i); post_ wa i; assoc h2 i i] in let r := path e [turn (one_r h2)] in let q := pre_ h2 (one_l i) in
  under D (eq_ty q) (cv (v 0) (v 3) (lhs p) (rhs p) (pf p) (rhs l) (pf l) (rhs r) (pf r)) (pf q) args.
(* u from r ; h ≡ h with s ◃ that ≡ the composite *)
Definition HU : list (Tm name) -> Tm name := fun args => let e a b c := eqvv 0 1 (v a) (v b) c in
  let a := e 2 3 4 in let p := e 2 5 6 in let q := e 5 7 8 in let u := e 9 7 10 in let m := e 3 9 11 in let o := e 7 13 14 in
  let l := path u [o] in let r := path (path (turn m) [turn a; p; q]) [o] in
  under [star; star; ob 0 1; ob 0 1; eq_ty a; ob 0 1; eq_ty p; ob 0 1; eq_ty q; ob 0 1; eq_ty u; eq_ty m; eqv (eq_ty m) (v 11) (pf (path (path (turn a) [p; q]) [turn u])); ob 0 1; eq_ty o]
    (eq_ty l) (pf l) (pf r) args.
(* the kernel's 1 ◃ c, moved back by the units, is c *)
Definition oneK (c : eq_ (K := name)) : eq_ (K := name) := eqn (from c) (to c) (tm (cmp (id_ (from c)) (lhs_m c))) (tm (cmp (id_ (from c)) (rhs_m c))) (whK (id_ (from c)) c).
Definition HC (c : eq_ (K := name)) := let x := v 2 in let t := v 3 in let i := id_ (K := name) (v 0) in let k := eqvv 0 1 x t 4 in let w := eqvv 0 1 (tm (cmp i (mpv 0 1 2))) (tm (cmp i (mpv 0 1 3))) 5 in
  under [star; star; ob 0 1; ob 0 1; eq_ty k; eq_ty w; eqv (eq_ty w) (v 5) (pf (pre_ i k))] (eq_ty k) (pf (path (turn (one_l (mpv 0 1 2))) [w; one_l (mpv 0 1 3)])) (v 4)
    [from c; to c; lhs c; rhs c; pf c; pf (oneK c); WB (from c) (from c) (tm (id_ (from c))) (to c) (lhs c) (rhs c) (pf c)].
Definition ycl e := if Nat.eqb e 6 then yls else ysr.
Definition ycp e := celZ e ys (pf (oneK (ycl e))).
Definition hrS := turn (one_r mh).
Definition h3 := let a := assoc (ystr 3) (ystr 5) mh in let p := post_ ysr mh in let q := one_l mh in
  ctr (uoZ 3) (HU [ZO; v 1; lhs a; rhs a; pf a; rhs p; pf p; rhs q; pf q; lhs mu; pf mu; pf (pre_ (ystr 3) m_r); m_rt; rhs hrS; pf hrS]) (uh 3) (usM 3) (path (path (turn (pre_ (ystr 3) m_r)) [turn a; p; q]) [hrS]).
Definition CEa e := let six := Nat.eqb e 6 in let a := ystr (if six then 4 else 3) in let b := ystr (if six then 3 else 5) in let u := if six then mu else m_r in let c := ycl e in
  CE [ZO; ZO; ZO; v 1; tm a; tm b; unit_ star ZO; pf c; pf (ycp e); HC c; v 2; v 2; pf u; v 2; pf (one_l mh); pf (uh (if six then 3 else 5)); uoZ (if six then 3 else 5); pf (uh (if six then 4 else 3)); if six then uoZ 4 else h3].
Definition RZa e hs := let m := e - 1 in sub_ (RZg e) (v 0 :: firstn m ys ++ [pf (oneK (ycl e))] ++ firstn m (taX (v 3)) ++ firstn m hs).
Definition cellM e hs := let q := pre_ mh (one_l i1X) in let k y := eqn (from q) (to q) (lhs q) (rhs q) y in let c' := one_l i1X in
  let n := nicZ e ys (taX (v 3)) (v 2) uh (pf (oneK (ycl e))) in let m := e - 1 in
  let raw := k (sub_ (rawcZ e) (v 0 :: firstn m ys ++ [pf (oneK (ycl e))] ++ firstn m (taX (v 3)) ++ firstn m hs)) in let w := k (whK mh c') in
  ctr (RZa e hs) (ctr (CEa e) (csy w q (WB ZO (v 1) (v 2) (v 1) (tm (cmp i1X i1X)) (tm i1X) (pf c'))) n q w) raw n w.
Definition opsM := let a := ops_ in let a := a ++ [cellM 6 a] in a ++ [cellM 7 a].
(* [υ] ; h ≡ [τ], and what it is after suc *)
Definition thM := fusZ [v 0] ys (taX (v 3)) opsM.
Definition atM := sub_ ATZ (v 0 :: ys ++ taX (v 3) ++ opsM).
Definition MorArgs := v 0 :: ys ++ taX (v 3) ++ opsM.
(* 4. They are typed *)
Theorem cells_usual e : e = 6 \/ e = 7 -> (ok_ctx name T (genctx e) * ok_tm name T (genctx e) (RZg e) (CZ e))%type.
Proof.
  intros h. assert (k : (closed_ok (genctx e) && ctm (genctx e) (RZg e) (CZ e))%bool = true) by (destruct h as [->| ->]; vmc).
  apply andb_true_iff in k as [k1 k2]. split; [now apply closed_sound|now apply ctm_sound].
Qed.
Lemma ZM_ok : ok_ctx name T (ZM 7). Proof. apply closed_sound. vmc. Qed.
Definition fuG := fusZ ps1 sg7 (Row 8 7) (Row 15 7).
Theorem fused : ok_tm name T (ZM 7) (pf fuG) (eq_ty fuG). Proof. apply ctm_sound. vmc. Qed.
Theorem fused_suc : ok_tm name T (ZM 7) ATZ ATc. Proof. apply ctm_sound. vmc. Qed.
Lemma MZ_ok : ok_ctx name T MZ. Proof. apply closed_sound. vmc. Qed.
Theorem mor_args : ok_sub name T MZ (list_sub MorArgs) (ZM 7).
Proof. apply (args_sound MZ (ZM 7) [] MorArgs); [vmc|discriminate]. Qed.
Definition thT := sub_ (pf fuG) MorArgs.
Theorem mor_fused : ok_tm name T MZ thT (subst_ty (eq_ty fuG) (list_sub MorArgs)). Proof. exact (Kernel.kernel_subst _ _ _ MZ _ _ _ ZM_ok mor_args fused). Qed.
Theorem mor_suc : ok_tm name T MZ (sub_ ATZ MorArgs) (subst_ty ATc (list_sub MorArgs)). Proof. exact (Kernel.kernel_subst _ _ _ MZ _ _ _ ZM_ok mor_args fused_suc). Qed.
Print Assumptions cells_usual. Print Assumptions fused. Print Assumptions fused_suc. Print Assumptions mor_fused. Print Assumptions mor_suc.
