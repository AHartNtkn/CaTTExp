(* The construction of Core/StructuresDualGeneral.v, with each comparison of heads computed
   once and kept in a table (S129; notes/structures-duality-d.md §3). The table is keyed by the
   head at its index and the head at the dual index, both without arguments. [ens_tm] puts the
   heads of a term into it, inner ones first, so a head's comparison is built after those of
   the heads in its arity and result (the order of comparing-translations.md §3); [mk] builds a
   missing one by [makeS], which is [make] of Core/StructuresDualGeneral.v with the comparisons
   it needs taken from the table, or built and added. D at the table ([Dof]) sends a former to
   its image there. Nothing is iterated, so no number of levels has to be chosen. The fuels of
   [ens_tm] and [cmpS] are the sizes of their inputs, which each recursion makes smaller, so
   they never run out. The fuel of [mk] bounds the nesting of missing heads: a head is built
   inside the build of one whose arity, result or index holds it. The order on heads of
   [order_ok] (Core/StructuresDualGeneral.v, chains of length at most 6) leaves out heads inside
   indexes, so it does not bound this nesting, and 8 is not shown to be enough, even on the
   survey's rows (S145). At the refused rows a fuel of 16 refuses them too (a run outside the
   build). The typing inside the construction ([ty_of2]) also takes the size as its fuel.

   The construction also has a mode with no D on the D side ([md] false, [DT], [DY]): a head G
   compared with itself at two lists of arguments, for the reading by (D, D) of what the dual
   index holds (notes/s129-dd-reading.md). Such a kept comparison is keyed by its head and the
   arguments that differ at its use ([key]), and triples exactly those entries. So far it is
   built for coherence heads only ([kept_comp]); a structure former needs the trade of
   comparing-translations.md §5, and an entry whose arguments agree while its two types differ
   needs the unit cell there, so both are refused.

   Exchanged ends (notes/s129-dd-reading.md, step 4). When a head's comparison does not apply, because
   an untripled entry has different arguments at this use, it is retried with those entries tripled
   too (the masks of the kept mode; such comparisons are keyed apart). A head is compared only with
   the same head at the dual index. Two via terms whose arguments match only up to an exchange are
   compared as wholes ([xwhole]: contract the marked cell, (coh-β) on each side, and one coherence
   joining the two values, which the reader of cells over a tree without shapes, S148, accepts),
   also over the arity of the D side ([xwhole_abs]), with the later arguments written over the
   earlier ones ([xwhole_m]) or with the marked cells compared first ([xwhole_tri]). These and
   [xhat] are checked by the kernel against Dside ≡ Pside before they are used ([ok]); [flip], for
   a turned component, is only asked to be typed. Which of them a passing row uses is not
   recorded. With them the last lift cell at Ep2 passed until 2026-12-28, when the
   comparison of two contraction values became a (con) term, which these comparisons of via
   terms do not match; it is refused again ([last_rows_tb], index 2). The
   heuristics can only make a row fail, never pass: each row is checked by svD.

   The dual index ([dix]) is map_data of the index, except at (unit) and (unit-β), whose index
   holds a type C over the components of h. D reverses the components of type ≡, and the row at
   the dual index does not; there the dual index holds D(C)[e], with e turning each such
   component back (a review finding: at C := the type of the lift cell at s, the row at map_data
   of the index has an arity that is not a context, [unit_index_turned]).

   Results, each row checked by svD of Core/StructuresDualSurvey.v at D of its table: the image
   has the dual type at the 9 rows of [Linv], at the lift cell at z, at the same 12 of the 19
   rows of [Lmv] as before, and at 5 of the 9 lift cells of last structures of [Llast] (2 of
   which pass with no move, [last_lift_cells]). It is refused at the lift cell of last structures
   at Ep2 (above), at (nat-β) at Ep3, at (unit) at C := the type of the lift cell at s, and at the lift
   cell of last structures at Ep3 (the build checks indexes 0 to 6 of [Llast]; Q 11 and Q 12 are
   separate runs; Q 12 is still refused in a run with this change, 111 s). Before the exchanged ends, a via head of these rows had
   two arguments exchanged at the dual index (traced in debug runs, not checked here); why Ep3
   is still refused is not yet traced. At (unit) the entry C also needs T(x) ≡ x′⁻¹ at
   a turned component and the (D, D) reading
   (notes/structures-duality-d.md §3). The globe rows ((nat-β) at E3 and EG, the lift cells at
   E3 and EG) and the rows at Q are not here: measured separately, the table is built in
   seconds, but the image grows about tenfold for each level of the order (620,000 nodes at the
   lift cell at E3), and checking it is slow. In separate runs, the lift cell at E3, which four
   levels of Core/StructuresDualGeneral.v refused, and (nat-β) at E3, EG and Q pass, in 8 to 16
   minutes each ([svT 8 k ix] at those rows of [Lmv]). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.Cells Core.StructuresExamples Core.StructuresDualExamples Core.StructuresDualSurvey Core.StructuresDualGeneral.
Import ListNotations.
Open Scope bool_scope.
Definition subsL (ts : list (Tm name)) : Sub name := fold_left (@sub_extend name) ts sub_empty.
Definition is_via (k : name) := eqt (former k d_nil sub_empty) (former (n_cell (via_name false)) d_nil sub_empty).
Definition labels_of (ix : Data name) := match ix with d_ctx _ ls _ => ls | _ => [] end.
(* pi j = the entry of DG for the entry j of AP *)
Fixpoint pairing (AP DG : Ctx name) (n j : nat) (used : list nat) (acc : list (Tm name)) : option (list nat) :=
  match n with 0 => Some [] | S n =>
    let T := subst_ty (entryT AP j) (subsL acc) in
    let fix try (cs : list nat) := match cs with [] => None | i :: cs =>
      if negb (existsb (Nat.eqb i) used) && eqT (entryT DG i) T then
        match pairing AP DG n (S j) (i :: used) (acc ++ [var i]) with Some p => Some (i :: p) | None => try cs end
      else try cs end in
    try (seq 0 (len DG)) end.
(* the kept entries as variables; 1000 marks an entry that is not a variable, so it matches none *)
Definition keep_vars (keep : Sub name) := map (fun t => match t with var i => i | _ => 1000 end) (sub_terms keep).
Definition beta_at (keepD : list nat) (pos : list nat) (t : Tm name) : Tm name := match t with
  | former _ ix s => former (n_cell (via_name true)) ix (subsL (map snd (filter (fun p => existsb (Nat.eqb (fst p)) keepD) (combine pos (sub_terms s)))))
  | t => t end.
Definition xhat (Dm : @table_map name name) (k : name) (ix0 : Data name) (k' : name) (ixP : Data name) : option (Tm name * list nat) :=
  if negb (is_via k && is_via k') then None else
  match term_rows name T k ix0, term_rows name T k' ixP with
  | Some r0, Some rP =>
    let n := len (arity r0) in let DG := map_ctx Dm (arity r0) in let ls := labels_of ix0 in
    match pairing (arity rP) DG (len (arity rP)) 0 [] [] with None => None | Some pi =>
      let X0 := map_tm Dm (former k ix0 (ids n)) in let Y0 := former k' ixP (subsL (map var pi)) in
      match ty_of2 DG X0, ty_of2 DG Y0, contraction n_cell (marked ls) DG with
      | Some A, Some A', Some (G0, kap, keep) => if negb (eqT A A') then None else
        let kv := keep_vars keep in
        let b1 := beta_at kv (seq 0 n) (subst_tm X0 kap) in let b2 := beta_at kv pi (subst_tm Y0 kap) in
        match ty_of2 G0 b1, ty_of2 G0 b2 with
        | Some (eqv Tv _ vX), Some (eqv _ _ vY) =>
          let joinV := cc G0 (eqv Tv vX vY) (ids (len G0)) in
          let Ak := subst_ty A kap in
          let Three := ext_all (poles Ak) [Gm Ak; Gm Ak; Gm Ak; Gm Ak; eqv (Gm Ak) (W Ak 0) (W Ak 1); eqv (Gm Ak) (W Ak 1) (W Ak 2); eqv (Gm Ak) (W Ak 3) (W Ak 2)] in
          let val := cc Three (eqv (Gm Ak) (W Ak 0) (W Ak 3)) (withb Ak [subst_tm X0 kap; vX; vY; subst_tm Y0 kap; b1; joinV; b2]) in
          Some (via n_cell false DG ls (eqv A X0 Y0) (ext_all (poles A) [Gm A; Gm A; eqv (Gm A) (W A 0) (W A 1)]) (eqv (Gm A) (W A 0) (W A 1))
                  (withb Ak [subst_tm X0 kap; subst_tm Y0 kap; val]) (ids n), pi)
        | _, _ => None end
      | _, _, _ => None end end
  | _, _ => None end.
(* the turned entry at (unit): with c : T(y) ≡ y′ for the crossed transport, the comparison of y
   with y′⁻¹ for the transport in order is one coherence (turned_ok of Core/ComparisonExamples.v) *)
Definition flipC M := let G := Gm M in let w i := W M i in
  ext_all (poles M) [G; G; G; G; eqv G (w 0) (w 1); eqv G (w 2) (w 3); eqv G (w 2) (w 0); eqv G (w 1) (w 3);
    eqv (eqv G (w 1) (w 3)) (fwdT true G (w 0) (w 2) (w 1) (w 3) (w 4) (w 5) (w 6)) (w 7)].
Definition flipT M := let G := Gm M in let w i := W M i in
  eqv (eqv G (w 3) (w 1)) (fwdT false G (w 2) (w 0) (w 3) (w 1) (w 5) (w 4) (w 6)) (inv_ G (w 1) (w 3) (w 7)).
Definition flip M Du u' Dw w' cu cw y y' c := cc (flipC M) (flipT M) (withb M [Du; u'; Dw; w'; cu; cw; y; y'; c]).
Definition lastn {X} n (l : list X) := skipn (List.length l - n) l.
Definition last_arg (t : Tm name) := match t with coh _ _ s | former _ _ s => List.last (sub_terms s) dflt | t => t end.
(* from c : c3(u′, Du, Dw, w′, cu⁻¹, y⁻¹, cw) ≡ y′, the flip at Pside, if Pside is y′⁻¹ *)
Definition flip_from (G : Ctx name) (Dside Pside c : Tm name) : option (Tm name) :=
  match ty_of2 G c with
  | Some (eqv _ (coh _ _ sl) y') => match lastn 7 (sub_terms sl) with
      | [u'; Du; Dw; w'; icu; _; cw] => match ty_of2 G Du with
          | Some M => if eqt Pside (inv_ M u' w' y') then Some (flip M Du u' Dw w' (last_arg icu) cw Dside y' c) else None
          | None => None end
      | _ => None end
  | _ => None end.
(* Two via terms whose arguments differ by exchanged ends (Core/ExchangedEnds.v): compared as wholes over Δ̂. The marked
   cell c of the D-side via is a variable of Δ̂; contracting it leaves both terms at refl, where
   (coh-β) gives each value; the two values are one coherence over their pattern; one (coh′)
   that marks c finishes it. *)
Definition row_arity (k : name) (ix : Data name) := match term_rows name T k ix with Some r => arity r | None => empty end.
Definition keep_of (k : name) (ix : Data name) := match contraction n_cell (marked (labels_of ix)) (row_arity k ix) with
  | Some (_, _, keep) => Some (keep_vars keep) | None => None end.
Definition xwhole (G : Ctx name) (Dside Pside : Tm name) : option (Tm name) :=
  match Dside, Pside with
  | former kD ixD sD, former kP ixP sP => if negb (is_via kD && is_via kP) then None else
    match labels_of ixD, keep_of kD ixD, keep_of kP ixP with
    | [pc], Some keD, Some keP => match nth pc (sub_terms sD) dflt with
      | var cv => match contraction n_cell (marked [cv]) G, ty_of2 G Dside, ty_of2 G Pside with
        | Some (G0, kap, _), Some A, Some A' => if negb (eqT A A') then None else
          let Dk := subst_tm Dside kap in let Pk := subst_tm Pside kap in
          let b1 := beta_at keD (seq 0 (sub_len sD)) Dk in let b2 := beta_at keP (seq 0 (sub_len sP)) Pk in
          match ty_of2 G0 b1, ty_of2 G0 b2 with
          | Some (eqv _ _ v1), Some (eqv _ _ v2) =>
            match v1, v2 with former k1 ix1 _, former _ _ _ =>
              match (if eqt v1 v2 then option_map (fun B => rfl B v1) (ty_of2 G0 v1)
                     else option_map (fun Tv => cc G0 (eqv Tv v1 v2) (ids (len G0))) (ty_of2 G0 v1)) with None => None | Some vj =>
              let Ak := subst_ty A kap in
              let Three := ext_all (poles Ak) [Gm Ak; Gm Ak; Gm Ak; Gm Ak; eqv (Gm Ak) (W Ak 0) (W Ak 1); eqv (Gm Ak) (W Ak 1) (W Ak 2); eqv (Gm Ak) (W Ak 3) (W Ak 2)] in
              let val := cc Three (eqv (Gm Ak) (W Ak 0) (W Ak 3)) (withb Ak [Dk; v1; v2; Pk; b1; vj; b2]) in
              Some (via n_cell false G [cv] (eqv A Dside Pside) (ext_all (poles A) [Gm A; Gm A; eqv (Gm A) (W A 0) (W A 1)]) (eqv (Gm A) (W A 0) (W A 1))
                      (withb Ak [Dk; Pk; val]) (ids (len G))) end
            | _, _ => None end
          | _, _ => None end
        | _, _, _ => None end
      | _ => None end
    | _, _, _ => None end
  | _, _ => None end.

(* the same, with the arguments of the D side abstracted: over the arity of the D side's row,
   with the P side at the entries that carry its arguments, then substituted back *)
Fixpoint pairing_at (sD sP : list (Tm name)) (AP DG : Ctx name) (n j : nat) (used : list nat) (acc : list (Tm name)) : option (list nat) :=
  match n with 0 => Some [] | S n =>
    let T := subst_ty (entryT AP j) (subsL acc) in
    let fix try (cs : list nat) := match cs with [] => None | i :: cs =>
      if negb (existsb (Nat.eqb i) used) && eqt (nth i sD dflt) (nth j sP dflt) && eqT (entryT DG i) T then
        match pairing_at sD sP AP DG n (S j) (i :: used) (acc ++ [var i]) with Some p => Some (i :: p) | None => try cs end
      else try cs end in
    try (seq 0 (len DG)) end.
Definition xwhole_abs (Dside Pside : Tm name) : option (Tm name) :=
  match Dside, Pside with
  | former kD ixD sD, former kP ixP sP =>
    let PD := row_arity kD ixD in let PP := row_arity kP ixP in
    if negb (Nat.eqb (len PD) (sub_len sD)) then None else
    match pairing_at (sub_terms sD) (sub_terms sP) PP PD (len PP) 0 [] [] with
    | Some pi => match xwhole PD (former kD ixD (ids (len PD))) (former kP ixP (subsL (map var pi))) with
      | Some b0 => Some (subst_tm b0 sD) | None => None end
    | None => None end
  | _, _ => None end.

(* the same when the last arguments (the cells that are contracted) differ, with a comparison
   ch : c_D ≡ c_P of them: over the arity of the D side with c′ and k : c ≡ c′ added, contract k
   (so c′ := c), compare as wholes there, and substitute c_P and ch *)
Definition xwhole_tri (Dside Pside ch : Tm name) : option (Tm name) :=
  match Dside, Pside with
  | former kD ixD sD, former kP ixP sP =>
    let PD := row_arity kD ixD in let PP := row_arity kP ixP in let n := len PD in
    if negb (Nat.eqb n (sub_len sD)) || Nat.eqb n 0 then None else
    let Ac := entryT PD (n - 1) in
    let PDx := extend (extend PD Ac) (eqv Ac (var (n - 1)) (var n)) in
    let sDl := firstn (n - 1) (sub_terms sD) ++ [List.last (sub_terms sP) dflt] in
    match pairing_at sDl (sub_terms sP) PP PD (len PP) 0 [] [] with None => None | Some pi =>
    let D0 := former kD ixD (ids n) in
    let P0 := former kP ixP (subsL (map (fun i => if Nat.eqb i (n - 1) then var n else var i) pi)) in
    match contraction n_cell (marked [S n]) PDx, ty_of2 PDx D0, ty_of2 PDx P0 with
    | Some (G0, kap, _), Some A, Some A' => if negb (eqT A A') then None else
      let Dk := subst_tm D0 kap in let Pk := subst_tm P0 kap in let Ak := subst_ty A kap in
      match xwhole G0 Dk Pk with None => None | Some inner =>
        let outer := via n_cell false PDx [S n] (eqv A D0 P0) (ext_all (poles A) [Gm A; Gm A; eqv (Gm A) (W A 0) (W A 1)]) (eqv (Gm A) (W A 0) (W A 1))
                      (withb Ak [Dk; Pk; inner]) (ids (len PDx)) in
        Some (subst_tm outer (subsL (sub_terms sD ++ [List.last (sub_terms sP) dflt; ch]))) end
    | _, _, _ => None end end
  | _, _ => None end.

(* abstraction against the first m arguments of the D side: each subterm equal to one of them
   becomes its variable; fails if a variable of the context is left *)
Fixpoint abs_in (sD : list (Tm name)) (m f : nat) (t : Tm name) : option (Tm name) := match f with 0 => None | S f =>
  match List.find (fun i => eqt (nth i sD dflt) t) (seq 0 m) with Some i => Some (var i) | None =>
  match t with
  | var _ => None
  | former k ix s => option_map (fun l => former k ix (subsL l)) (abs_l sD m f (sub_terms s))
  | coh D A s => option_map (fun l => coh D A (subsL l)) (abs_l sD m f (sub_terms s)) end end end
with abs_l (sD : list (Tm name)) (m f : nat) (l : list (Tm name)) : option (list (Tm name)) := match f with 0 => None | S f =>
  match l with [] => Some [] | t :: l => match abs_in sD m f t, abs_l sD m f l with Some a, Some b => Some (a :: b) | _, _ => None end end end.
Definition prefix (G : Ctx name) (m : nat) : Ctx name := fold_left (fun H i => extend H (entryT G i)) (seq 0 m) empty.
(* the whole comparison over the first m entries of the D side's arity, the later arguments of both
   sides written over the first m *)
Fixpoint xwhole_m (Dside Pside : Tm name) (m : nat) (fuel : nat) : option (Tm name) := match fuel with 0 => None | S fuel =>
  match Dside, Pside with
  | former kD ixD sD, former kP ixP sP =>
    let PD := row_arity kD ixD in let n := len PD in
    if negb (Nat.eqb n (sub_len sD)) || Nat.ltb n m then None else
    let l := sub_terms sD in
    match abs_l l m 200 (skipn m l), abs_l l m 200 (sub_terms sP) with
    | Some restD, Some argsP =>
      let G := prefix PD m in
      let D0 := former kD ixD (subsL (map var (seq 0 m) ++ restD)) in
      let P0 := former kP ixP (subsL argsP) in
      match (match ty_of2 G D0, ty_of2 G P0 with Some A, Some A' => if eqT A A' then match xwhole G D0 P0 with Some b0 => if checks G b0 (eqv A D0 P0) then Some b0 else None | None => None end else None | _, _ => None end) with
      | Some b0 => Some (subst_tm b0 (subsL (firstn m l)))
      | None => match m with 0 => None | S m' => xwhole_m Dside Pside m' fuel end end
    | _, _ => match m with 0 => None | S m' => xwhole_m Dside Pside m' fuel end end
  | _, _ => None end end.
Definition tbl := list (Tm name * Tm name * hat).
Fixpoint find (tb : tbl) (a b : Tm name) : option hat := match tb with [] => None
  | (x, y, h) :: tb => if eqt x a && eqt y b then Some h else find tb a b end.
Fixpoint find_src (tb : tbl) (a : Tm name) : option hat := match tb with [] => None
  | (x, _, h) :: tb => if eqt x a then Some h else find_src tb a end.
Definition hd (t : Tm name) := match t with former k a _ => former k a sub_empty | coh D A _ => coh D A sub_empty | t => t end.
(* The dual index. At (unit) and (unit-β) the index holds a type C over the components of h;
   D reverses the components of type ≡, and the row at the dual index does not, so the dual
   index holds D(C)[e], with e turning each such component back (review finding on S129). *)
Definition turn (G : Ctx name) (from : nat) : Sub name :=
  fold_left (fun s i => sub_extend s (match lookup G i with
    | Some (eqv M a b) => if Nat.leb from i then inv_ M a b (var i) else var i
    | _ => var i end)) (seq 0 (len G)) sub_empty.
Definition dix (Dm : @table_map name name) (k : name) (ix0 : Data name) : Data name :=
  let ix := map_data Dm ix0 in
  match k, ix with
  | n_st b, d_ctx E [] rest =>
      match s_kind b with s_unit | s_unit_beta =>
        match rest with
        | d_ty C d_nil =>
            let Ux := ucx (K := name) n_st n_cell bare_same Kernel.multimap (s_first b) (s_q b) (d_ctx E [] d_nil) E in
            d_ctx E [] (d_ty (subst_ty C (turn Ux (len E))) d_nil)
        | _ => ix end
      | _ => ix end
  | _, _ => ix end.
Definition img_tb (tb : tbl) (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure _, Some r => Some (len (arity r), match find_src tb (former k ix0 sub_empty) with Some h => h_img h | None => dflt end)
  | _, _ => None end.
Definition Dof (tb : tbl) := dual n_cell T name_of (img_tb tb).
Definition H_of (tb : tbl) (a b : Tm name) := find tb a b.
(* a step of the state monad *)
Definition M X := tbl -> option X * tbl.
(* md: the D side is read with D (the images), or with no D (kept heads, notes/s129-dd-reading.md) *)
Definition DT (md : bool) (tb : tbl) (t : Tm name) := if md then map_tm (Dof tb) t else t.
Definition DY (md : bool) (tb : tbl) (A : Ty name) := if md then map_ty (Dof tb) A else A.
(* a kept comparison is keyed by its head and the arguments that differ at its use *)
Definition key (md : bool) (mask : list bool) (a : Tm name) :=
  if md && negb (existsb (fun b => b) mask) then a else
  coh empty (if md then eqv star (var 0) (var 0) else star) (subsL (map (fun b : bool => if b then var 1 else var 0) mask ++ [a])).
Section S.
Variable md : bool.
Variable rec : list bool -> Tm name -> Tm name -> M hat. (* the comparison of a pair of heads, computed and stored *)
(* comparison of terms, as in [cmp], asking [rec] for missing heads *)
Fixpoint cmpS (f : nat) (q : st) (t0 t0' : Tm name) (tb : tbl) : option (Tm name) * tbl :=
  let Dside := subst_tm (DT md tb t0) (s_D q) in let Pside := subst_tm t0' (s_P q) in
  match f with 0 => (None, tb) | S f =>
  match t0, t0' with
  | var i, var j => if Nat.eqb i j then match nth i (s_hats q) None with
      | Some h => (Some h, tb)
      | None => (option_map (fun B => rfl B Dside) (ty_of2 (s_G q) Dside), tb) end else (None, tb)
  | former _ _ s, former _ _ s' | coh _ _ s, coh _ _ s' =>
      if eqt Dside Pside then (option_map (fun B => rfl B Dside) (ty_of2 (s_G q) Dside), tb) else
      let dif := map (fun p => negb (eqt (subst_tm (DT md tb (fst p)) (s_D q)) (subst_tm (snd p) (s_P q)))) (combine (sub_terms s) (sub_terms s')) in
      let use (mask : list bool) (tb : tbl) : option (Tm name) * tbl :=
      let '(oh, tb) := match find tb (key md mask (hd t0)) (hd t0') with Some h => (Some h, tb) | None => rec mask (hd t0) (hd t0') tb end in
      match oh with None => (None, tb) | Some h =>
        let tbm := tb in (* D as it stands once the head's comparison is made *)
        let fix inst (l : list (nat * option (nat * nat))) (ss ss' : list (Tm name)) (acc : Sub name) (tb : tbl) : option (Sub name) * tbl :=
          match l, ss, ss' with
          | [], _, _ => (Some acc, tb)
          | (_, None) :: l, x :: ss, x' :: ss' => if eqt (subst_tm (DT md tbm x) (s_D q)) (subst_tm x' (s_P q)) then inst l ss ss' (sub_extend acc (subst_tm (DT md tbm x) (s_D q))) tb else (None, tb)
          | (_, Some _) :: l, x :: ss, x' :: ss' => match cmpS f q x x' tb with
              | (Some c, tb) => inst l ss ss' (sub_extend (sub_extend (sub_extend acc (subst_tm (DT md tbm x) (s_D q))) (subst_tm x' (s_P q))) c) tb
              | (None, tb) => (None, tb) end
          | _, _, _ => (None, tb) end in
        match inst (h_lay h) (sub_terms s) (sub_terms s') sub_empty tb with (Some r, tb) => (Some (subst_tm (h_term h) r), tb) | (None, tb) => (None, tb) end end in
      let '(res, tb) := use (if md then [] else dif) tb in
      let '(res, tb) := match res with Some c => (Some c, tb) | None =>
        if md && existsb (fun b => b) dif then use dif tb else (None, tb) end in
      match res with Some c => (Some c, tb) | None => if negb md then (None, tb) else
        let xc := match t0, t0' with
          | former k ix0 s, former k' ixP s' => match xhat (Dof tb) k ix0 k' ixP with
                | Some (b, pi) => let sD := map (fun x => subst_tm (map_tm (Dof tb) x) (s_D q)) (sub_terms s) in
                    if forallb (fun p => eqt (subst_tm (snd p) (s_P q)) (nth (fst p) sD dflt)) (combine pi (sub_terms s')) then Some (subst_tm b (subsL sD)) else None
                | None => None end
          | _, _ => None end in
        let ok (c : Tm name) := match ty_of2 (s_G q) Dside with Some A => checks (s_G q) c (eqv A Dside Pside) | None => false end in
        match xc with Some c => if ok c then (Some c, tb) else (None, tb) | None => match xwhole (s_G q) Dside Pside with Some c => if ok c then (Some c, tb) else (None, tb) | None =>
          match xwhole_abs Dside Pside with Some c => if ok c then (Some c, tb) else (None, tb) | None =>
          match (match Dside with former _ _ sD => xwhole_m Dside Pside (sub_len sD) 3 | _ => None end) with Some c => if ok c then (Some c, tb) else (None, tb) | None =>
          match t0, t0' with
          | former _ _ s, former _ _ s' => match cmpS f q (List.last (sub_terms s) dflt) (List.last (sub_terms s') dflt) tb with
              | (Some ch, tb) => match xwhole_tri Dside Pside ch with Some c => if ok c then (Some c, tb) else (None, tb) | None => (None, tb) end
              | (None, tb) => (None, tb) end
          | _, _ => (None, tb) end end end end end end
  | _, coh _ _ _ => if negb md then (None, tb) else match cmpS f q t0 (last_arg t0') tb with
      | (Some c, tb) => match flip_from (s_G q) Dside Pside c with Some r => (match ty_of2 (s_G q) r with Some _ => (Some r, tb) | None => (None, tb) end) | None => (None, tb) end
      | (None, tb) => (None, tb) end
  | _, _ => (None, tb) end end.
End S.
Section S2.
Variable md : bool.
Variable rec : list bool -> Tm name -> Tm name -> M hat.
(* put the images of the structure heads of a term into the table, inner ones first *)
Fixpoint ens_tm (f : nat) (t : Tm name) (tb : tbl) : tbl := match f with 0 => tb | S f =>
  match t with
  | var _ => tb
  | coh D A s => ens_sub f s (ens_ty f A (ens_ctx f D tb))
  | former k ix0 s => let tb := ens_sub f s (ens_data f ix0 tb) in
      match k with structure _ =>
        let ix := dix (Dof tb) k ix0 in
        match find tb (former k ix0 sub_empty) (former k ix sub_empty) with Some _ => tb | None =>
          snd (rec [] (former k ix0 sub_empty) (former k ix sub_empty) tb) end
      | _ => tb end end end
with ens_ty (f : nat) (A : Ty name) (tb : tbl) : tbl := match f with 0 => tb | S f =>
  match A with star => tb | arrg B t u _ | eqv B t u => ens_tm f u (ens_tm f t (ens_ty f B tb)) end end
with ens_ctx (f : nat) (G : Ctx name) (tb : tbl) : tbl := match f with 0 => tb | S f =>
  match G with empty => tb | extend G A => ens_ty f A (ens_ctx f G tb) end end
with ens_sub (f : nat) (s : Sub name) (tb : tbl) : tbl := match f with 0 => tb | S f =>
  match s with sub_empty => tb | sub_extend s t => ens_tm f t (ens_sub f s tb) end end
with ens_data (f : nat) (d : Data name) (tb : tbl) : tbl := match f with 0 => tb | S f =>
  match d with d_nil => tb | d_ctx G _ d => ens_data f d (ens_ctx f G tb) | d_ty A d => ens_data f d (ens_ty f A tb)
  | d_tm t d => ens_data f d (ens_tm f t tb) | d_sub s d => ens_data f d (ens_sub f s tb) end end.
Definition cmpT q t0 t0' := cmpS md rec (szT t0) q t0 t0'.
Definition tdataS (q : st) (A0 A' : Ty name) (tb : tbl) : option (bool * Ty name * bool * Tm name * Tm name * Tm name * Tm name * Tm name * Tm name) * tbl :=
  let AD := subst_ty (DY md tb A0) (s_D q) in
  let go (dir : bool) (M0 : Ty name) (u0 w0 : Tm name) (M0' : Ty name) (u0' w0' : Tm name) :=
      let M := subst_ty (DY md tb M0) (s_D q) in let M' := subst_ty M0' (s_P q) in
      if negb (eqT M M') then (None, tb) else
      let Du0 := subst_tm (DT md tb u0) (s_D q) in
      let p := match AD with eqv _ p _ | arrg _ p _ _ => p | _ => dflt end in
      let '(a0, b0) := if eqt p Du0 then (u0, w0) else (w0, u0) in
      let Da := subst_tm (DT md tb a0) (s_D q) in let Db := subst_tm (DT md tb b0) (s_D q) in
      let u' := subst_tm u0' (s_P q) in let w' := subst_tm w0' (s_P q) in
      let '(ca, tb) := cmpT q a0 u0' tb in let '(cb, tb) := cmpT q b0 w0' tb in
      match ca, cb with
      | Some ca, Some cb => (Some (dir, M, false, Da, Db, u', w', ca, cb), tb)
      | _, _ => if dir then (None, tb) else
          let '(cb, tb) := cmpT q b0 u0' tb in let '(ca, tb) := cmpT q a0 w0' tb in
          match cb, ca with
          | Some cb, Some ca => (Some (dir, M, true, Db, Da, u', w', cb, ca), tb)
          | _, _ => (None, tb) end end in
  match A0, A' with
  | eqv M0 u0 w0, eqv M0' u0' w0' => go false M0 u0 w0 M0' u0' w0'
  | arrg M0 u0 w0 0, arrg M0' u0' w0' 0 => go true M0 u0 w0 M0' u0' w0'
  | _, _ => (None, tb) end.
Definition transS (q : st) (back : bool) (A0 A' : Ty name) (y : Tm name) (tb : tbl) : option (Tm name) * tbl :=
  let AD := subst_ty (DY md tb A0) (s_D q) in let AP := subst_ty A' (s_P q) in
  if eqT AD AP then (Some y, tb) else
  match tdataS q A0 A' tb with
  | (Some (false, M, cr, Du, Dw, u', w', cu, cw), tb) => (Some (if back then backT cr M Du Dw u' w' cu cw y else fwdT cr M Du Dw u' w' cu cw y), tb)
  | (Some (true, M, _, Du, Dw, u', w', cu, cw), tb) => (Some (if back then backA M Du Dw u' w' cu cw y else fwdA M Du Dw u' w' cu cw y), tb)
  | (None, tb) => (None, tb) end.
(* bit: the arguments of this entry differ at the use of a kept comparison (for D the mask is
   empty, so always false) *)
Definition stepS (bit : bool) (q : st) (A0 A' : Ty name) (tb : tbl) : option st * tbl :=
  let G := s_G q in let x := len G in
  let AD := subst_ty (DY md tb A0) (s_D q) in let AP := subst_ty A' (s_P q) in
  if negb md && negb bit && negb (eqT AD AP) then (None, tb) else
  if eqT AD AP && negb bit then (Some {| s_G := extend G AD; s_D := sub_extend (s_D q) (var x); s_P := sub_extend (s_P q) (var x);
                              s_hats := s_hats q ++ [None]; s_marks := s_marks q; s_lay := s_lay q ++ [(x, None)] |}, tb)
  else
    match transS q false A0 A' (var x) tb with (None, tb) => (None, tb) | (Some Tx, tb) =>
      (Some {| s_G := extend (extend (extend G AD) AP) (eqv AP Tx (var (S x)));
              s_D := sub_extend (s_D q) (var x); s_P := sub_extend (s_P q) (var (S x));
              s_hats := s_hats q ++ [Some (var (S (S x)))]; s_marks := s_marks q ++ [S (S x)];
              s_lay := s_lay q ++ [(x, Some (S x, S (S x)))] |}, tb) end.
Fixpoint stepsS (mask : list bool) (q : st) (n i : nat) (D0 D' : Ctx name) (tb : tbl) : option st * tbl := match n with 0 => (Some q, tb) | S n =>
  match stepS (nth i mask false) q (entryT D0 i) (entryT D' i) tb with (Some q, tb) => stepsS mask q n (S i) D0 D' tb | (None, tb) => (None, tb) end end.
Definition make_genS (D0 : Ctx name) (R0 : Ty name) (D' : Ctx name) (R' : Ty name) (F' : Sub name -> Tm name)
    (fixed : option (tbl -> Tm name)) (mask : list bool) (tb : tbl) : option hat * tbl :=
  let tb := if md then ens_ty (szY R0) R0 (ens_ctx (szC D0) D0 tb) else tb in
  let n := len D0 in
  let q0 := {| s_G := empty; s_D := sub_empty; s_P := sub_empty; s_hats := []; s_marks := []; s_lay := [] |} in
  match stepsS mask q0 n 0 D0 D' tb with (None, tb) => (None, tb) | (Some q, tb) =>
    let F' := F' (s_P q) in
    let RD := subst_ty (DY md tb R0) (s_D q) in let RP := subst_ty R' (s_P q) in
    match contraction n_cell (marked (s_marks q)) (s_G q) with None => (None, tb) | Some (G0, kap, _) =>
      let '(oimg, tb) := match fixed with Some t => (Some (t tb), tb) | None =>
          let '(b, tb) := transS q true R0 R' F' tb in (option_map (fun b => subst_tm b kap) b, tb) end in
      match oimg with None => (None, tb) | Some img =>
        let '(olhs, tb) := transS q false R0 R' (subst_tm img (s_D q)) tb in
        match olhs with None => (None, tb) | Some lhs =>
          let A := eqv RP lhs F' in
          let Ak := subst_ty A kap in
          let '(val, tb) := match fixed with Some _ => (cc G0 Ak (ids (len G0)), tb) | None =>
            if eqT RD RP then (rfl (subst_ty RP kap) (subst_tm F' kap), tb) else
            match tdataS q R0 R' tb with
            | (Some (dir, M, cr, Du, Dw, u', w', cu, cw), tb) => let k t := subst_tm t kap in
                ((if dir then cancelA (subst_ty M kap) (k Du) (k Dw) (k u') (k w') (k cu) (k cw) (k F')
                  else cancel cr (subst_ty M kap) (k Du) (k Dw) (k u') (k w') (k cu) (k cw) (k F')), tb)
            | (None, tb) => (dflt, tb) end end in
          let RPk := subst_ty RP kap in
          let Pc := ext_all (poles RP) [Gm RP; Gm RP; eqv (Gm RP) (W RP 0) (W RP 1)] in
          let Bc := eqv (Gm RP) (W RP 0) (W RP 1) in
          let rc := withb RPk [subst_tm lhs kap; subst_tm F' kap; val] in
          (Some {| h_ctx := s_G q; h_term := via n_cell false (s_G q) (s_marks q) A Pc Bc rc (ids (len (s_G q))); h_lay := s_lay q; h_img := img |}, tb)
        end end end end.
(* for D: the pair (head at the index, head at the dual index); kept (no D): the pair (G, G),
   for coherence heads only so far *)
Definition makeS (mask : list bool) (t t' : Tm name) (tb : tbl) : option hat * tbl :=
  if negb md && negb (eqt t t') then (None, tb) else match t, t' with
  | former k ix0 _, former k' ix _ => if negb (eqt (former k d_nil sub_empty) (former k' d_nil sub_empty)) then (None, tb) else if negb md && negb (is_coh k) then (None, tb) else
      match term_rows name T k ix0, term_rows name T k ix with
      | Some r0, Some r' => make_genS (arity r0) (result r0) (arity r') (result r') (former k ix)
          (if is_coh k then Some (fun tb => DT md tb (former k ix0 (ids (len (arity r0))))) else None) mask tb
      | _, _ => (None, tb) end
  | coh D0 A0 _, coh D' A' _ => make_genS D0 A0 D' A' (coh D' A') (Some (fun tb => DT md tb (coh D0 A0 (ids (len D0))))) mask tb
  | _, _ => (None, tb) end.
End S2.
(* the recursion: compute the pair and store it; n bounds the nesting of missing heads *)
Fixpoint mk (n : nat) (md : bool) (mask : list bool) (a b : Tm name) (tb : tbl) : option hat * tbl := match n with 0 => (None, tb) | S n =>
  match find tb (key md mask a) b with Some h => (Some h, tb) | None =>
    let '(oh, tb) := makeS md (mk n md) mask a b tb in
    match oh with Some h => (Some h, (key md mask a, b, h) :: tb) | None => (None, tb) end end end.
(* the table for a row, and the test of the survey with it *)
Definition table_for (n : nat) (k : name) (ix : Data name) : tbl :=
  ens_tm (mk n true) (szT (former k ix sub_empty)) (former k ix sub_empty) [].
Definition svT n k ix := svD (Dof (table_for n k ix)) k ix.

(* the rows *)
Definition at_ (L : list (name * Data name)) (ns : list nat) := map (fun i => let p := nth i L (nat_ 1, d_nil) in snd (svT 8 (fst p) (snd p))) ns.
Example inv_rows_tb : map (fun p => svT 8 (fst p) (snd p)) Linv = repeat (true, true) 9. Proof. vm_compute. reflexivity. Qed.
Example lift_z_tb : svT 8 (lc true 1 2) (sig Enat) = (true, true). Proof. vm_compute. reflexivity. Qed.
Example move_rows_tb : at_ Lmv [0; 1; 2; 3; 4; 9; 10; 11; 14; 15; 16; 17] = repeat true 12. Proof. vm_compute. reflexivity. Qed.
Example move_rows_refused : at_ Lmv [6; 13] = [false; false]. Proof. vm_compute. reflexivity. Qed.
Example last_rows_tb : at_ Llast [0; 1; 2; 3; 4; 5; 6] = [true; true; false; true; false; true; true]. Proof. vm_compute. reflexivity. Qed.
(* the dual index at (unit) at C := the type of the lift cell at s: the row at map_data of the
   index is found, but its arity is not a context; the row at [dix] has a context *)
Definition un : name := n_st (mk_st s_unit true 1 0).
Definition ixs := d_ctx Enat [] (d_ty Cs d_nil).
Definition arity_ok (ix : Data name) := match term_rows name T un ix with Some r => ctx_ok (arity r) | None => false end.
Example unit_index_turned : let D := Dof (table_for 8 un ixs) in (arity_ok (map_data D ixs), arity_ok (dix D un ixs)) = (false, true).
Proof. vm_compute. reflexivity. Qed.


(* Kept comparisons (notes/s129-dd-reading.md, step 1): with no D on the D side, a coherence head
   compared with itself at two lists of arguments, tripling the entries whose arguments differ.
   Example: from c : f ≡ g, the comparison f ; h ≡ g ; h, as the kept hat of the composite at
   the mask of the differing entry, instantiated. *)
Definition hd0 (t : Tm name) := match t with former k a _ => former k a sub_empty | coh D A _ => coh D A sub_empty | t => t end.
Definition args_of (t : Tm name) := match t with former _ _ s | coh _ _ s => sub_terms s | _ => [] end.
(* a kept hat at arguments: untripled entries take the D-side argument, tripled ones (aD, aP, c) *)
Fixpoint inst_at (l : list (nat * option (nat * nat))) (aD aP cs : list (Tm name)) : list (Tm name) := match l, aD, aP, cs with
  | [], _, _, _ => []
  | (_, None) :: l, x :: aD, _ :: aP, _ :: cs => x :: inst_at l aD aP cs
  | (_, Some _) :: l, x :: aD, y :: aP, c :: cs => x :: y :: c :: inst_at l aD aP cs
  | _, _, _, _ => [] end.
Definition kept_at (tD tP : Tm name) (cs : list (Tm name)) : option (Tm name) :=
  let mask := map (fun p => negb (eqt (fst p) (snd p))) (combine (args_of tD) (args_of tP)) in
  match fst (mk 8 false mask (hd0 tD) (hd0 tD) []) with
  | Some h => Some (subst_tm (h_term h) (subsL (inst_at (h_lay h) (args_of tD) (args_of tP) cs)))
  | None => None end.
Definition Gk := context (K := name) [star; star; ar 0 1; ar 0 1; eqv (ar 0 1) (var 2) (var 3); star; ar 1 5].
Definition fh := comp (var 0) (var 1) (var 2) (var 5) (var 6). Definition gh := comp (var 0) (var 1) (var 3) (var 5) (var 6).
Example kept_comp : match kept_at fh gh [var 0; var 0; var 4; var 0; var 0] with
  | Some t => checks Gk t (eqv (ar 0 5) fh gh) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* and the term produced fails the check when the comparison given is not one of the differing arguments *)
Example kept_comp_wrong : match kept_at fh gh [var 0; var 0; var 2; var 0; var 0] with
  | Some t => checks Gk t (eqv (ar 0 5) fh gh) | None => false end = false.
Proof. vm_compute. reflexivity. Qed.
