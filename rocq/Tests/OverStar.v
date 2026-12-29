(* Carriers over ⋆ and cells between families. Γ has an object S and a family over it *)
From CaTTExp.Tests Require Export Common.
Definition FC (o : sign) (s : side) := sg_ctx [el o s; carrier].
Definition fam o s k := Fam o s (vs k 8).
Definition fld (es : list entry) (A : ty) : list entry := record es (field A []) :: es.
Definition valued es w := over_value w (shortest es (val_total w)) :: es.
Definition point o s : list entry := valued (fld [el o s; carrier] (maps [v 17] (v 8))) (itself (v 18) (fam o s 10)).           (* z : S → X over the family *)
(* A cell d : a → a declared last, over the identity of a. For a map a : S → X this is the projection of P = S ×_a E to E, with
   the cell of P. For a cell a it is refl(a ▹ El), and the point of (con) for the cell that it lies over. The value is a term over
   the entries before d *)
Definition total_of (es : list entry) (A : ty) : sg := let H := view A in let F := target_fam es A in
  pull_sg (fam_total F) (nth 0 (inputs H) (v 0)) (output H) (fam_map F) (src H 0).
Definition identity_over (es : list entry) : tm * tm :=
  let '(A, _, _) := declared es in let H := view A in match rev (faces H) with
  | (_, a, _) :: _ :: _ => let n := pred (dim H) in let T := transport n (target_fam es A) (upto n H) a in
      (reflT (pT T) (fst_ T), conb (path_from (pT T) (fst_ T)) (under1 (pS T)) (snd_ T))
  | _ => let B := total_of es A in (gen B 1, gen B 3) end.
Definition valued_by (w c : tm) (i : list tm) (es : list entry) : list entry :=
  over_cell w c i (hd None (map (shortest es) (inputs (view (pT (cell_transport es)))))) :: es.
Definition over_identity (es : list entry) : list entry := let '(w, c) := identity_over es in valued_by w c [] es.
Definition arrow1 o s := let g := gap_at s in over_identity (fld (point o s) (cell To g (maps [v 22] (v 13)) (v 4) (v 4))).                 (* r : z → z *)
Definition eq_arrows o s := let g := gap_at s in over_identity (fld (arrow1 o s) (cell Eq g (cell To g (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2))).   (* r ≡ r *)
(* y over the family z ; El, for the entry z before it *)
Definition along_earlier o s := let es := fld (point o s) (maps [v 22] (v 13)) in valued es (pulled (v 23) (v 5) (v 14) (fam o s 6)).
(* a cell z ≡ z over the identity of the family of z. The value gives [υ] : P → P. Its inverse data are refl(P) and
   |refl(P)| ≡ 1 ≡ [υ] *)
Definition eq_points_with (inverse : sg -> list tm) o s :=
  let A := cell Eq (gap_at s) (maps [v 25] (v 16)) (v 7) (v 7) in let es := fld (arrow1 o s) A in
  let '(w, c) := identity_over es in valued_by w c (inverse (total_of es (wk_ty 1 A))) es.
Definition inverse_of_id (B : sg) : list tm := let P := gen B 0 in let υ := gens B in let T := maps [P] P in let t := lft B υ 0 in
  let to_id := con (eLift B υ) (eqT (wk_ty 4 T) (wk 4 t) (v 3)) (reflT T t) (one_mor Last (entries B) υ) in                     (* [υ] ≡ 1 *)
  let c := refl (view star) P in let refl_id := gencoh [star] (eqT (maps [v 0] (v 0)) (cong_T star (v 0) (v 0) (refl (view star) (v 0))) (id_ob (v 0))) [P] in
  [glue (last_gap (view T)) [id_ob P; cong_T star P P c; t] [(1, 0, refl_id); (2, 0, to_id)] 1 2; c].
Definition eq_points := eq_points_with inverse_of_id.
(* inverse data of another map, the identity: refl(P) and |refl(P)| ≡ 1 *)
Definition inverse_of_other (B : sg) : list tm := let P := gen B 0 in
  [gencoh [star] (eqT (maps [v 0] (v 0)) (cong_T star (v 0) (v 0) (refl (view star) (v 0))) (id_ob (v 0))) [P]; refl (view star) P].
(* [value_map] for r : z₁ ≡ z₂ between two points over one family, with variables for the value (w, c): the map goes from the
   source of the transport to the pullback along the other point, in all four variances *)
Definition value_maps (_ : unit) : list test := all_four (fun o s =>
  let es := fld (valued (fld (point o s) (maps [v 22] (v 13))) (itself (v 23) (fam o s 15))) (cell Eq (gap_at s) (maps [v 27] (v 18)) (v 9) (v 4)) in
  let '(A, _, _) := declared es in let T := fst (cell_over es (v 0) (v 0)) in let Γ := pS T :: pT T :: sg_ctx es ++ FC o s in
  let H := view (wk_ty 2 A) in let F := wk_fam 2 (target_fam es A) in let So := nth 0 (inputs H) (v 0) in let X := output H in let E := fam_total F in let p := fam_map F in
  let '(a, b) := match F with Fam Cart _ _ => (tgt H 0, src H 0) | _ => (src H 0, tgt H 0) end in let P := gen (pull_sg E So X p a) in
  let Q := pull E So X p b in let m := into_pull E So X p b (P 0) (v 1) (P 2) (v 0) in
  [context_ok Γ; J (j_tm Γ m (maps [P 0] Q)); J (j_ty Γ (Inv1 (P 0) Q))]).
Definition eq_eqs o s := let g := gap_at s in
  over_identity (fld (eq_arrows o s) (cell Eq g (cell Eq g (cell To g (maps [v 28] (v 19)) (v 10) (v 10)) (v 5) (v 5)) (v 2) (v 2))).
Definition wrap o s es := [signature_ok (Sg First es); context_ok (sg_ctx es ++ FC o s); T (FC o s) (gen (Sg First es) 0)].
Definition entries_over_star (_ : unit) : list test := all_four (fun o s => context_ok (FC o s) :: wrap o s (point o s) ++ wrap o s (arrow1 o s) ++ wrap o s (along_earlier o s)) ++
  both (fun o s => wrap o s (eq_arrows o s) ++ wrap o s (eq_points o s)).
(* an unbased carrier Y beside X, with m : (Y, Y ▸ Y) and an operation with sources from both *)
Definition two_carriers o s := fld (fld (carrier :: point o s) (maps [v 0; v 0] (v 0))) (maps [v 1; v 15; v 1] (v 1)).

(* cones: cells between two families over the apex, of type → and ≡, and a cell ≡ between two of them *)
Definition F2 o s := sg_ctx [el o s; carrier; el o s; carrier].                    (* N and F are 17 and 9..16, M and G are 8 and 0..7 *)
Definition left_ o s k := pulled (v (k + 2)) (v (k + 1)) (v (k + 20)) (fam o s (k + 12)).
Definition right_ o s k := pulled (v (k + 2)) (v k) (v (k + 11)) (fam o s (k + 3)).
Definition rec_ (o : sign) : option nat := match o with Cocart => Some 2 | Cart => Some 3 end.
Definition cone k o s := [star_cell k (left_ o s 0) (right_ o s 0) (rec_ o) []; field (maps [v 1] (v 10)) [Some 1]; field (maps [v 0] (v 18)) [Some 1]; carrier].
Definition cone_eq o s := star_cell Eq (left_ o s 4) (right_ o s 4) (rec_ o) [(v 3, v 2); (v 1, v 0)] :: star_cell To (left_ o s 2) (right_ o s 2) (rec_ o) [] :: cone To o s.
Definition cone_eq_eq o s := star_cell Eq (left_ o s 8) (right_ o s 8) (rec_ o) [(v 7, v 6); (v 5, v 4); (v 3, v 2); (v 1, v 0)] ::
  star_cell Eq (left_ o s 6) (right_ o s 6) (rec_ o) [(v 5, v 4); (v 3, v 2)] :: cone_eq o s.
(* a cell ≡ between two cells F ≡ G. It goes between their maps, since inverse data are a property *)
Definition cone_eq_inv o s := star_cell Eq (left_ o s 8) (right_ o s 8) (rec_ o) [(v 7, v 6); (v 3, v 2)] :: star_cell Eq (left_ o s 4) (right_ o s 4) (rec_ o) [] :: cone Eq o s.
Definition cones (_ : unit) : list test := both (fun o s => flat_map (fun es => [context_ok (sg_ctx es ++ F2 o s); signature_ok (Sg Last es)]) [cone To o s; cone Eq o s; cone_eq o s; cone_eq_eq o s; cone_eq_inv o s]
  ++ mor_ok (F2 o s) (Sg Last (cone To o s)) ++ lift_ok (F2 o s) (Sg Last (cone To o s)) ++ lifts_ok (F2 o s) (Sg Last (cone Eq o s)) (gens (Sg Last (cone Eq o s)))).

(* a small universe: a point over a family, and fun : Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b). X has the index x, and its El x - 8 *)
Definition homs o s (Z : tm) (x : nat) (a b : tm) : sg :=                                              (* over Core(Z), for maps a, b : Z → X *)
  let es := fld [carrier] (maps [v 0] (wk 1 (core Z))) in let w := wk 2 in
  let to f := thenm (v 1) (w (core Z)) (v (x + 2)) (v 0) (thenm (w (core Z)) (w Z) (v (x + 2)) (Core.incl (w Z)) (w f)) in
  let F f := pulled (v 1) (to f) (v (x + 2)) (fam o s (x - 6)) in
  Sg Last (star_cell To (F a) (F b) (shortest es (val_total (fst (star_ends (F a) (F b))))) [] :: es).
Definition universe o s : list entry := let P := times_sg (v 14) (v 14) in
  valued (fld (point o s) (maps [Core.core (times (v 13) (v 13))] (v 13))) (structure (gen P 0) (homs o s (gen P 0) 14 (gen P 1) (gen P 2))).
Definition universes (_ : unit) : list test := wrap Cocart After (universe Cocart After) ++ [signature_ok (Sg First (universe Cart Before))].
(* the components of the morphisms *)
Definition lifts_at o s (es : list entry) := let P := Sg First es in lifts_ok (FC o s) P (gens P).
Definition morphisms_over_star (_ : unit) : list test := lifts_at Cocart After (point Cocart After).
Definition larger (_ : unit) : list test := lifts_at Cart Before (point Cart Before) ++ lifts_at Cocart After (two_carriers Cocart After) ++ mor_ok (FC Cocart After) (Sg First (point Cocart After))
  ++ wrap Cart Before (eq_eqs Cart Before) ++ both (fun o s => mor_ok (F2 o s) (Sg Last (cone Eq o s)) ++ mor_ok (F2 o s) (Sg Last (cone_eq o s))).
Definition arrow_morphisms (_ : unit) : list test := both (fun o s => lifts_at o s (arrow1 o s)).
Definition universe_morphisms (_ : unit) : list test := lifts_at Cocart After (universe Cocart After).
