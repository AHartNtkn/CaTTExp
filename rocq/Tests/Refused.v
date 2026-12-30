(* Side conditions that must fail, each beside a similar one that holds *)
From CaTTExp.Tests Require Import Structures.
From CaTTExp.Tests Require Export OverStar.
Definition sc D A := s_coherent (tel_ctx D) (lower_ty (length D) A).
Definition m1 := maps [v 0] (v 1). Definition m2 := maps [v 1] (v 2).
Definition two2 := [star; star; star; m1; m1; cell To 1 m1 (v 3) (v 4); m2; m2; cell To 1 m2 (v 6) (v 7)].        (* α : f → f′ and β : g → g′ *)
Definition α := Cel (view (cell To 1 m1 (v 3) (v 4))) (v 5). Definition β := Cel (view (cell To 1 m2 (v 6) (v 7))) (v 8).
Definition fb f := pre (v 0) f β. Definition ag g := postc α (v 2) g.
Definition l1 := term (seqc (fb (v 3)) (ag (v 7))). Definition l2 := term (seqc (ag (v 6)) (fb (v 4))).
Definition fg f g := thenm (v 0) (v 1) (v 2) f g. Definition HH := cell To 1 (maps [v 0] (v 2)) (fg (v 3) (v 6)) (fg (v 4) (v 7)).
Definition sg0 d es := s_signature (Sg d es).
Definition sig_ d n es := s_signature (sig d n es (map v (rev (seq 0 n)))).
Definition fn A C := gen (functions_sg A C) 0.
Definition over_star A := fld [el Cocart After; carrier] A.
Definition two_cell := let es := arrow1 Cocart After in field (cell To 1 (cell To 1 (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2)) [None] :: es.
Definition accepted : list side_condition :=
 [ s_any (Sg First (fld [el Cocart After; carrier] (maps [v 7] (v 8)))); sc two2 (cell To 1 HH l1 l2);
   sig_ First 1 [carrier; op_ (maps [fn (v 0) (v 1)] (v 1))]; sig_ Last 1 [carrier; op_ (maps [v 1] (fn (v 0) (v 1)))]; sg0 First (valued (over_star (maps [v 8] (v 8))) (itself (v 9) (fam Cocart After 1)))].
Definition natural_types := [maps [top] (v 5); maps [top] (fn top (v 5))].
Definition unnatural_types := [maps [v 5] (v 5); maps [top] (fn (v 5) top)].
Definition refused : list side_condition :=
 [ sc two2 HH; sc two2 (maps [v 0] (v 2));                                                                                    (* two cells f ; g → f′ ; g′ *)
   sc two2 (cell To 1 HH l2 l1);                                                                 (* the interchanger in the other direction *)
   sc [star; star; m1] (maps [v 1] (v 0)); sc [star; star; m1; m1] (cell Eq 1 m1 (v 2) (v 3));
   sc [star; star] (eqT star (v 0) (v 1)); sc [star; star; m1; m1; cell To 1 m1 (v 2) (v 3)] (cell To 1 m1 (v 3) (v 2));
   sc [star; star; m1; m1; cell To 1 m1 (v 2) (v 3)] (cell To 0 m1 (v 2) (v 3));                    (* the other gap *)
   sc [star; star; star] (maps [v 0; v 1] (v 2)); sc [star; star; maps [v 0; v 0] (v 1)] (maps [v 0] (v 1));
   sc [star; star; m1; maps [v 0] (v 0)] m1; s_coherent [star] star;
   sig_ First 1 [carrier; op_ (maps [fn (v 1) (v 0)] (v 1))];                               (* X contravariant in a source of a first signature *)
   sig_ Last 1 [carrier; op_ (maps [v 1] (fn (v 1) (v 0)))];                                (* and in a target of a last one *)
   sig_ Last 1 [carrier; proj (v 0)];                                                        (* no base in a last signature *)
   sig_ First 1 [carrier; op_ (maps [v 1] (v 0))]; sig_ Last 1 [carrier; op_ (maps [v 0] (v 0))];
   sig_ Last 1 [carrier; op_ (maps [v 1; v 1] (v 0))];                                      (* X twice in a last signature *)
   sg0 First (over_star (maps [v 8] (v 8)));                                                 (* no value over ⋆ *)
   sig_ First 1 [carrier; proj (v 0); op_ (maps [v 0] (v 1))];                              (* no value over a base *)
   sg0 First two_cell; sg0 First (over_identity two_cell);                                      (* a directed 2-cell over ⋆ *)
   sg0 First (valued (over_star (maps [v 8; v 8] (v 8))) (itself (v 9) (fam Cocart After 1)));       (* two sources over ⋆ *)
   sg0 First (valued (over_star (maps [v 8] (v 8))) (itself (v 9) (Fam Cart After (vs 1 8))));          (* the other variance *)
   sg0 First (valued (over_star (maps [Core.core (v 8)] (v 8))) (structure (v 9) (Sg Last [field (maps [times (v 0) (v 11)] (v 11)) [Some 1]; field (maps [v 0] (wk 1 (Core.core (v 9)))) [Some 1]; carrier])));
   s_signature (Sg First [el Cocart After; proj (v 0); carrier]);                                              (* two bases *)
   s_any (Sg First (fld [el Cocart After; carrier] (maps [v 8] (v 7))));                   (* an entry that ends in E *)
   sg0 First [field (maps [v 0] (v 0)) [None]; carrier];                                      (* a wrong record *)
   s_gap To 0 star; s_gap To 2 (maps [v 0] (v 1)); s_gap To 1 (cell Eq 1 (maps [v 0] (v 1)) (v 2) (v 2)); s_gap To 0 (cell To 1 (maps [v 0] (v 1)) (v 2) (v 2)) ].
(* Terms U(Ψ) of ⋆ over Core(X), for a carrier X over ⋆, as the value of d : Core(X) → X. After k entries of Ψ the carrier X is
   v (k + 9). [T] is the family a ↦ El_a over Core(X) *)
Definition X_ (k : nat) : tm := v (k + 9). Definition CX k := Core.core (X_ k). Definition TX k := pulled (CX k) (Core.incl (X_ k)) (X_ k) (fam Cocart After (k + 1)).
Definition with_value (d : dir) (es : list entry) : list entry :=
  valued (over_star (maps [Core.core (v 8)] (v 8))) (structure (X_ 0) (Sg d (fold_right (fun e es => record es e :: es) [] es))).
Definition f_ A := field A []. Definition W_ := [f_ (maps [v 0] (CX 1)); carrier]. Definition P_ := [proj (CX 1); carrier].
Definition cell_at k (S_ : tm) q := f_ (eqT (maps [S_] (CX k)) (thenm S_ (val_total (TX k)) (CX k) (v 0) (val_map (TX k))) q).
Definition W_and_X k := comma_ob_sg true 1 (CX k) (v (k - 1)) top (bang (CX k)) (bang (v (k - 1))).                                       (* W × Core(X), not over Core(X) *)
(* r : a ≡ a, over the identity of a ; T → Core(X), with the cell o_a : a ; T ≡ p *)
Definition loop (based_on : tm) := let A := maps [v 3] (val_total (TX 4)) in let H k := last_gap (view (maps [v k] (CX k))) in
  let at_ k a := thenm (v k) (val_total (TX (S k))) (CX (S k)) (v a) (val_map (TX (S k))) in
  let r := field (eqT A (v 1) (v 1)) [Some 1] in
  let c := followed (eqT A (v 1) (v 1)) (CX 4) (val_map (TX 4)) in
  let w := refl (last_gap (view (maps [v 4] (CX 5)))) (src (hom_of c) 0) in
  [f_ (eqT (ty_of (hom_of c)) (term c) (based (hom_of c) w based_on (v 1))); r; cell_at 3 (v 2) (v 1); f_ (maps [v 1] (val_total (TX 2)))] ++ W_.
Definition from_outside (es : dir * list entry) : list entry :=                                                (* U(Ψ) for a point x : ⊤ → Core(X) *)
  valued (fld (over_star (maps [top] (Core.core (v 8)))) (maps [Core.core (v 9)] (v 9))) (structure (v 10) (Sg (fst es) (fold_right (fun e es => record es e :: es) [] (snd es)))).
Definition one_point : list (dir * list entry) := let C k := Core.core (v (k + 10)) in
 [ (Last, [f_ (eqT (maps [v 1] (C 2)) (v 0) (thenm (v 1) top (C 2) (bang (v 1)) (v 3))); f_ (maps [v 0] (C 1)); carrier]);
   (First, [over (v 4); f_ (maps [top] (v 1)); proj (C 1); carrier]) ].
(* r : p ≡ p for W over Core(X), with r ; 1 over a cell p ; 1 ≡ p ; 1. Over the identity this is a loop that is given over a
   point. Over r ; 1 it is a loop with no condition, and pullback does not preserve the free loop *)
Definition loop_of_base (over_cell : tm -> tm) := let A := eqT (maps [v 1] (CX 2)) (v 0) (v 0) in
  let c := followed A (CX 2) (id_ob (CX 2)) in
  f_ (eqT (ty_of (hom_of c)) (term c) (based (hom_of c) (over_cell (term c)) (v 1) (unit_r (v 2) (CX 3) (v 1)))) :: f_ A :: W_.
Definition identity_loop := loop_of_base (fun _ => refl (last_gap (view (maps [v 2] (CX 3)))) (thenm (v 2) (CX 3) (CX 3) (v 1) (id_ob (CX 3)))).
Definition free_loop := loop_of_base (fun r => r).
Definition lies : list (list entry) :=
 [ with_value Last (cell_at 3 (v 2) (v 1) :: f_ (maps [v 1] (val_total (TX 2))) :: W_);                                                    (* a : W → T over Core(X) *)
   with_value First (over (id_ob (CX 3)) :: f_ (maps [CX 2] (v 1)) :: P_);                                                                  (* a point of W over each point *)
   with_value First (over (wk 1 (val_map (TX 2))) :: f_ (maps [val_total (TX 2)] (v 1)) :: P_);
   with_value Last (loop (v 3)); with_value Last identity_loop;
   with_value Last (f_ (maps (on_disk false (v 1) 2) (v 20)) :: W_); with_value Last (f_ (maps (on_disk true (v 1) 1) (v 20)) :: W_);         (* K over Γ, with a disk *)
   with_value First (over (disk_proj false (CX 3) 2 (CX 3) (id_ob (CX 3))) :: f_ (maps [with_disk false (CX 2) 2] (v 1)) :: P_) ].
(* the same outer signature with W over Core(X) and nothing else, which is accepted *)
Definition from_outside_ok : list entry := from_outside (Last, [f_ (maps [v 0] (core (v 11))); carrier]).
Definition does_not_lie : list (list entry) :=
 [ with_value Last (f_ (maps [v 1] (val_total (TX 2))) :: W_);                                                                              (* a map to T that need not be over Core(X) *)
   with_value Last free_loop;
   with_value First (over (lft point_sg [v 0; v 0] 0) :: f_ (maps [top] (v 1)) :: P_);                                                      (* a source that has no projection *)
   with_value First (over (gen (W_and_X 3) 1) :: f_ (maps [gen (W_and_X 2) 0] (v 1)) :: P_);                                                (* a source over the wrong projection *)
   with_value Last (f_ (maps [v 1; v 1] (CX 2)) :: W_); with_value First (f_ (maps [] (v 0)) :: [carrier]) ]                                (* two sources, and W not over Core(X) *).
(* a family whose lifts are missing, and signatures with a part of the data of El or of a cell o *)
Definition not_fibration : list test :=
  let F := pulled (v 1) (v 0) (v 3) (Fam Cocart After [v 2; v 2; v 2; v 2; v 2; v 2; v 2; v 4]) in                                          (* p : E → X in the place of every lift *)
  [T (G [star; star; maps [v 0] (v 1)]) (gen (Sg Last [star_cell To F F (Some 2) []; field (maps [v 0] (v 2)) [Some 1]; carrier]) 0)].
(* A term of ⋆ as a source must be one itself: W over Core(X) with an operation from U(Ψ₀), for the refused Ψ₀ of [one_point] *)
Definition point_again : list entry := let P0 k := Sg Last (fold_right (fun e es => record es e :: es) [] (let C j := core (v (j + k + 10)) in
    [f_ (eqT (maps [v 1] (C 2)) (v 0) (thenm (v 1) top (C 2) (bang (v 1)) (v (k + 3)))); f_ (maps [v 0] (C 1)); carrier])) in
  from_outside (First, [over (gen (P0 3) 1); f_ (maps [gen (P0 2) 0] (v 1)); proj (core (v 11)); carrier]).
Definition outside_refused : list side_condition := map (fun es => s_any (Sg First es)) (point_again :: map from_outside one_point).

(* The condition on C for cells between terms of ⋆. Γ has S and S′, and P is a carrier X over ⋆. After the five components of h,
   El is v 5 to v 12 and X is v 13. [at_ S f] is the family f ; El over S *)
Definition PX := Sg First [el Cocart After; carrier].
Definition cell_ambient : list ty :=
  [maps [v 2] (gen PX 0); maps [v 1] (gen PX 0); maps [v 1] (gen PX 0); star; star].
Definition cell_context : list ty :=
  match contracts_to cell_ambient (eMor PX (gens PX)) with
  | Some K => telescope K ++ cell_ambient
  | None => []
  end.
Definition Eq0 A := cell Eq 0 A (v 0) (v 1). Definition To0 A := cell To 0 A (v 0) (v 1).
Definition cell_pull (S_ z : tm) : tm :=
  let w := itself (v 13) (fam Cocart After 5) in
  let f := thenm S_ (gen PX 0) (v 13) z (v 4) in
  pull (val_total w) S_ (v 13) (val_map w) f.
Definition cell_pull_equality := eqT star (cell_pull (v 17) (v 14)) (cell_pull (v 17) (v 15)).
Local Definition from_ambient_pull S_ z :=
  maps [pull (gen PX 1) S_ (gen PX 0) (gen PX 2) z] (cell_pull (v 17) (v 15)).
Definition cell_types : list (bool * ty) :=
  let w := itself (v 13) (fam Cocart After 5) in let S_ := v 17 in let S' := v 18 in
  let W := cell_pull S_ (v 14) in let W' := cell_pull S_ (v 15) in let A := maps [W] W' in
  let To_ A := cell To 1 A (v 0) (v 0) in let Eq_ A := cell Eq 1 A (v 0) (v 0) in
  let E := cell_pull_equality in
  [(true, E); (true, Eq0 E); (true, Eq0 (Eq0 E)); (false, To0 E); (false, Eq0 (To0 E)); (false, A); (false, Eq_ A); (false, Eq_ (Eq_ A)); (true, Eq_ (maps [W] S_)); (false, from_ambient_pull S_ (v 14)); (false, from_ambient_pull S' (v 16));
   (false, eqT star W (cell_pull S' (v 16))); (false, maps [W] (cell_pull S' (v 16))); (false, To_ A); (false, Eq_ (To_ A)); (false, maps [W] S');    (* another source, and a directed cell *)
   (false, maps [val_total w] (val_total w)); (false, eqT star (val_total w) (val_total w)); (false, maps [W] (v 13))].                (* a source that is not over Γ *)
Local Definition cell_data :=
  let S_ := v 17 in
  let w := itself (v 13) (fam Cocart After 5) in
  let move z := motive_after w (thenm S_ (gen PX 0) (v 13) z (v 4)) in
  displayed_families [S_] None (move (v 14)) (move (v 15)).
Definition cell_types_that (ok : bool) : list test :=
  map (fun p => J (j_natural cell_context PX (snd p) cell_data)) (filter (fun p => Bool.eqb (fst p) ok) cell_types).

(* These maps are also admitted by the ordinary covariant row once a nested
   signature can target an enclosing El total. The family row still refuses them. *)
Definition ordinary_pullback_targets : list test :=
  map (fun A => J (j_natural cell_context PX A no_families))
    [from_ambient_pull (v 17) (v 14); from_ambient_pull (v 18) (v 16)].

Definition cell_pulls_form_a_type : test := J (j_ty cell_context cell_pull_equality).

(* A cell ≡ between cells of families lies over the source: its value is θ with a cell c that says so. For the cell s : r ≡ r
   between arrows over ⋆, [T] is the pair of s ▹ El, and θ is a variable. With a variable c of the right type the value is
   accepted, and with the c of another cell it is refused *)
Definition value_over (o : sign) (s : side) : pair * list ty :=
  let es := fld (arrow1 o s) (cell Eq (gap_at s) (cell To (gap_at s) (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2)) in (fst (cell_over es (v 0) (v 0)), sg_ctx es ++ FC o s).
Definition theta_over : list test := both (fun o s => let '(T, Δ) := value_over o s in let T1 := wk_pair 1 T in let T2 := wk_pair 2 T in let T3 := wk_pair 3 T in
  let V := Pair (pT T2) (pS T2) (v 1) (v 0) in let D := ty_at (pS T1) (v 0) :: pT T :: Δ in
  [J (j_ty D (eq_fst T2 V)); J (j_ty (eq_fst T2 V :: D) (eq_snd_over T2 V))]).
Definition theta_not_over : list test := both (fun o s => let '(T, Δ) := value_over o s in let T1 := wk_pair 1 T in let V := Pair (pT T1) (pS T1) (v 0) (snd_ T1) in
  [J (j_ty (eq_fst T1 V :: pT T :: Δ) (eq_snd_over T1 V))]).
(* a cell F → G of families is a map from F to G at ⋆⁺ and from G to F at ⋆⁻, so E is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻ *)
Definition cone_map (o : sign) (F G : sign -> side -> nat -> value) : test :=
  let s := After in J (j_tm (sg_ctx (cone To o s) ++ F2 o s) (v 1) (maps [val_total (F o s 2)] (val_total (G o s 2)))).
Definition right_way : list test := [cone_map Cocart left_ right_; cone_map Cart right_ left_].
Definition wrong_way : list test := [cone_map Cocart right_ left_; cone_map Cart left_ right_].
(* a cell over ⋆ in the gap of the other side *)
Definition other_gap : list side_condition := [sg0 First (over_identity (fld (point Cocart After) (cell To 0 (maps [v 22] (v 13)) (v 4) (v 4))))].
(* The value of an entry d is a term over the entries before d. If it uses d, it says nothing: z over z ; El, r : z → z and r ≡ r
   over their own transport, with all parts or with the first one, and d over d ; p *)
Definition over_itself (es : list entry) : list entry := let T := cell_transport es in valued_by (fst_ T) (snd_ T) [] es.
Definition point_of_itself o s := let es := fld [el o s; carrier] (maps [v 17] (v 8)) in (pulled (v 18) (v 0) (v 9) (fam o s 1), es).
Definition first_part (es : list entry) : list entry := match es with
  | over_value w r :: es => over_value_first w r :: es | over_cell w _ _ r :: es => over_cell_first w r :: es | _ => es end.
Definition cell_of_itself A := over_itself (fld (point Cocart After) A). Definition z_to_z := cell To 1 (maps [v 22] (v 13)) (v 4) (v 4).
(* A cell r : z ≡ z over the identity, whose second inverse datum is moved along r in a constant type. So r occurs only in its
   own inverse data. The datum has the right type, and the signature is refused only because it mentions r. *)
Definition own_letter (o : sign) (s : side) : test * list entry :=
  let A := cell Eq (gap_at s) (maps [v 25] (v 16)) (v 7) (v 7) in let es := fld (arrow1 o s) A in
  let '(w, c) := identity_over es in let '(P, Q, m) := value_map es w c in
  let i := inverse_of_id (total_of es (wk_ty 1 A)) in let i1 := nth 1 i (v 0) in let M := Inv2 P Q m i1 in
  let i2 := con (ePt true (gap_at s) (maps [v 26] (v 17)) (v 8)) (wk_ty 2 M) (nth 0 i (v 0)) [v 0; v 8] in
  (J (j_tm (sg_ctx es ++ FC o s) i2 M), valued_by w c [i2; i1] es).
Definition own_letter_data : list test := [fst (own_letter Cocart After); fst (own_letter Cart Before)].
Definition uses_itself : list side_condition :=
 [ sg0 First (snd (own_letter Cocart After)); sg0 First (snd (own_letter Cart Before));
    sg0 First (let '(w, es) := point_of_itself Cocart After in valued es w); sg0 First (let '(w, es) := point_of_itself Cart Before in valued es w);
   s_any (Sg First (let '(w, es) := point_of_itself Cocart After in first_part (valued es w)));
   sg0 First (cell_of_itself z_to_z); s_any (Sg First (first_part (cell_of_itself z_to_z)));
   sg0 First (over_itself (fld (arrow1 Cocart After) (cell Eq 1 (cell To 1 (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2))));
   sg0 First [over (thenm (v 5) (v 2) (v 4) (v 0) (v 1)); field (maps [v 4] (v 1)) [None]; proj (v 2); carrier] ].
Definition earlier_values : list side_condition :=
 [ s_any (Sg First (first_part (point Cocart After))); s_any (Sg First (first_part (arrow1 Cocart After)));
   sg0 First [over (v 3); field (maps [v 4] (v 1)) [None]; proj (v 2); carrier] ].
(* z ≡ z over a map with no inverse data, and with inverse data for another map: |refl(P)| ≡ 1 in the place of |refl(P)| ≡ [υ] *)
Definition no_inverse : list side_condition := [s_any (Sg First (eq_points_with (fun _ => []) Cocart After)); sg0 First (eq_points_with (fun _ => []) Cart Before)].
Definition wrong_inverse : list test := both (fun o s => [T (FC o s) (gen (Sg First (eq_points_with inverse_of_other o s)) 0)]).
Definition equal_points : list side_condition := [s_any (Sg First (eq_points Cocart After)); sg0 First (eq_points Cart Before)].
(* ω has the ends d ; p, and not the maps w that d is declared over *)
Definition not_moved : list test := [T Gmw (gen (cell_over_base (v 5)) 0)].
