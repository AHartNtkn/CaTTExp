(* The contexts of signatures and the types of the components of morphisms (spec/kernel-summary.md §§6–8). *)
From CaTTExp.Kernel Require Export SelfPull.

(* ** Families of cells over ⋆. The transport r ▹ El and the value of a cell over ⋆ are both a pair (t, s): a cell t : T
   between maps of total objects, and a cell s : S[t] that says what t lies over. S is a type over (Γ, y : T). *)
Record pair := Pair { pT : ty; pS : ty; fst_ : tm; snd_ : tm }.
Definition under1 (S_ : ty) : ty := ren_ty (fun n => match n with 0 => 1 | S n => n + 2 end) S_.   (* over (Γ, y), read over (Γ, y, c) *)
Definition ty_at (S_ : ty) (t : tm) : ty := S_[^ [t]].
Definition wk_tel2 (E : tel) : tel := tr_tel (nat -> nat) (fun f n => var (f n)) up_ren (Nat.add 2) E.
(* s, moved along o : t ≡ t′ *)
Definition moved (T S_ : ty) (t s t' o : tm) : tm := con (ordinary_motive (path_from T t)) (under1 S_) s [o; t'].
(* (t, s) ≡ (t′, s′): the type of the first part, and that of the second over the first *)
Definition eq_fst (a b : pair) : ty := eqT (pT a) (fst_ a) (fst_ b).
Definition eq_snd (a b : pair) (o : tm) : ty := eqT ((pS b)[^ [fst_ b]]) (moved (pT a) (pS a) (fst_ a) (snd_ a) (fst_ b) o) (snd_ b).
Definition wk_pair (n : nat) (a : pair) : pair := Pair (wk_ty n (pT a)) (ren_ty (wk_in 1 n) (pS a)) (wk n (fst_ a)) (wk n (snd_ a)).
Definition eq_snd_over (a b : pair) : ty := eq_snd (wk_pair 1 a) (wk_pair 1 b) (var 0).

(* ** The transport r ▹ El of El : Fib(X) along a cell r between maps S → X (§6). For an arrow r : u → w it is the map
   S ×_u E → E that takes a point to the end of the chosen arrow over r, with the cell that says that it lies over w. For a
   cartesian family it goes from S ×_w E to E over u. For r of type ≡ between such cells it is (con) along r. *)
Section Transport.
Context (F : family) (So X : tm).
Let v := match F with Fam v _ _ => v | _ => Cocart end. Let s := match F with Fam _ s _ => s | _ => After end.
Let G := match F with Fam _ _ G => G | _ => [] end.
Definition comma_pair (k : kind) (u w r : tm) : pair :=
  let E := fam_total F in let p := fam_map F in
  let B := pull_sg E So X p u in let P := gen B 0 in let eP := gen B 1 in let sP := gen B 2 in
  let l := fun n => var n in
  let φ := gencoh [star; star; star; maps [l 0] (l 1); maps [l 0] (l 2); maps [l 1] (l 2); maps [l 1] (l 2);
                   eqT (maps [l 0] (l 2)) (l 4) (thenm (l 0) (l 1) (l 2) (l 3) (l 5));
                   match v with Cocart => cell k (gap_at s) (maps [l 1] (l 2)) (l 5) (l 6) | Cart => cell k (gap_at s) (maps [l 1] (l 2)) (l 6) (l 5) end]
                  (arrv v s (l 0) (l 2) (l 4) (thenm (l 0) (l 1) (l 2) (l 3) (l 6)))
                  [P; So; X; sP; thenm P E X eP p; u; w; gen B 3; r] in
  let Q := comma_sg v s E X p in let f := thenm P So X sP w in let σ := [φ; f; eP; P] in let τ := lft Q σ 0 in
  let t := thenm P (gen Q 0) E τ (part_of G 2) in
  Pair (maps [P] E) (eqT (maps [wk 1 P] (wk 1 X)) (thenm (wk 1 P) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 f)) t
    (gencoh [star; star; star; star; maps [l 0] (l 1); maps [l 1] (l 2); maps [l 2] (l 3); maps [l 1] (l 3); maps [l 0] (l 3);
             eqT (maps [l 1] (l 3)) (thenm (l 1) (l 2) (l 3) (l 5) (l 6)) (l 7); eqT (maps [l 0] (l 3)) (thenm (l 0) (l 1) (l 3) (l 4) (l 7)) (l 8)]
       (eqT (maps [l 0] (l 3)) (thenm (l 0) (l 2) (l 3) (thenm (l 0) (l 1) (l 2) (l 4) (l 5)) (l 6)) (l 8))
       [P; gen Q 0; E; X; τ; part_of G 2; p; gen Q 2; f; part_of G 3; cone_beta Q σ 2]).
End Transport.
Definition wk_fam (n : nat) : family -> family := tr_fam (nat -> nat) (fun f n => var (f n)) up_ren (Nat.add n).
(* H is the type of r, and n the number of its faces *)
Fixpoint transport (n : nat) (F : family) (H : hom) (r : tm) : pair := match n with 0 => Pair star star r r | S n =>
  let So := nth 0 (inputs H) (var 0) in let X := output H in
  match rev (faces H) with
  | [] => Pair star star r r
  | [(k, u, w)] => match F with Fam Cart _ _ => comma_pair F So X k w u r | _ => comma_pair F So X k u w r end
  | (_, a, b) :: _ =>
      let H' := upto n H in let A := ty_of H' in let g := gap_of H in
      let Ta := transport n F H' a in let Tb := transport n F H' b in
      let y := transport n (wk_fam 2 F) (view (wk_ty 2 A)) (var 1) in          (* over (y : A, c : a ≡ y) *)
      let E := ePt true g A a in let T := pT Ta in let ρ := reflT T (fst_ Ta) in
      let C := eqT (wk_ty 2 T) (wk 2 (fst_ Ta)) (fst_ y) in
      let o := con (ordinary_motive (wk_tel2 E)) (ren_ty (wk_in 2 2) C) (wk 2 ρ) [var 0; var 1] in
      let mv0 (z : tm) := moved T (pS Ta) (fst_ Ta) (snd_ Ta) (fst_ Ta) z in
      Pair (eq_fst Ta Tb) (eq_snd_over Ta Tb) (con (ordinary_motive E) C ρ [r; b])
        (con (ordinary_motive E) (eq_snd (wk_pair 2 Ta) y o)
           (* at the point the cell to move along is con(ρ)[a, refl], which is ≡ ρ, and moving along ρ does nothing *)
           (con (ordinary_motive (path_to (eq_fst Ta Ta) ρ))
                (eqT (wk_ty 2 (ty_at (pS Ta) (fst_ Ta))) (moved (wk_ty 2 T) (ren_ty (wk_in 1 2) (pS Ta)) (wk 2 (fst_ Ta)) (wk 2 (snd_ Ta)) (wk 2 (fst_ Ta)) (var 1)) (wk 2 (snd_ Ta)))
                (conb (ordinary_motive (path_from T (fst_ Ta))) (under1 (pS Ta)) (snd_ Ta))
                [conb (ordinary_motive E) C ρ; con (ordinary_motive E) C ρ [refl (view A) a; a]])
           [r; b]) end end.

(* ** The context of a signature. [part_ty es e j] is the type of the part j of the entry e, over the entries es and the
   earlier parts of e, and [part_sources] are its sources with their records *)
Definition wkv (n : nat) (w : value) : value := wk_value n w.
Definition target_of (A : ty) : nat := match output (view A) with var i => i | _ => 0 end.
(* the declaration d before an entry o_d: its type over the entries so far, its records, and the place of d *)
Definition declared (es : list entry) : ty * list (option nat) * nat := match es with
  | field A r :: _ => (wk_ty 1 A, r, 0) | over _ :: field A r :: _ => (wk_ty 2 A, r, 1) | _ => (star, [], 0) end.
Definition no_fam : family := Fam Cocart After [].
Definition target_fam (es : list entry) (A : ty) : family := match el_of es (target_of A) with Some F => F | None => no_fam end.
Definition star_sign (F G : value) : sign := match value_sign F, value_sign G with Some (v, _), _ | None, Some (v, _) => v | _, _ => Cocart end.
(* a map of ⋆⁺ from F to G goes from the total object of F, and one of ⋆⁻ from that of G *)
Definition star_ends (F G : value) : value * value := match star_sign F G with Cocart => (F, G) | Cart => (G, F) end.
Fixpoint star_boundary_types (T S_ : ty) (bs : list (tm * tm)) : ty * ty := match bs with
  | a :: b :: bs => let a := Pair T S_ (fst a) (snd a) in let b := Pair T S_ (fst b) (snd b) in
      star_boundary_types (eq_fst a b) (eq_snd_over a b) bs
  | _ => (T, S_) end.
Definition star_types (F G : value) (bs : list (tm * tm)) : ty * ty :=
  let '(F, G) := star_ends F G in
  let F' := wkv 1 F in let G' := wkv 1 G in
  star_boundary_types (maps [val_total F] (val_total G))
     (eqT (maps [val_total F'] (val_source F')) (thenm (val_total F') (val_total G') (val_source F') (var 0) (val_map G')) (val_map F')) bs.
Fixpoint first_star_faces (bs : list (tm * tm)) : list (tm * tm) := match bs with
  | a :: b :: bs => (fst a, fst b) :: first_star_faces bs
  | _ => [] end.
Definition star_first_type (F G : value) (bs : list (tm * tm)) : ty :=
  let '(F, G) := star_ends F G in
  fold_left (fun T ab => eqT T (fst ab) (snd ab)) bs (maps [val_total F] (val_total G)).
(* The transport r ▹ El and its value. Only the former is needed at the first part. *)
Definition cell_transport (es : list entry) : pair :=
  let '(A, _, o) := declared es in transport (dim (view A)) (target_fam es A) (view A) (var o).
Definition cell_over (es : list entry) (w c : tm) : pair * pair :=
  let T := cell_transport es in (T, Pair (pT T) (pS T) w c).
(* F ≡ G for families over S⃗ is an equivalence over S⃗. So the value (w, c) of a cell r : u ≡ v comes with inverse data for the
   map S ×_u E → S ×_v E that it gives (from S ×_v E to S ×_u E for cartesian families) *)
Definition value_map (es : list entry) (w c : tm) : tm * tm * tm :=
  let '(A, _, _) := declared es in let H := view A in let So := nth 0 (inputs H) (var 0) in let X := output H in
  let F := target_fam es A in let E := fam_total F in let p := fam_map F in
  let '(a, b) := match F with Fam Cart _ _ => (tgt H 0, src H 0) | _ => (src H 0, tgt H 0) end in
  let P := gen (pull_sg E So X p a) in (P 0, pull E So X p b, into_pull E So X p b (P 0) w (P 2) c).
Definition part_ty (es : list entry) (e : entry) (j : nat) : ty := let v := var in match e with
  | carrier => star
  | proj B => maps [v 0] B
  | el s o => let x := match es with proj _ :: _ => 1 | _ => 0 end in fib_ty s o (v (x + j)) (v (j - 1)) (v (j - 2)) j (v (j - 3)) (v (j - 4)) (v (j - 5)) (v (j - 6)) (v (j - 7))
  | field A _ => A
  | over w => let '(A, _, o) := declared es in match proj_of es (target_of A) with
      | Some (p, B) => let q := postc (Cel (view A) (v o)) B p in eqT (ty_of (hom_of q)) (term q) w | None => star end
  | over_value w _ => let '(A, _, o) := declared es in let F := wk_fam j (target_fam es A) in let w := wkv j w in
      let So := val_source w in let X := v (target_of A + j) in let d := v (o + j) in let E := fam_total F in let p := fam_map F in
      let W := val_total w in let f := val_map w in let PB := pull E So X p d in
      match j with 0 => maps [W] E | 1 => eqT (maps [W] X) (thenm W E X (v 0) p) (thenm W So X f d) | 2 => Inv1 W PB
      | _ => Inv2 W PB (into_pull E So X p d W (v 2) f (v 1)) (v 0) end
  | over_cell w c _ _ => let '(T, V) := cell_over es w c in match j with 0 => eq_fst T V | _ => eq_snd_over T V end
  | star_cell _ F G _ bs => let '(T, S_) := star_types F G bs in let '(F, G) := star_ends F G in
      match j with 0 => T | 1 => S_ | 2 => Inv1 (wk 2 (val_total F)) (wk 2 (val_total G)) | _ => Inv2 (wk 3 (val_total F)) (wk 3 (val_total G)) (v 2) (v 0) end
  | over_value_first w _ => let '(A, _, _) := declared es in
      maps [val_total (wkv 0 w)] (fam_total (wk_fam 0 (target_fam es A)))
  | over_cell_first w _ => let T := cell_transport es in eqT (pT T) (fst_ T) w
  | star_cell_first F G _ bs => star_first_type F G bs end.
Definition with_records (Ss : list tm) (r : list (option nat)) : list source := map (fun p => of_ty (fst p) (snd p)) (combine Ss r).
Definition part_sources (es : list entry) (e : entry) (j : nat) : list source := match e with
  | field A r => with_records (inputs (view A)) r
  | over _ => let '(A, r, _) := declared es in with_records (inputs (view A)) r
  | over_value w r | over_value_first w r => [of_value (wkv j w) r]
  | over_cell _ _ _ r | over_cell_first _ r =>
      with_records (map (wk j) (inputs (view (pT (cell_transport es))))) [r]
  | star_cell _ F G r _ | star_cell_first F G r _ => [of_value (wkv j (fst (star_ends F G))) r]
  | proj _ => [of_ty (var 0) (Some (length es))] | _ => [] end.
Fixpoint sg_ctx (es : list entry) : list ty := match es with [] => []
  | e :: es => map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es end.

(* ** The types of the components, and 1_σ *)
Definition first_part (e : entry) : entry := match e with
  | over_value w r => over_value_first w r
  | over_cell w _ _ r => over_cell_first w r
  | star_cell _ F G r bs => star_cell_first F G r (first_star_faces bs)
  | _ => e end.
(* The general component rule calls this for j < mor_size e after handling El separately. *)
Definition cut (e : entry) (j : nat) (es : list entry) : list entry := match j with
  | 0 => es
  | 1 => first_part e :: es
  | _ => e :: es end.
Section Mor.
Context (d : dir).
(* the component j at the last entry e, for structures σ, τ of e :: es and the earlier components h. If [one] is set, it is
   the component of 1_σ itself *)
Definition el_at (es : list entry) (σ : list tm) : tm * tm * tm :=
  (nth (fib_size + match es with proj _ :: _ => 1 | _ => 0 end) σ (var 0),
   nth (fib_size - 1) σ (var 0), nth (fib_size - 2) σ (var 0)).
Definition comp_ty (es : list entry) (e : entry) (j : nat) (σ τ h ones : list tm) : ty := let v := var in match e with
  | carrier => maps [nth 0 σ (v 0)] (nth 0 τ (v 0))
  | el _ _ => let '(X, E, p) := el_at es σ in let '(X', E', p') := el_at es τ in
      let hX := nth (match es with proj _ :: _ => 1 | _ => 0 end + j) h (v 0) in let hE := nth (j - 1) h (v 0) in
      let PB := pull E' X X' p' hX in
      match j with 0 => maps [E] E' | 1 => eqT (maps [E] X') (thenm E E' X' hE p') (thenm E X X' p hX) | 2 => Inv1 E PB
      | _ => Inv2 E PB (into_pull E' X X' p' hX E hE p (nth 1 h (v 0))) (nth 0 h (v 0)) end
  | _ => let k := entry_size e - j in
      comp_at self_pull d (cut e j es) (Atom (part_ty es e j) (part_sources es e j)) (skipn k σ) (skipn k τ) h ones (nth (k - 1) σ (v 0)) (nth (k - 1) τ (v 0)) end.
Definition one_comp (es : list entry) (e : entry) (j : nat) (σ ones : list tm) : tm := let v := var in match e with
  | carrier => id_ob (nth 0 σ (v 0))
  | el _ _ => let '(X, E, p) := el_at es σ in match j with 0 => id_ob E
      | 1 => swap_one E X p
      | 2 => fst (self_pull E X p) | _ => snd (self_pull E X p) end
  | _ => let k := entry_size e - j in one_at self_pull d (cut e j es) (Atom (part_ty es e j) (part_sources es e j)) (skipn k σ) ones (nth (k - 1) σ (v 0)) end.
Fixpoint one_mor (es : list entry) (σ : list tm) : list tm := match es with [] => [] | e :: es =>
  fold_left (fun ones j => one_comp es e j σ ones :: ones) (seq 0 (mor_size e)) (one_mor es (skipn (entry_size e) σ)) end.
(* the type of the component i, counted from the first one *)
Fixpoint mor_ty (es : list entry) (i : nat) (σ τ h ones : list tm) : ty := match es with [] => star | e :: es =>
  let m := total mor_size es in
  if m <=? i then comp_ty es e (i - m) σ τ h (skipn (mor_size e - (i - m)) ones) else mor_ty es i (skipn (entry_size e) σ) (skipn (entry_size e) τ) h (skipn (mor_size e) ones) end.
End Mor.
(* the context (h : σ → τ), over the context of σ and τ *)
Definition mor_ctx (P : sg) (σ τ ones : list tm) : list ty :=
  map (fun i => mor_ty (dir_of P) (entries (wk_sg i P)) i (map (wk i) σ) (map (wk i) τ) (vs 0 i) (map (wk i) ones)) (rev (seq 0 (sg_mor P))).
Definition gens (P : sg) : list tm := map (gen P) (rev (seq 0 (sg_size P))).                                  (* υ *)
Definition lifts (P : sg) (σ : list tm) (i : nat) : list tm := map (lft P σ) (rev (seq 0 i)).                 (* the first i components of [σ] *)
