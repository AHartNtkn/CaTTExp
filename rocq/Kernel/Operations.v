(* The operation symbols (prod), (img) and (fill) (spec/kernel-summary.md §§6, 8) with the objects they speak about.

   An element of Inv(t) is a pair c, d, so each rule gives two symbols, and the second one mentions the first. The symbols are
     0, 1  (prod) without factors     2, 3  (prod) with two factors     4, 5  (img)     6, 7  (fill)
   and the opaque definitions follow. *)
From CaTTExp.Kernel Require Export Core.
Local Abbreviation v := var.

Definition comp3 (W X Y Z f g h : tm) : tm := thenm W Y Z (thenm W X Y f g) h.
(* f ; (g ; h) ≡ (f ; g) ; h, and f ◃ c for c : g ≡ g′ *)
Definition assoc (W X Y Z f g h : tm) : tm :=
  gencoh [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 2] (v 3)]
    (eqT (maps [v 0] (v 3)) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6))) (comp3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) [W; X; Y; Z; f; g; h].
Definition whisk_eq (W X Y f g g' c : tm) : tm :=
  gencoh [star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 2); eqT (maps [v 1] (v 2)) (v 4) (v 5)]
    (eqT (maps [v 0] (v 2)) (thenm (v 0) (v 1) (v 2) (v 3) (v 4)) (thenm (v 0) (v 1) (v 2) (v 3) (v 5))) [W; X; Y; f; g; g'; c].
Definition H1 (W Z : tm) : hom := last_gap (view (maps [W] Z)).

(* ** (prod). m : (A, B ▸ X) with mix(A|B): the square of m at the universal arrows of A and of B is invertible (§6, Gap) *)
Definition square (A B X m : tm) : cel :=
  let evA := gen (res_sg false I_ A) 1 in let evB := gen (res_sg true I_ B) 1 in        (* (A/I, I ▸ A) and (I, I\B ▸ B) *)
  let mm := whisk [Some ([resid false I_ A; I_], evA); Some ([I_; resid true I_ B], evB)] None (map_cel [A; B] X m) in
  at_arrow (the_I 1) (at_arrow (the_I 1) mm).
Definition mix_sg (A B : tm) : sg :=
  let q := square (v 0) (v 1) (v 2) (v 3) in let H := hom_of q in let A1 := upto 1 H in
  sig First 2 [carrier; op_ (maps [v 0; v 1] (v 2)); op_ (eq_ A1 (src H 1) (tgt H 1)); op_ (eq_ H (arrow_of A1 (src H 1) (tgt H 1) (v 4)) (term q))] [A; B].
(* The map from it to A × B is the one whose composite with m is the pairing of the two projections. There is one such map, up to ≡,
   since maps out of a first structure are determined by their composites with the entries *)
Definition prod1 (A B c : tm) : ty * ty :=
  let P := gen (mix_sg A B) 0 in let T := tensor A B in let AB := times A B in
  let on (Q : sg) f := term (postc (map_cel [A; B] (gen Q 0) (gen Q 1)) AB f) in
  (Inv1 P AB, eqT (maps [A; B] AB) (on (mix_sg A B) (cong_T star P AB c)) (on (tensor_sg A B) (can A B))).

(* ** Full over a base, and the full image Img(g) := μ(X full over L; j : G → X over g), for g : G → L *)
Definition arrows_over (X L p : tm) : sg := comma_ob_sg false 1 X X L p p.               (* H = ∀(W; a, b : W → X; g : a ; p → b ; p) *)
Definition Hc (W Z : tm) (x y t : tm) : cel := Cel (Hom (Some ([W], Z)) 1 [(To, x, y)]) t.
(* z : x′ → y′ moved along c : x ≡ x′ and d : y ≡ y′ to x → y, and back *)
Definition arrow_back (W Z x y c : tm) : tm :=
  gencoh [star; star; maps [v 0] (v 1); maps [v 0] (v 1); eqT (maps [v 0] (v 1)) (v 2) (v 3)] (cell To 1 (maps [v 0] (v 1)) (v 3) (v 2)) [W; Z; x; y; c].
Definition move_in (W Z x x' c y y' d : tm) (z : cel) : cel :=
  seqc (Hc W Z x x' (arrow_of (H1 W Z) x x' c)) (seqc z (Hc W Z y' y (arrow_back W Z y y' d))).
Definition move_out (W Z x x' c y y' d : tm) (z : cel) : cel :=
  seqc (Hc W Z x' x (arrow_back W Z x x' c)) (seqc z (Hc W Z y y' (arrow_of (H1 W Z) y y' d))).
(* between cells h ; (a ; p) → h ; (b ; p) and cells (h ; a) ; p → (h ; b) ; p *)
Definition reassoc (move : tm -> tm -> tm -> tm -> tm -> tm -> tm -> tm -> cel -> cel) (W H X L h a b p : tm) : cel -> cel :=
  move W L (thenm W H L h (thenm H X L a p)) (comp3 W H X L h a p) (assoc W H X L h a p)
           (thenm W H L h (thenm H X L b p)) (comp3 W H X L h b p) (assoc W H X L h b p).
(* the source of e: ∀(W; h : W → H; r : h ; a → h ; b; κ : h ◃ g ≡ r ▹ p) *)
Definition fillers_over (X L p : tm) : sg :=
  let P := arrows_over (v 0) (v 1) (v 2) in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in let g := gen P 3 in
  let W := v 3 in let h := v 4 in let ha := thenm W H (v 0) h a in let hb := thenm W H (v 0) h b in
  let hg := pre W h (Hc H (v 1) (thenm H (v 0) (v 1) a (v 2)) (thenm H (v 0) (v 1) b (v 2)) g) in
  sig Last 3 [carrier; op_ (maps [W] H); op_ (cell To 1 (maps [W] (v 0)) ha hb);
    op_ (eqc hg (reassoc move_in W H (v 0) (v 1) h a b (v 2) (postc (Hc W (v 0) ha hb (v 5)) (v 1) (v 2))))] [X; L; p].
(* The cell ω over which e : h ◃ d ≡ r lies: (h ◃ d) ▹ p ≡ h ◃ (d ▹ p) ≡ h ◃ g ≡ r ▹ p, moved along associativity. [d] is an arrow a → b over
   H with o_d : d ▹ p ≡ g *)
Definition full_omega (X L p d od : tm) : tm :=
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in let g := gen P 3 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in let r := gen Q 2 in
  let ha := thenm W H X h a in let hb := thenm W H X h b in let ap := thenm H X L a p in let bp := thenm H X L b p in
  let out k := reassoc move_out (wk k W) (wk k H) (wk k X) (wk k L) (wk k h) (wk k a) (wk k b) (wk k p) in
  let hap := thenm W H L h ap in let hbp := thenm W H L h bp in
  let rp := postc (Hc W X ha hb r) L p in
  let y1 := out 0 (pre W h (postc (Hc H X a b d) L p)) in let y2 := out 0 (pre W h (Hc H L ap bp g)) in
  let y3 := out 0 (reassoc move_in W H X L h a b p rp) in let O := hom_of y1 in
  let first := gencoh [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 2); maps [v 2] (v 3); cell To 1 (maps [v 1] (v 2)) (v 5) (v 6)]
      (let c := Hc (v 1) (v 2) (v 5) (v 6) (v 8) in
       eqc (postc (pre (v 0) (v 4) c) (v 3) (v 7)) (reassoc move_out (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (pre (v 0) (v 4) (postc c (v 3) (v 7)))))
      [W; H; X; L; h; a; b; p; d] in
  let second := con (ordinary_motive (ePt true 1 (cell To 1 (maps [H] L) ap bp) (term (postc (Hc H X a b d) L p))))
      (eq_ (view (wk_ty 2 (ty_of O))) (wk 2 (term y1)) (term (out 2 (pre (wk 2 W) (wk 2 h) (Hc (wk 2 H) (wk 2 L) (wk 2 ap) (wk 2 bp) (v 1)))))) (refl O (term y1)) [od; g] in
  let third := con (ordinary_motive (ePt true 1 (cell To 1 (maps [W] L) hap hbp) (term (pre W h (Hc H L ap bp g)))))
      (eq_ (view (wk_ty 2 (ty_of O))) (wk 2 (term y2)) (term (out 2 (Hc (wk 2 W) (wk 2 L) (wk 2 hap) (wk 2 hbp) (v 1))))) (refl O (term y2)) [gen Q 3; term (reassoc move_in W H X L h a b p rp)] in
  let fourth := gencoh [star; star; maps [v 0] (v 1); maps [v 0] (v 1); eqT (maps [v 0] (v 1)) (v 2) (v 3); maps [v 0] (v 1); maps [v 0] (v 1); eqT (maps [v 0] (v 1)) (v 5) (v 6);
       cell To 1 (maps [v 0] (v 1)) (v 3) (v 6)]
      (let z := Hc (v 0) (v 1) (v 3) (v 6) (v 8) in let mv m := m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in eqc (mv move_out (mv move_in z)) z)
      [W; L; hap; comp3 W H X L h a p; assoc W H X L h a p; hbp; comp3 W H X L h b p; assoc W H X L h b p; term rp] in
  glue O [term (postc (pre W h (Hc H X a b d)) L p); term y1; term y2; term y3; term rp] [(0, 1, first); (1, 2, second); (2, 3, third); (3, 4, fourth)] 0 4.
(* the entries d, o_d, e, o_e of "X full over L", at X = var x, p = var (x + 1), with d at the level n *)
Definition full_entries (L : tm) (x n : nat) : list entry :=
  let X := v x in let p := v (S x) in let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in
  [op_ (cell To 1 (maps [H] X) a b); over (gen P 3);
   op_ (eqc (pre W (gen Q 1) (Hc H X a b (v n))) (Hc W X (thenm W H X (gen Q 1) a) (thenm W H X (gen Q 1) b) (gen Q 2)));
   over (full_omega X L p (v n) (v (S n)))].
Definition Img_sg (G L g : tm) : sg :=
  sig First 3 ([carrier; proj (v 1)] ++ full_entries (v 1) 3 5 ++ [op_ (maps [v 0] (v 3)); over (v 2)]) [G; L; g].
Definition Img (G L g : tm) : tm := gen (Img_sg G L g) 0.
(* Core(f) : Core(X) → Core(Y) *)
Definition core_map (X Y f : tm) : tm :=
  let P := core_sg X in let C := gen P 0 in lft (core_sg Y) [gen P 5; gen P 4; gen P 3; gen P 2; thenm C X Y (gen P 1) f; C] 0.
(* (img): the premise says that g₀ : G → Core(L) is monic, by the diagonal *)
Definition diagonal (G Y g : tm) : tm := into_pull G G Y g g G (id_ob G) (id_ob G) (reflT (maps [G] Y) (thenm G G Y (id_ob G) g)).
Definition image_signature (L G g0 : tm) : sg :=
  Img_sg G L (thenm G (core L) L g0 (incl L)).
Definition image_inverse (G : tm) (P : sg) : ty :=
  Inv1 (core G) (core (gen P 0)).
Definition image_inverse_comparison (G : tm) (P : sg) (c : tm) : ty :=
  let I := gen P 0 in
  Inv2 (core G) (core I) (core_map G I (gen P 6)) c.
Definition img_type (L G g0 c : tm) : ty * ty :=
  let P := image_signature L G g0 in
  (image_inverse G P, image_inverse_comparison G P c).

(* ** (fill) *)
Definition nat_sg : sg := sig First 0 [carrier; op_ (maps [top] (v 0)); op_ (maps [v 0] (v 0))] [].
Definition N_ : tm := gen nat_sg 0. Definition zero : tm := gen nat_sg 1. Definition suc : tm := gen nat_sg 2.
(* all cubes: Q₀ = ⊤ and Q_{k+1} = Q_k ⊗ I, over ℕ *)
Definition Q_sg : sg :=
  let X := v 0 in let p := v 1 in
  sig First 0 [carrier; proj N_; op_ (maps [top] X); over zero; op_ (maps [X; I_] X);
    over (term (postc (map_cel [X; I_] X (proj1 X I_)) N_ (thenm X N_ N_ p suc)))] [].
Definition cubes_sg (X : tm) : sg :=                                                 (* [Q, X] := ∀(q : W → ℕ, e : Q ↓ W → X) *)
  sig Last 1 [carrier; op_ (maps [v 1] N_); op_ (maps [gen (comma_ob_sg false 1 (gen Q_sg 0) (v 1) N_ (gen Q_sg 1) (v 2)) 0] (v 0))] [X].
Definition Cube (X : tm) : tm := core (gen (cubes_sg X) 0).
Definition Cube_map (X Y f : tm) : tm :=
  let P := cubes_sg X in let W := gen P 0 in let QW := gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) (gen P 1)) 0 in
  core_map W (gen (cubes_sg Y) 0) (lft (cubes_sg Y) [thenm QW X Y (gen P 2) f; gen P 1; W] 0).
(* all spheres: S₀ = ∅, and S_{j+1} is the suspension of S_j by cells of type ≡. c lies over the identity of p ; suc *)
Definition S_sg : sg :=
  let X := v 0 in let p := v 1 in let n := v 2 in let s := v 4 in
  let side f := [(thenm X X N_ (thenm X N_ X p f) p); (thenm X N_ N_ p (thenm N_ X N_ f p))] in
  let a f := assoc X N_ X N_ p f p in let w f o := whisk_eq X N_ N_ p (thenm N_ X N_ f p) suc o in
  sig First 0 [carrier; proj N_; op_ (maps [N_] X); over suc; op_ (maps [N_] X); over suc;
    op_ (eqT (maps [X] X) (thenm X N_ X p n) (thenm X N_ X p s));
    over (glue (H1 X N_) (side n ++ [thenm X N_ N_ p suc] ++ side s) [(1, 0, a n); (1, 2, w n (v 3)); (4, 3, a s); (4, 2, w s (v 5))] 0 3)] [].
Definition S_over (W j : tm) : sg := comma_ob_sg false 1 (gen S_sg 0) W N_ (gen S_sg 1) j.       (* S ↓ W *)
Definition Lifts_sg (G H g : tm) : sg :=
  let W := v 3 in let y := v 4 in let j := v 5 in let SW := gen (S_over W j) 0 in
  sig Last 3 [carrier; op_ (maps [W] (v 1)); op_ (maps [W] N_); op_ (maps [SW] (v 0));
    op_ (eqT (maps [SW] (v 1)) (thenm SW (v 0) (v 1) (v 6) (v 2)) (thenm SW W (v 1) (gen (S_over W j) 2) y))] [G; H; g].
(* the points merely in the image of a : G → H *)
Definition Im_sg (G H a : tm) : sg :=
  let M := v 3 in let p := v 4 in let P := pull_sg M M (v 1) p p in let MM := gen P 0 in
  sig First 3 [carrier; proj (v 1); op_ (maps [v 0] M); over (v 2); op_ (eqT (maps [MM] M) (gen P 1) (gen P 2)); over (gen P 3)] [G; H; a].
(* gap(g) : G × ℕ → Lifts(g), (x, j) ↦ g x with the constant sphere at x *)
Definition gap_map (G H g : tm) : tm :=
  let P := times_sg G N_ in let GN := gen P 0 in let x := gen P 1 in let j := gen P 2 in
  let R := S_over GN j in let SW := gen R 0 in let q := gen R 2 in
  lft (Lifts_sg G H g) [glue (H1 SW H) [thenm SW GN H q (thenm GN G H x g); comp3 SW GN G H q x g] [(0, 1, assoc SW GN G H q x g)] 1 0;
                        thenm SW GN G q x; j; thenm GN G H x g; GN] 0.
(* the object and the map of the premise of (fill), Im(gap(Cube(f))) → Lifts(Cube(f)) *)
Definition fill_premise (X Y f : tm) : tm * tm * tm :=
  let g := Cube_map X Y f in let C := Cube X in let D := Cube Y in let Li := gen (Lifts_sg C D g) 0 in
  let P := Im_sg (times C N_) Li (gap_map C D g) in (gen P 0, Li, gen P 1).

(* ** The symbols: the arity, written with levels, and the type *)
Definition symbol_result (n : nat) (T : tm -> ty) (first : nat) : ty :=
  lower_ty n (T (op first (rev (vs 0 n)))).
Definition symbol_of (D : list ty) (T : tm -> ty * ty) (first : nat) (second : bool) : list ty * ty :=
  (tel_ctx D, symbol_result (length D) (fun c => if second then snd (T c) else fst (T c)) first).

Definition image_symbol_arity (_ : unit) : list ty :=
  let G := v 1 in let Y := core (v 0) in let D := pull G G Y (v 2) (v 2) in
  [star; star; maps [G] Y; Inv1 G D; Inv2 G D (diagonal G Y (v 2)) (v 3)].
Definition image_symbol_signature (_ : unit) : sg := image_signature (v 0) (v 1) (v 2).
Definition image_symbol_inverse (P : sg) (_ : tm) : ty := image_inverse (v 1) P.
Definition image_symbol_inverse_comparison (P : sg) : tm -> ty := image_inverse_comparison (v 1) P.

Definition filler_symbol_arity (_ : unit) : list ty :=
  let '(im, Li, m) := fill_premise (v 0) (v 1) (v 2) in
  [star; star; maps [v 0] (v 1); Inv1 im Li; Inv2 im Li m (v 3)].
Definition filler_symbol_inverse (_ : tm) : ty := Inv1 (v 0) (v 1).
Definition filler_symbol_inverse_comparison (c : tm) : ty := Inv2 (v 0) (v 1) (v 2) c.

Definition symbol_count := 8.
Definition kernel_symbol (h : nat) : list ty * ty :=
  let k := h / 2 in let b := Nat.odd h in match k with
  | 0 => symbol_of [] prod0 0 b
  | 1 => symbol_of [star; star] (prod1 (v 0) (v 1)) 2 b
  | 2 => let P := image_symbol_signature tt in
         symbol_of (image_symbol_arity tt)
           (fun c => (image_symbol_inverse P c, image_symbol_inverse_comparison P c)) 4 b
  | _ => symbol_of (filler_symbol_arity tt)
           (fun c => (filler_symbol_inverse c, filler_symbol_inverse_comparison c)) 6 b end.
