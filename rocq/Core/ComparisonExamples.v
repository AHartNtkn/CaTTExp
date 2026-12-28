(* Two translations of the kernel, compared entry by entry (notes/comparing-translations.md).
   For each entry x : A of a context there are a second one x′ and a cell
   x̂ : T_A(x) ≡ x′, where T_A transports cells along the comparisons of the ends of A.
   Checked here: T and the comparison of a composite are coherences of the first form,
   and for a former F the comparison over all entries is one coherence of the
   general form, from a value given where every x̂ is refl. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractExamples.
Import ListNotations.
(* T for a 1-cell: a, a′, â, b, b′, b̂, f ⊢ a′ → b′ *)
Definition Tc := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4); o (v 0) (v 3)].
Definition tr1 a a' p b b' q f := c_ Tc (o (v 1) (v 4)) (args [a; a'; p; b; b'; q; f]).
(* and back: g : a′ → b′ gives a → b, and T of that is g up to ≡ *)
Definition Tb := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4); o (v 1) (v 4)].
Definition back1 a a' p b b' q g := c_ Tb (o (v 0) (v 3)) (args [a; a'; p; b; b'; q; g]).
Example back_ok : accepted Tb (o (v 0) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example cancel_ok : accepted Tb (eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (back1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) (v 6)) = true. Proof. vm_compute. reflexivity. Qed.
(* at refl it is the identity up to ≡ *)
Example transport_ok : accepted Tc (o (v 1) (v 4)) = true. Proof. vm_compute. reflexivity. Qed.
Example transport_backwards : accepted Tc (o (v 4) (v 1)) = false. Proof. vm_compute. reflexivity. Qed.
Definition U := ctx [star; star; o (v 0) (v 1)].
Example unit_ok : accepted U (eqv (o (v 0) (v 1)) (tr1 (v 0) (v 0) (rf star (v 0)) (v 1) (v 1) (rf star (v 1)) (v 2)) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
(* and at any p : a ≡ a, q : b ≡ b that are joined to refl *)
Definition U2 := ctx [star; e (v 0) (v 0); eqv (e (v 0) (v 0)) (rf star (v 0)) (v 1); star; e (v 3) (v 3); eqv (e (v 3) (v 3)) (rf star (v 3)) (v 4); o (v 0) (v 3)].
Definition U2A := eqv (o (v 0) (v 3)) (tr1 (v 0) (v 0) (v 1) (v 3) (v 3) (v 4) (v 6)) (v 6).
Example unit_joined : accepted U2 U2A = true. Proof. vm_compute. reflexivity. Qed.
(* T for a 2-cell between 1-cells *)
Definition o2 x y f g := arr (o x y) f g.
Definition Tc2 := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4);
  o (v 0) (v 3); o (v 1) (v 4); eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7);
  o (v 0) (v 3); o (v 1) (v 4); eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9)) (v 10); o2 (v 0) (v 3) (v 6) (v 9)].
Example transport2_ok : accepted Tc2 (o2 (v 1) (v 4) (v 7) (v 10)) = true. Proof. vm_compute. reflexivity. Qed.
(* ≡ in place of the directed cell *)
Definition Tc2e := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4);
  o (v 0) (v 3); o (v 1) (v 4); eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7);
  o (v 0) (v 3); o (v 1) (v 4); eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9)) (v 10); eqv (o (v 0) (v 3)) (v 6) (v 9)].
Example transport2_eqv_ok : accepted Tc2e (eqv (o (v 1) (v 4)) (v 7) (v 10)) = true. Proof. vm_compute. reflexivity. Qed.
(* comparison at a composite *)
Definition Cc := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4); star; star; e (v 6) (v 7);
  o (v 0) (v 3); o (v 1) (v 4); eqv (o (v 1) (v 4)) (tr1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 9)) (v 10);
  o (v 3) (v 6); o (v 4) (v 7); eqv (o (v 4) (v 7)) (tr1 (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 12)) (v 13)].
Example composite_ok : accepted Cc (eqv (o (v 1) (v 7)) (tr1 (v 0) (v 1) (v 2) (v 6) (v 7) (v 8) (comp (v 0) (v 3) (v 6) (v 9) (v 12))) (comp (v 1) (v 4) (v 7) (v 10) (v 13))) = true. Proof. vm_compute. reflexivity. Qed.

(* The unit cell η_f : T(f) ≡ f, where the comparisons of the ends of f are refl. For a
   2-cell G : f → g the comparisons of f and g are any cells p : T(f) ≡ f, q : T(g) ≡ g
   that are joined to η_f and η_g. Then T(G) ≡ G. Without the joining cells it is refused. *)
Definition r_ x := rf star x.
Definition t1 a b f := tr1 a a (r_ a) b b (r_ b) f.
Definition eta a b f := c_ U (eqv (o (v 0) (v 1)) (t1 (v 0) (v 1) (v 2)) (v 2)) (args [a; b; f]).
Definition H01 := o (v 0) (v 1).
Definition tr2 l := c_ Tc2 (o2 (v 1) (v 4) (v 7) (v 10)) (args l).
Definition V2 := ctx [star; star; H01; eqv H01 (t1 (v 0) (v 1) (v 2)) (v 2); eqv (eqv H01 (t1 (v 0) (v 1) (v 2)) (v 2)) (eta (v 0) (v 1) (v 2)) (v 3);
  H01; eqv H01 (t1 (v 0) (v 1) (v 5)) (v 5); eqv (eqv H01 (t1 (v 0) (v 1) (v 5)) (v 5)) (eta (v 0) (v 1) (v 5)) (v 6); o2 (v 0) (v 1) (v 2) (v 5)].
Definition unit2 := eqv (o2 (v 0) (v 1) (v 2) (v 5)) (tr2 [v 0; v 0; r_ (v 0); v 1; v 1; r_ (v 1); v 2; v 2; v 3; v 5; v 5; v 6; v 8]) (v 8).
Example unit2_joined : accepted V2 unit2 = true. Proof. vm_compute. reflexivity. Qed.
Definition V2' := ctx [star; star; H01; eqv H01 (t1 (v 0) (v 1) (v 2)) (v 2); H01; eqv H01 (t1 (v 0) (v 1) (v 4)) (v 4); o2 (v 0) (v 1) (v 2) (v 4)].
Definition unit2' := eqv (o2 (v 0) (v 1) (v 2) (v 4)) (tr2 [v 0; v 0; r_ (v 0); v 1; v 1; r_ (v 1); v 2; v 2; v 3; v 4; v 4; v 5; v 6]) (v 6).
Example unit2_unjoined : (typed V2' unit2', accepted V2' unit2') = (true, false). Proof. vm_compute. reflexivity. Qed.

(* The comparison ĉ of a cell c : a ≡ b, and the comparison q of its end b, determine
   each other: over a, a′, p, b, b′ and c, c′ there are maps between the cells
   ĉ : T(c) ≡ c′ and the cells k : c⁻¹ ; p ; c′ ≡ q, and ĉ comes back up to ≡. At
   c := refl, c′ := refl this turns ĉ into p ≡ q. *)
Definition Te := ctx [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4); e (v 0) (v 3)].
Definition te a a' p b b' q c := c_ Te (e (v 1) (v 4)) (args [a; a'; p; b; b'; q; c]).
Definition Around := ctx [star; star; e (v 0) (v 1); star; star; e (v 0) (v 3); e (v 1) (v 4)].
Definition around a a' p b b' c c' := c_ Around (e (v 3) (v 4)) (args [a; a'; p; b; b'; c; c']).
Definition Ends := [star; star; e (v 0) (v 1); star; star; e (v 0) (v 3); e (v 1) (v 4); e (v 3) (v 4)].
Definition by_end := eqv (e (v 3) (v 4)) (around (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7).
Definition by_cell := eqv (e (v 1) (v 4)) (te (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 5)) (v 6).
Definition Gcell := ctx (Ends ++ [by_cell]).
Definition Gend := ctx (Ends ++ [by_end]).
Example to_end : accepted Gcell by_end = true. Proof. vm_compute. reflexivity. Qed.
Example to_cell : accepted Gend by_cell = true. Proof. vm_compute. reflexivity. Qed.
Definition eight := [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7].
Definition there := c_ Gcell by_end (args (eight ++ [v 8])).
Definition and_back := c_ Gend by_cell (args (eight ++ [there])).
Example round_trip : accepted Gcell (eqv by_cell and_back (v 8)) = true. Proof. vm_compute. reflexivity. Qed.
Example around_refl : accepted (ctx [star; star; e (v 0) (v 1)]) (eqv (e (v 0) (v 1)) (around (v 0) (v 1) (v 2) (v 0) (v 1) (r_ (v 0)) (r_ (v 1))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
(* The comparison of refl at p is one coherence; refl twice, transported, is not literally refl *)
Example refl_compared : accepted (ctx [star; star; e (v 0) (v 1)]) (eqv (e (v 1) (v 1)) (te (v 0) (v 1) (v 2) (v 0) (v 1) (v 2) (r_ (v 0))) (r_ (v 1))) = true. Proof. vm_compute. reflexivity. Qed.

(* T back, for a 2-cell over ends f, g that move along comparisons f̂ : T(f) ≡ f′ and
   ĝ : T(g) ≡ g′. It is no coherence over these: a cell f′ → g′ stands in the way of
   the contraction. It is one over the comparisons the other way round, f̃ : S(f′) ≡ f,
   where S is T back one dimension down. f̃ and f̂ determine each other, and f̂ comes back
   up to ≡. Then T of T back is the identity up to ≡, by one coherence. *)
Definition ends6 := [v 0; v 1; v 2; v 3; v 4; v 5].
Definition Moving := [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4)].
Definition Hl := o (v 0) (v 3). Definition Hr := o (v 1) (v 4).
Definition T_ f := c_ Tc Hr (args (ends6 ++ [f])).
Definition S_ g := c_ Tb Hl (args (ends6 ++ [g])).
Definition By_hat z := ctx (Moving ++ [Hl; Hr; eqv Hr (T_ (v 6)) (v 7); Hl; Hr; eqv Hr (T_ (v 9)) (v 10); z]).
Example back2_refused : (typed (By_hat (o2 (v 1) (v 4) (v 7) (v 10))) (o2 (v 0) (v 3) (v 6) (v 9)), accepted (By_hat (o2 (v 1) (v 4) (v 7) (v 10))) (o2 (v 0) (v 3) (v 6) (v 9))) = (true, false). Proof. vm_compute. reflexivity. Qed.
Definition Hat := ctx (Moving ++ [Hl; Hr; eqv Hr (T_ (v 6)) (v 7)]).
Definition tilde_type := eqv Hl (S_ (v 7)) (v 6).
Definition tilde f f' h := c_ Hat tilde_type (args (ends6 ++ [f; f'; h])).
Definition Tilde := ctx (Moving ++ [Hr; Hl; eqv Hl (S_ (v 6)) (v 7)]).
Definition hat_type := eqv Hr (T_ (v 7)) (v 6).
Definition hat_of f' f h := c_ Tilde hat_type (args (ends6 ++ [f'; f; h])).
Example orientations : (accepted Hat tilde_type, accepted Tilde hat_type) = (true, true). Proof. vm_compute. reflexivity. Qed.
Example hat_comes_back : accepted Hat (eqv (eqv Hr (T_ (v 6)) (v 7)) (hat_of (v 7) (v 6) (tilde (v 6) (v 7) (v 8))) (v 8)) = true. Proof. vm_compute. reflexivity. Qed.
Definition By_tilde z := ctx (Moving ++ [Hr; Hl; eqv Hl (S_ (v 6)) (v 7); Hr; Hl; eqv Hl (S_ (v 9)) (v 10); z]).
(* for a cell z of type [c Hr f′ g′], with c either → or ≡ *)
Definition back2_ (c : Ty name -> Tm name -> Tm name -> Ty name) := accepted (By_tilde (c Hr (v 6) (v 9))) (c Hl (v 7) (v 10)).
Definition forth2 (c : Ty name -> Tm name -> Tm name -> Ty name) x := 
  c_ (ctx (Moving ++ [Hl; Hr; eqv Hr (T_ (v 6)) (v 7); Hl; Hr; eqv Hr (T_ (v 9)) (v 10); c Hl (v 6) (v 9)])) (c Hr (v 7) (v 10))
    (args (ends6 ++ [v 7; v 6; hat_of (v 6) (v 7) (v 8); v 10; v 9; hat_of (v 9) (v 10) (v 11); x])).
Definition cancel2 (c : Ty name -> Tm name -> Tm name -> Ty name) := let G := By_tilde (c Hr (v 6) (v 9)) in
  accepted G (eqv (c Hr (v 6) (v 9)) (forth2 c (c_ G (c Hl (v 7) (v 10)) (ids 13))) (v 12)).
Example back2_ok : (back2_ (fun A t u => arr A t u), back2_ eqv) = (true, true). Proof. vm_compute. reflexivity. Qed.
Example cancel2_ok : (cancel2 (fun A t u => arr A t u), cancel2 eqv) = (true, true). Proof. vm_compute. reflexivity. Qed.

(* Formers F : (X) ⊢ ⋆ and H : (X, h : F X → X) ⊢ F X → X, so the comparison of the
   entry h contains the one of F *)
Definition ob x := former (head_ 0) d_nil (args [x]).
Definition TH := table_with [(ctx [star], star); (ctx [star; o (ob (v 0)) (v 0)], o (ob (v 0)) (v 0))].
Definition H_ x h := former (head_ 1) d_nil (args [x; h]).
Definition P0 := ctx [star; star; e (v 0) (v 1)].
Definition Fh x x' p := via rule_ false P0 [2] (e (ob (v 0)) (ob (v 1))) (ctx [star]) (e (v 0) (v 0)) (args [ob (v 0)]) (args [x; x'; p]).
Definition DH := ctx [star; star; e (v 0) (v 1); o (ob (v 0)) (v 0); o (ob (v 1)) (v 1);
   eqv (o (ob (v 1)) (v 1)) (tr1 (ob (v 0)) (ob (v 1)) (Fh (v 0) (v 1) (v 2)) (v 0) (v 1) (v 2) (v 3)) (v 4)].
Definition chk G t A := checks name TH 40 G t A.
Example entries_ok : chk DH (v 5) (eqv (o (ob (v 1)) (v 1)) (tr1 (ob (v 0)) (ob (v 1)) (Fh (v 0) (v 1) (v 2)) (v 0) (v 1) (v 2) (v 3)) (v 4)) = true. Proof. vm_compute. reflexivity. Qed.
(* The value at the diagonal, as a head V : (X, h) ⊢ T(H(X, h)) ≡ H(X, T h), where
   both x̂ are refl. The comparison over all entries follows. *)
Definition tm_ x x' p h := tr1 (ob x) (ob x') (Fh x x' p) x x' p h.
Definition diagTy := eqv (o (ob (v 0)) (v 0)) (tm_ (v 0) (v 0) (rf star (v 0)) (H_ (v 0) (v 1))) (H_ (v 0) (tm_ (v 0) (v 0) (rf star (v 0)) (v 1))).
Definition TG := table_with [(ctx [star], star); (ctx [star; o (ob (v 0)) (v 0)], o (ob (v 0)) (v 0)); (ctx [star; o (ob (v 0)) (v 0)], diagTy)].
Definition G0_ x h := former (head_ 2) d_nil (args [x; h]).
Definition goal := eqv (o (ob (v 1)) (v 1)) (tm_ (v 0) (v 1) (v 2) (H_ (v 0) (v 3))) (H_ (v 1) (v 4)).
Definition S3 := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3)].
Definition Hhat_at A := via rule_ false DH [2; 5] A S3 (eqv (o (v 0) (v 1)) (v 2) (v 3))
  (args [ob (v 0); v 0; tm_ (v 0) (v 0) (rf star (v 0)) (H_ (v 0) (v 1)); H_ (v 0) (tm_ (v 0) (v 0) (rf star (v 0)) (v 1)); G0_ (v 0) (v 1)]) (ids 6).
Definition Hhat := Hhat_at goal.
Example former_ok : checks name TG 40 DH Hhat goal = true. Proof. vm_compute. reflexivity. Qed.
(* refused at the well formed type T(H(X, h)) ≡ h′, where H is missing on the right:
   at the diagonal it is not the type of the value *)
Definition goal' := eqv (o (ob (v 1)) (v 1)) (tm_ (v 0) (v 1) (v 2) (H_ (v 0) (v 3))) (v 4).
Example former_wrong : (check_ty name TG (check_premises name TG 40) DH goal', checks name TG 40 DH (Hhat_at goal') goal') = (true, false). Proof. vm_compute. reflexivity. Qed.

(* When both translations keep F and H, the value needs no head V: it is built from the
   entries (notes/comparing-translations.md §5). At the diagonal T(y) ≡ y for every
   y : F X → X, since the comparison of F is refl there up to (coh-β) ([V_]). So a cell
   h ≡ h′ gives T(H(X, h)) ≡ H(X, h′), by contracting it ([kept_at]). At h′ := T h this is the
   value. No step looks at what H is: it is only an argument. *)
Definition Fhb x := via rule_ true P0 [2] (e (ob (v 0)) (ob (v 1))) (ctx [star]) (e (v 0) (v 0)) (args [ob (v 0)]) (args [x]).
Definition Loops := ctx [star; e (v 0) (v 0); eqv (e (v 0) (v 0)) (v 1) (rf star (v 0)); star; e (v 3) (v 3); eqv (e (v 3) (v 3)) (v 4) (rf star (v 3)); o (v 0) (v 3)].
Definition V_ x y := c_ Loops (eqv (o (v 0) (v 3)) (tr1 (v 0) (v 0) (v 1) (v 3) (v 3) (v 4) (v 6)) (v 6))
  (args [ob x; Fh x x (r_ x); Fhb x; x; r_ x; rf (e x x) (r_ x); y]).
Definition back_ x y := c_ S3 (eqv (o (v 0) (v 1)) (v 3) (v 2)) (args [ob x; x; tm_ x x (r_ x) y; y; V_ x y]).
Definition Hx := o (ob (v 0)) (v 0).
Definition W := ctx [star; Hx; Hx; eqv Hx (v 1) (v 2)].
Definition kept_at (u : Tm name -> Tm name) s := via rule_ false W [3] (eqv Hx (tm_ (v 0) (v 0) (r_ (v 0)) (u (v 1))) (u (v 2))) S3 (eqv (o (v 0) (v 1)) (v 2) (v 3))
  (args [ob (v 0); v 0; tm_ (v 0) (v 0) (r_ (v 0)) (u (v 1)); u (v 1); V_ (v 0) (u (v 1))]) (args s).
Definition kept u := via rule_ false DH [2; 5] (eqv (o (ob (v 1)) (v 1)) (tm_ (v 0) (v 1) (v 2) (u (v 0) (v 3))) (u (v 1) (v 4))) S3 (eqv (o (v 0) (v 1)) (v 2) (v 3))
  (args [ob (v 0); v 0; tm_ (v 0) (v 0) (r_ (v 0)) (u (v 0) (v 1)); u (v 0) (tm_ (v 0) (v 0) (r_ (v 0)) (v 1));
         kept_at (u (v 0)) [v 0; v 1; tm_ (v 0) (v 0) (r_ (v 0)) (v 1); back_ (v 0) (v 1)]]) (ids 6).
Definition kept_ty (u : Tm name -> Tm name -> Tm name) := eqv (o (ob (v 1)) (v 1)) (tm_ (v 0) (v 1) (v 2) (u (v 0) (v 3))) (u (v 1) (v 4)).
Example diagonal_unit : chk (ctx [star; Hx]) (V_ (v 0) (v 1)) (eqv Hx (tm_ (v 0) (v 0) (r_ (v 0)) (v 1)) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example kept_ok : chk DH (kept H_) (kept_ty H_) = true. Proof. vm_compute. reflexivity. Qed.
(* and at H(X, H(X, h)), as one term *)
Example kept_twice : let u x h := H_ x (H_ x h) in chk DH (kept u) (kept_ty u) = true. Proof. vm_compute. reflexivity. Qed.
(* refused when the sides are different terms *)
Example kept_wrong : chk DH (kept H_) (kept_ty (fun x h => H_ x (H_ x h))) = false. Proof. vm_compute. reflexivity. Qed.

(* Trading f̂ : T f ≡ f′ for w : f ≡ f′, also under a later entry that mentions f̂ (step 2 of
   §5; from the review by "Review the Rocq port"). θ : T f ≡ f is the unit cell. Over w, f̂,
   r : θ ; w ≡ f̂ and a later entry z, both r and w are contracted ([trade_later]). Every f̂
   gives such a w := θ⁻¹ ; f̂ ([trade_back]), and r ([trade_returns]). *)
Definition C3 := ctx [star; star; H01; H01; H01; eqv H01 (v 2) (v 3); eqv H01 (v 3) (v 4)].
Definition ecomp a b f g h p q := c_ C3 (eqv H01 (v 2) (v 4)) (args [a; b; f; g; h; p; q]).
Definition theta := eta (v 0) (v 1) (v 2).
Definition hatT := eqv H01 (t1 (v 0) (v 1) (v 2)) (v 3).
Definition theta_then w := ecomp (v 0) (v 1) (t1 (v 0) (v 1) (v 2)) (v 2) (v 3) theta w.
Definition Trade z := ctx [star; star; H01; H01; eqv H01 (v 2) (v 3); hatT; eqv hatT (theta_then (v 4)) (v 5); z].
Definition S5 := ctx [star; star; H01; H01; eqv H01 (v 2) (v 3); eqv H01 (v 2) (v 3); eqv (eqv H01 (v 2) (v 3)) (v 4) (v 5)].
Definition later := eqv hatT (v 5) (v 5).
Definition trade := let t := ecomp (v 0) (v 1) (t1 (v 0) (v 1) (v 2)) (v 2) (v 2) theta (rf H01 (v 2)) in
  via rule_ false (Trade later) [4; 6] later S5 (eqv (eqv H01 (v 2) (v 3)) (v 4) (v 5)) (args [v 0; v 1; t1 (v 0) (v 1) (v 2); v 2; t; t; v 3]) (ids 8).
Example trade_later : chk (Trade later) trade later = true. Proof. vm_compute. reflexivity. Qed.
Definition Ghat := ctx [star; star; H01; H01; hatT].
Definition Two_from := ctx [star; star; H01; H01; H01; eqv H01 (v 3) (v 2); eqv H01 (v 3) (v 4)].
Definition w_of := c_ Two_from (eqv H01 (v 2) (v 4)) (args [v 0; v 1; v 2; t1 (v 0) (v 1) (v 2); v 3; theta; v 4]).
Example trade_back : chk Ghat w_of (eqv H01 (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example trade_returns : accepted Ghat (eqv hatT (theta_then w_of) (v 4)) = true. Proof. vm_compute. reflexivity. Qed.

(* A component x : b ≡ a of a morphism, which one side turns back (§6; from the review by
   "Review the Rocq port"). a″, b″ are its ends on the other side, with q_a : a ≡ a″ and
   q_b : b ≡ b″, x′ : a″ ≡ b″ and x̂ : T(x⁻¹) ≡ x′. If the ends stay, T(x) ≡ x′⁻¹ is one coherence
   ([turned_ok]). If they move, along m : a″ ≡ a₃ and k : b″ ≡ b₃, there are second comparisons
   p_a : a ≡ a₃ and p_b : b ≡ b₃. Then the cells q ; m ≡ p and q ; k ≡ p are needed. *)
Definition path3 a b c d p q r := c_ (ctx [star; star; star; star; e (v 0) (v 1); e (v 1) (v 2); e (v 2) (v 3)]) (e (v 0) (v 3)) (args [a; b; c; d; p; q; r]).
Definition Turned := [star; star; e (v 0) (v 1); star; star; e (v 3) (v 4); e (v 3) (v 0); e (v 1) (v 4);
  eqv (e (v 1) (v 4)) (path3 (v 1) (v 0) (v 3) (v 4) (inverse (v 0) (v 1) (v 2)) (inverse (v 3) (v 0) (v 6)) (v 5)) (v 7)].
Example turned_ok : accepted (ctx Turned) (eqv (e (v 4) (v 1)) (path3 (v 4) (v 3) (v 0) (v 1) (inverse (v 3) (v 4) (v 5)) (v 6) (v 2)) (inverse (v 1) (v 4) (v 7))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Moved := Turned ++ [star; e (v 1) (v 9); e (v 0) (v 9); star; e (v 4) (v 12); e (v 3) (v 12)].
Definition moved_goal := eqv (e (v 12) (v 9)) (path3 (v 12) (v 3) (v 0) (v 9) (inverse (v 3) (v 12) (v 14)) (v 6) (v 11))
  (path3 (v 12) (v 4) (v 1) (v 9) (inverse (v 4) (v 12) (v 13)) (inverse (v 1) (v 4) (v 7)) (v 10)).
Definition Joins := [eqv (e (v 0) (v 9)) (trans (v 0) (v 1) (v 2) (v 9) (v 10)) (v 11); eqv (e (v 3) (v 12)) (trans (v 3) (v 4) (v 5) (v 12) (v 13)) (v 14)].
Example turned_unjoined : (typed (ctx Moved) moved_goal, accepted (ctx Moved) moved_goal) = (true, false). Proof. vm_compute. reflexivity. Qed.
Example turned_joined : accepted (ctx (Moved ++ Joins)) moved_goal = true. Proof. vm_compute. reflexivity. Qed.

(* A cell ω : a → b, or a ≡ b, moves along cells a ≡ a′ and b ≡ b′ of its ends, there and back, and comes back up to ≡.
   So a 1-cell over an object (S138), whose rows have it as ω : u ; p → v ; p, gives the sheet's w_u → w_v
   along d_u : u ; p ≡ w_u and d_v : v ; p ≡ w_v, and every w_u → w_v comes from one. *)
Module Sides.
Definition Sides (d : Ty name) := ctx [star; star; H01; H01; eqv H01 (v 2) (v 3); H01; H01; eqv H01 (v 5) (v 6); d].
Definition moved (c : Ty name -> Tm name -> Tm name -> Ty name) := c H01 (v 3) (v 6).
Definition given (c : Ty name -> Tm name -> Tm name -> Ty name) := c H01 (v 2) (v 5).
Definition eight := [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7].
Definition there c x := c_ (Sides (given c)) (moved c) (args (eight ++ [x])).
Definition back c x := c_ (Sides (moved c)) (given c) (args (eight ++ [x])).
Definition sides_ok c := (accepted (Sides (given c)) (moved c), accepted (Sides (moved c)) (given c),
  accepted (Sides (given c)) (eqv (given c) (back c (there c (v 8))) (v 8)), accepted (Sides (moved c)) (eqv (moved c) (there c (back c (v 8))) (v 8))).
Example sides_move : (sides_ok (fun A t u => arr A t u), sides_ok eqv) = ((true, true, true, true), (true, true, true, true)). Proof. vm_compute. reflexivity. Qed.
End Sides.
