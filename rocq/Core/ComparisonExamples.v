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
