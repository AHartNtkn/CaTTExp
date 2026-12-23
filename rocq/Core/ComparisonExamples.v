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
Definition Hhat := via rule_ false DH [2; 5] goal S3 (eqv (o (v 0) (v 1)) (v 2) (v 3))
  (args [ob (v 0); v 0; tm_ (v 0) (v 0) (rf star (v 0)) (H_ (v 0) (v 1)); H_ (v 0) (tm_ (v 0) (v 0) (rf star (v 0)) (v 1)); G0_ (v 0) (v 1)]) (ids 6).
Example former_ok : checks name TG 40 DH Hhat goal = true. Proof. vm_compute. reflexivity. Qed.
(* refused at the type where H has the first copy of h on the right *)
Definition goal' := eqv (o (ob (v 1)) (v 1)) (tm_ (v 0) (v 1) (v 2) (H_ (v 0) (v 3))) (tm_ (v 0) (v 1) (v 2) (v 3)).
Example former_wrong : checks name TG 40 DH Hhat goal' = false. Proof. vm_compute. reflexivity. Qed.
