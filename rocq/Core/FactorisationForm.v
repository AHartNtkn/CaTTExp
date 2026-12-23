(* The two forms of "a lift is cocartesian" are equivalent (spec/kernel-summary.md §7;
   notes/fib-by-a-cocartesian-arrow.md §3, step 3). Over E, X, p, T, g, f, φ, α, o, ℓ, c:

     χ(ℓ) : L → R(ℓ) has an inverse   iff   P : L → Q has one,

   where Q is the object of factorisations through f, and an inverse of m : A → B is an element
   x : A ≡ B with a cell |x| ≡ m. By Core/CocartesianEquiv.v, `move` : R(ℓ) → Q has one and
   χ(ℓ) ; move ≡ P. What is added is that such maps are closed under composites and
   cancellation, which are coherences: [after] and [cancel]. In the kernel's table. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Definition ar_ (a b x : Tm name) := arrow_of n_cell star a b x.

(* A, B, C, x : A ≡ B, y : B ≡ C, m, |x| ≡ m, n, |y| ≡ n, q, m ; n ≡ q give A ≡ C and |·| ≡ q *)
Definition D_after : list (Ty name) := [star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); ob 0 1; eqv (ob 0 1) (ar_ (v 0) (v 1) (v 3)) (v 5);
  ob 1 2; eqv (ob 1 2) (ar_ (v 1) (v 2) (v 4)) (v 7); ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 5) (v 2) (v 7)) (v 9)].
Definition after (s : list (Tm name)) := under (firstn 5 D_after) star (v 0) (v 2) (firstn 5 s).
Definition after_arrow (s : list (Tm name)) := under D_after (ob 0 2) (ar_ (v 0) (v 2) (after (map v (seq 0 5)))) (v 9) s.
(* A, B, C, z : A ≡ C, y : B ≡ C, q, |z| ≡ q, n, |y| ≡ n, m, m ; n ≡ q give A ≡ B and |·| ≡ m *)
Definition D_cancel : list (Ty name) := [star; star; star; eqv star (v 0) (v 2); eqv star (v 1) (v 2); ob 0 2; eqv (ob 0 2) (ar_ (v 0) (v 2) (v 3)) (v 5);
  ob 1 2; eqv (ob 1 2) (ar_ (v 1) (v 2) (v 4)) (v 7); ob 0 1; eqv (ob 0 2) (comp (v 0) (v 1) (v 9) (v 2) (v 7)) (v 5)].
Definition cancel (s : list (Tm name)) := under (firstn 5 D_cancel) star (v 0) (v 1) (firstn 5 s).
(* y backwards, and m ≡ q ; |y|⁻¹ ≡ |·| *)
Definition y_back := ar_ (v 2) (v 1) (under [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) [v 1; v 2; v 4]).
Definition q_back := comp (v 0) (v 2) (v 5) (v 1) y_back.
Definition cancel_1 := subst_tm (under [star; star; star; eqv star (v 1) (v 2); ob 1 2; eqv (ob 1 2) (ar_ (v 1) (v 2) (v 3)) (v 4); ob 0 1; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 6) (v 2) (v 4)) (v 7)]
  (ob 0 1) (v 6) (comp (v 0) (v 2) (v 7) (v 1) (ar_ (v 2) (v 1) (under [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) [v 1; v 2; v 3])))
  [v 0; v 1; v 2; v 4; v 7; v 8; v 9; v 5; v 10]).
Definition cancel_2 := subst_tm (under (firstn 7 D_cancel) (ob 0 1) (ar_ (v 0) (v 1) (cancel (map v (seq 0 5)))) q_back (map v (seq 0 7))).
Definition cancel_arrow (s : list (Tm name)) :=
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 4) (v 3)] (ob 0 1) (v 2) (v 4)
    (map (fun t => subst_tm t (list_sub s)) [v 0; v 1; ar_ (v 0) (v 1) (cancel (map v (seq 0 5))); q_back; v 9]
      ++ [cancel_2 (list_sub s); cancel_1 (list_sub s)]).
Local Ltac computed := apply ck_tm; vm_cast_no_check (eq_refl true).
Theorem after_ok : (ok_ctx name T (ctx_of D_after) * ok_tm name T (ctx_of D_after) (after (map v (seq 0 11))) (eqv star (v 0) (v 2)) *
  ok_tm name T (ctx_of D_after) (after_arrow (map v (seq 0 11))) (eqv (ob 0 2) (ar_ (v 0) (v 2) (after (map v (seq 0 11)))) (v 9)))%type.
Proof. repeat split; [apply ctx_checked; vm_compute; reflexivity|computed|computed]. Qed.
Theorem cancel_ok : (ok_ctx name T (ctx_of D_cancel) * ok_tm name T (ctx_of D_cancel) (cancel (map v (seq 0 11))) (eqv star (v 0) (v 1)) *
  ok_tm name T (ctx_of D_cancel) (cancel_arrow (map v (seq 0 11))) (eqv (ob 0 1) (ar_ (v 0) (v 1) (cancel (map v (seq 0 11)))) (v 9)))%type.
Proof. repeat split; [apply ctx_checked; vm_compute; reflexivity|computed|computed]. Qed.

(* The inverse of `move`, and the two contexts: a lift with an inverse of χ(ℓ), and one with an inverse of P *)
Definition mvi := inverse_of n_cell R Q mv bk bk_mv mv_bk.
Definition mva := inverse_arrow n_cell R Q mv bk bk_mv mv_bk.
Definition with_chi : Ctx name := extend (extend Par (cocart1 n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9))) (cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9) (v 11)).
Definition with_P : Ctx name := extend (extend Par (eqv star L Q)) (eqv (hom L Q) (ar_ L Q (v 11)) P_l).
Definition to_P := [L; R; Q; v 11; mvi; chi_l; v 12; mv; mva; P_l; chi_move].
Definition to_chi := [L; R; Q; v 11; mvi; P_l; v 12; mv; mva; chi_l; chi_move].
Lemma cast G t A t' A' : ok_tm name T G t A -> t = t' -> A = A' -> ok_tm name T G t' A'. Proof. now intros d <- <-. Qed.
Lemma weaken A B : ok_ctx name T (extend (extend Par A) B) -> forall t C D, ok_tm name T Par t C ->
  C = D -> ok_tm name T (extend (extend Par A) B) t D.
Proof.
  intros w t C D d <-. rewrite <- (proj1 (proj2 (subst_ids 11)) t), <- (proj1 (subst_ids 11) C). refine (Kernel.kernel_subst _ _ Par _ (ids 11) t C parameters _ d).
  apply (ids_into name T Par); [|exact parameters]. intros i E h. pose proof (lookup_below _ _ _ h) as l. change (len Par) with 11 in l.
  cbn [lookup len]. change (len Par) with 11. destruct (Nat.eqb_spec i 12); [lia|]. destruct (Nat.eqb_spec i 11); [lia|exact h].
Qed.
Local Ltac entries := unfold list_sub, ctx_of; cbn [fold_left]; repeat (refine (ok_snoc _ _ _ _ _ _ _ _ _); [|solve [eassumption]]); constructor.
Lemma after_entries G a b c x y m n q ex ey e : ok_tm name T G a star -> ok_tm name T G b star -> ok_tm name T G c star ->
  ok_tm name T G x (eqv star a b) -> ok_tm name T G y (eqv star b c) -> ok_tm name T G m (hom a b) -> ok_tm name T G ex (eqv (hom a b) (ar_ a b x) m) ->
  ok_tm name T G n (hom b c) -> ok_tm name T G ey (eqv (hom b c) (ar_ b c y) n) -> ok_tm name T G q (hom a c) -> ok_tm name T G e (eqv (hom a c) (comp a b m c n) q) ->
  ok_sub name T G (list_sub [a; b; c; x; y; m; ex; n; ey; q; e]) (ctx_of D_after).
Proof. intros. unfold D_after. entries. Qed.
Lemma cancel_entries G a b c z y m n q ez ey e : ok_tm name T G a star -> ok_tm name T G b star -> ok_tm name T G c star ->
  ok_tm name T G z (eqv star a c) -> ok_tm name T G y (eqv star b c) -> ok_tm name T G q (hom a c) -> ok_tm name T G ez (eqv (hom a c) (ar_ a c z) q) ->
  ok_tm name T G n (hom b c) -> ok_tm name T G ey (eqv (hom b c) (ar_ b c y) n) -> ok_tm name T G m (hom a b) -> ok_tm name T G e (eqv (hom a c) (comp a b m c n) q) ->
  ok_sub name T G (list_sub [a; b; c; z; y; q; ez; n; ey; m; e]) (ctx_of D_cancel).
Proof. intros. unfold D_cancel. entries. Qed.
Local Ltac old w d := exact (weaken _ _ w _ _ _ d eq_refl).
Theorem from_chi : ok_ctx name T with_chi * ok_sub name T with_chi (list_sub to_P) (ctx_of D_after).
Proof.
  assert (w : ok_ctx name T with_chi) by (apply ctx_checked; vm_compute; reflexivity). split; [exact w|].
  destruct move_invertible as [i j]. unfold to_P. refine (after_entries with_chi L R Q (v 11) mvi chi_l mv P_l (v 12) mva chi_move _ _ _ _ _ _ _ _ _ _ _); [computed|computed|computed|computed|old w i|computed|computed|computed|old w j|computed|computed].
Qed.
Theorem from_P : ok_ctx name T with_P * ok_sub name T with_P (list_sub to_chi) (ctx_of D_cancel).
Proof.
  assert (w : ok_ctx name T with_P) by (apply ctx_checked; vm_compute; reflexivity). split; [exact w|].
  destruct move_invertible as [i j]. unfold to_chi. refine (cancel_entries with_P L R Q (v 11) mvi chi_l mv P_l (v 12) mva chi_move _ _ _ _ _ _ _ _ _ _ _); [computed|computed|computed|computed|old w i|computed|computed|computed|old w j|computed|computed].
Qed.
(* ℓ cocartesian gives an inverse of P, and back, in the types of Core/FibData.v *)
Lemma after_at a b c x y m ex n ey q e : let s := [a; b; c; x; y; m; ex; n; ey; q; e] in
  subst_tm (after (map v (seq 0 11))) (list_sub s) = after s /\ subst_tm (after_arrow (map v (seq 0 11))) (list_sub s) = after_arrow s /\
  subst_ty (eqv (ob 0 2) (ar_ (v 0) (v 2) (after (map v (seq 0 11)))) (v 9)) (list_sub s) = eqv (hom a c) (ar_ a c (after s)) q.
Proof. vm_compute. repeat split. Qed.
Lemma cancel_at a b c z y q ez n ey m e : let s := [a; b; c; z; y; q; ez; n; ey; m; e] in
  subst_tm (cancel (map v (seq 0 11))) (list_sub s) = cancel s /\ subst_tm (cancel_arrow (map v (seq 0 11))) (list_sub s) = cancel_arrow s /\
  subst_ty (eqv (ob 0 1) (ar_ (v 0) (v 1) (cancel (map v (seq 0 11)))) (v 9)) (list_sub s) = eqv (hom a b) (ar_ a b (cancel s)) m.
Proof. vm_compute. repeat split. Qed.
Theorem chi_gives_P : (ok_tm name T with_chi (after to_P) (eqv star L Q) *
  ok_tm name T with_chi (after_arrow to_P) (eqv (hom L Q) (ar_ L Q (after to_P)) P_l))%type.
Proof.
  destruct from_chi as [w d], after_ok as [[wD a] b]. destruct (after_at L R Q (v 11) mvi chi_l (v 12) mv mva P_l chi_move) as [e1 [e2 e3]].
  split; [exact (cast _ _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ wD d a) e1 eq_refl)|exact (cast _ _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ wD d b) e2 e3)].
Qed.
Theorem P_gives_chi : (ok_tm name T with_P (cancel to_chi) (cocart1 n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9)) *
  ok_tm name T with_P (cancel_arrow to_chi) (cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 9) (cancel to_chi)))%type.
Proof.
  destruct from_P as [w d], cancel_ok as [[wD a] b]. destruct (cancel_at L R Q (v 11) mvi P_l (v 12) mv mva chi_l chi_move) as [e1 [e2 e3]].
  split; [exact (cast _ _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ wD d a) e1 eq_refl)|exact (cast _ _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ wD d b) e2 e3)].
Qed.
Print Assumptions chi_gives_P.
Print Assumptions P_gives_chi.
