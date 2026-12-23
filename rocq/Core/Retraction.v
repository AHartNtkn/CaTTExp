(* The transport of a fibration at identities (notes/universality-from-last-structures.md §5).

   Let p : E → X have the data of Fib(X) (Core/FibData.v): T = p ↓ X with q : T → E, d : T → X and
   uni : q ; p → d, the transport α : T → E and ℓ : q → α.
     [transport_id]   for t : W → T and b₀ : t ; (q ; p) ≡ t ; d with |b₀| ≡ t ◃ uni there is
                      ā : t ; q ≡ t ; α with |ā| ≡ t ◃ ℓ
     [retraction]     η ; α ≡ 1, for η : E → T given by (1, p, 1 ; p ≡ p).
   So E is a retract of T. The first is [over_identity] at a := ℓ, since (t ◃ ℓ) ▹ p is t ◃ uni
   followed by the inverse of t ◃ o. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.CocartesianForm Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.DescExamples Core.Equations Core.OverIdentity.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation ar := (arrow_of n_cell).
Local Notation sym_ := (sym_ n_cell). Local Notation trans_ := (trans_ n_cell).
Local Ltac computed := apply ck_sound; vm_cast_no_check (eq_refl true).

(* If |β| ≡ n for β : f ≡ g, then n moved along u : f′ ≡ f and w : g′ ≡ g is |[moved]| *)
Definition D9 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); cl 0 1 2 3; eqv (cl 0 1 2 3) (ar (ob 0 1) (v 2) (v 3) (v 4)) (v 5);
  ob 0 1; eqv (ob 0 1) (v 7) (v 2); ob 0 1; eqv (ob 0 1) (v 9) (v 3)].
Definition moved s := under D9 (ob 0 1) (v 7) (v 9) s.
Definition moved_ok s := under D9 (cl 0 1 7 9) (ar (ob 0 1) (v 7) (v 9) (moved (map v (seq 0 11)))) (carry (v 0) (v 1) (v 7) (v 9) (v 2) (v 3) (v 8) (v 10) (v 5)) s.
(* f, g, h : W → X, b₀ : f ≡ g, s : h ≡ g, y : f → h: |b₀ ; s⁻¹| ≡ y if y ; |s| ≡ r ≡ |b₀| *)
Definition D10 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 5) (v 3)].
Definition quot s := under D10 (ob 0 1) (v 2) (v 5) s.
Definition back_c W X g h s := ar (hom W X) g h (sym_ W X h g s).
Definition quot_1 s := under D10 (cl 0 1 2 5) (ar (ob 0 1) (v 2) (v 5) (quot (map v (seq 0 7)))) (comp2 (v 0) (v 1) (v 2) (v 3) (ar (ob 0 1) (v 2) (v 3) (v 4)) (v 5) (back_c (v 0) (v 1) (v 3) (v 5) (v 6))) s.
Definition congc W X f g h x y q z := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 5) (v 6); cl 0 1 3 4]
  (cl 0 1 2 4) (cc 0 1 2 3 5 4 8) (cc 0 1 2 3 6 4 8) [W; X; f; g; h; x; y; q; z].
(* y ; |s|, then |s⁻¹| *)
Definition D11 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 3) (v 5)].
Definition cancel s := under D11 (cl 0 1 2 3) (comp2 (v 0) (v 1) (v 2) (v 5) (comp2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (ar (ob 0 1) (v 3) (v 5) (v 6))) (v 3) (back_c (v 0) (v 1) (v 5) (v 3) (v 6))) (v 4) s.
Definition symc W X f g x y q := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5)] (cl 0 1 2 3) (v 5) (v 4) [W; X; f; g; x; y; q].

(* 1. X, E, p, α, o, ℓ, c, the inverse of χ(ℓ), W, t, b₀, |b₀| ≡ t ◃ uni *)
Section At.
Context (W t : Tm name).
Definition TT := comma n_st (v 1) (v 0) (v 2). Definition q_ := pr n_st (v 1) (v 0) (v 2). Definition d_ := cod n_st (v 1) (v 0) (v 2). Definition r_ := uni n_st (v 1) (v 0) (v 2).
Definition qp := comp TT (v 1) q_ (v 0) (v 2). Definition ap := comp TT (v 1) (v 3) (v 0) (v 2).
Definition at_X m := comp W TT t (v 0) m. Definition at_E m := comp W TT t (v 1) m.
Definition t_uni := lwhisker W TT t (v 0) qp d_ r_.
End At.
Definition Fi : Ctx name := fib n_st n_cell.
Definition W9 := v 9. Definition t10 := v 10.
Definition Qt : Ctx name := let H := hom W9 (v 0) in extend (extend (extend (extend Fi star) (hom W9 TT)) (eqv H (at_X W9 t10 qp) (at_X W9 t10 d_)))
  (eqv (arr H (at_X W9 t10 qp) (at_X W9 t10 d_)) (ar H (at_X W9 t10 qp) (at_X W9 t10 d_) (v 11)) (t_uni W9 t10)).
Definition fq := at_X W9 t10 qp. Definition fd := at_X W9 t10 d_. Definition fa := at_X W9 t10 ap.
Definition t_o := under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) [W9; TT; t10; v 0; ap; d_; v 4].
Definition lp := whisker TT (v 1) q_ (v 3) (v 5) (v 0) (v 2).
Definition t_lp := lwhisker W9 TT t10 (v 0) qp ap lp.
Definition arc W X f g b := ar (hom W X) f g b.
(* W, T, t, E, q, α, ℓ, X, p, d, o, uni, c *)
Definition Dc : list (Ty name) := let qp := comp (v 1) (v 3) (v 4) (v 7) (v 8) in let ap := comp (v 1) (v 3) (v 5) (v 7) (v 8) in
  [star; star; ob 0 1; star; ob 1 3; ob 1 3; cl 1 3 4 5; star; ob 3 7; ob 1 7; eqv (ob 1 7) ap (v 9); arr (ob 1 7) qp (v 9);
   eqv (arr (ob 1 7) qp (v 9)) (comp2 (v 1) (v 7) qp ap (whisker (v 1) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 9) (ar (ob 1 7) ap (v 9) (v 10))) (v 11)].
Definition t_c := let qp := comp (v 1) (v 3) (v 4) (v 7) (v 8) in let ap := comp (v 1) (v 3) (v 5) (v 7) (v 8) in let f x := comp (v 0) (v 1) (v 2) (v 7) x in
  under Dc (arr (ob 0 7) (f qp) (f (v 9)))
   (comp2 (v 0) (v 7) (f qp) (f ap) (lwhisker (v 0) (v 1) (v 2) (v 7) qp ap (whisker (v 1) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))) (f (v 9))
     (ar (ob 0 7) (f ap) (f (v 9)) (under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) [v 0; v 1; v 2; v 7; ap; v 9; v 10])))
   (lwhisker (v 0) (v 1) (v 2) (v 7) qp (v 9) (v 11))
   [W9; TT; t10; v 1; q_; v 3; v 5; v 0; v 2; d_; v 4; r_; v 6].
Definition b1 := quot [W9; v 0; fq; fd; v 11; fa; t_o].
Definition bk := back_c W9 (v 0) fd fa t_o.
Definition b0c := arc W9 (v 0) fq fd (v 11).
Definition tuni := t_uni W9 t10.
Definition ylo := comp2 W9 (v 0) fq fa t_lp fd (arc W9 (v 0) fa fd t_o).
Definition cb x := comp2 W9 (v 0) fq fd x fa bk.
Definition b1_ok := let tr := trans_ W9 (v 0) fq fa in
  tr (arc W9 (v 0) fq fa b1) (cb b0c) t_lp (quot_1 [W9; v 0; fq; fd; v 11; fa; t_o])
   (tr (cb b0c) (cb tuni) t_lp (congc W9 (v 0) fq fd fa b0c tuni (v 12) bk)
    (tr (cb tuni) (cb ylo) t_lp (congc W9 (v 0) fq fd fa tuni ylo (symc W9 (v 0) fq fd ylo tuni t_c) bk)
      (cancel [W9; v 0; fq; fa; t_lp; fd; t_o]))).
(* (t ; f) ; p ≡ t ; (f ; p) *)
Definition as3 f := under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5] (ob 0 5) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)))
  [W9; TT; t10; v 1; f; v 0; v 2].
Definition tE f := comp W9 (v 1) (at_E W9 t10 f) (v 0) (v 2).
Definition l9 := [W9; v 0; fq; fa; b1; t_lp; b1_ok; tE q_; as3 q_; tE (v 3); as3 (v 3)].
Definition b_ := moved l9.
Definition Ylp := whisker W9 (v 1) (at_E W9 t10 q_) (at_E W9 t10 (v 3)) (lwhisker W9 TT t10 (v 1) q_ (v 3) (v 5)) (v 0) (v 2).
Definition Ds : list (Ty name) := [star; star; ob 0 1; star; ob 1 3; ob 1 3; cl 1 3 4 5; star; ob 3 7].
Definition a3 f := under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5] (ob 0 5) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)))
  [v 0; v 1; v 2; v 3; f; v 7; v 8].
Definition ylp_ok := let c1 f := comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) f) (v 7) (v 8) in let c2 f := comp (v 0) (v 1) (v 2) (v 7) (comp (v 1) (v 3) f (v 7) (v 8)) in
  under Ds (arr (ob 0 7) (c1 (v 4)) (c1 (v 5)))
   (carry (v 0) (v 7) (c1 (v 4)) (c1 (v 5)) (c2 (v 4)) (c2 (v 5)) (a3 (v 4)) (a3 (v 5)) (lwhisker (v 0) (v 1) (v 2) (v 7) (comp (v 1) (v 3) (v 4) (v 7) (v 8)) (comp (v 1) (v 3) (v 5) (v 7) (v 8)) (whisker (v 1) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))))
   (whisker (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (v 8))
   [W9; TT; t10; v 1; q_; v 3; v 5; v 0; v 2].
Definition b_ok := trans_ W9 (v 0) (tE q_) (tE (v 3)) (arc W9 (v 0) (tE q_) (tE (v 3)) b_) (carry W9 (v 0) (tE q_) (tE (v 3)) fq fa (as3 q_) (as3 (v 3)) t_lp) Ylp (moved_ok l9) ylp_ok.

Definition s_b : list (Tm name) := [v 1; v 0; v 2; TT; q_; v 3; v 5; v 7; v 8; W9; t10; b_; b_ok].
Definition tid := subst_tm over_id (list_sub s_b). Definition tid_ok := subst_tm over_id_ok (list_sub s_b).
Definition ids_to n : list (Tm name) := map v (seq 0 n).
Lemma Qt_ok : ok_ctx name T Qt. Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Lemma s_b_ok : ok_sub name T Qt (list_sub s_b) Pa.
Proof.
  unfold s_b, list_sub, Pa, ctx_of. cbn [fold_left].
  repeat match goal with |- ok_sub _ _ _ (sub_extend _ _) _ => apply ok_snoc end; try computed. constructor.
Qed.
Definition LA := lwhisker W9 TT t10 (v 1) q_ (v 3) (v 5).
Theorem transport_id : (ok_tm name T Qt tid (eqv (hom W9 (v 1)) (at_E W9 t10 q_) (at_E W9 t10 (v 3))) *
  ok_tm name T Qt tid_ok (eqv (arr (hom W9 (v 1)) (at_E W9 t10 q_) (at_E W9 t10 (v 3))) (arc W9 (v 1) (at_E W9 t10 q_) (at_E W9 t10 (v 3)) tid) LA))%type.
Proof.
  destruct over_identity as [x y].
  split; [exact (Kernel.kernel_subst _ _ Pa Qt _ _ _ Pa_ok s_b_ok x)|exact (Kernel.kernel_subst _ _ Pa Qt _ _ _ Pa_ok s_b_ok y)].
Qed.

(* 2. η : E → T *)
Definition gC : list (Tm name) := [v 1; v 0; v 2].
Definition lam_p : Tm name := under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) (v 2) [v 1; v 0; v 2].
Definition one_p := comp (v 1) (v 1) (unit_ star (v 1)) (v 0) (v 2).
Definition se := [v 1; unit_ star (v 1); v 2; ar (hom (v 1) (v 0)) one_p (v 2) lam_p].
Definition eta := last_lift n_st 3 comma_sig gC se.
Definition Call := last_all n_st 3 comma_sig gC. Definition hsC := last_lifts n_st 3 comma_sig gC se.
Definition eE := endn 3 comma_sig 1 0 1 se Call hsC gC. Definition eX := endn 3 comma_sig 1 0 2 se Call hsC gC.
Definition eU := cell_n 3 comma_sig 1 0 2 se Call hsC gC.
(* η ; (q ; p) ≡ 1 ; p *)
Definition et1 := after_c (v 1) (v 1) (unit_ star (v 1)) TT eta q_ (v 0) (v 2) eE.
Definition n1 := comp (v 1) TT eta (v 0) qp. Definition n2 := comp (v 1) TT eta (v 0) d_.
Definition SS f g q := sym_ (v 1) (v 0) f g q.
Definition car := carry (v 1) (v 0) one_p (v 2) n1 n2 et1 eX (t_uni (v 1) eta).
(* m′ is m carried back, for m = m′ carried *)
Definition D12 : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 2); ob 0 1; eqv (ob 0 1) (v 6) (v 3); cl 0 1 2 3].
Definition uncarry s := under D12 (cl 0 1 2 3) (carry (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (sym_ (v 0) (v 1) (v 4) (v 2) (v 5)) (sym_ (v 0) (v 1) (v 6) (v 3) (v 7)) (carry (v 0) (v 1) (v 4) (v 6) (v 2) (v 3) (v 5) (v 7) (v 8))) (v 8) s.
Definition l0 := [v 1; v 0; one_p; v 2; lam_p; car; eU; n1; SS one_p n1 et1; n2; SS (v 2) n2 eX].
Definition b0 := moved l0.
Definition b0_ok := trans_ (v 1) (v 0) n1 n2 (arc (v 1) (v 0) n1 n2 b0) (carry (v 1) (v 0) n1 n2 one_p (v 2) (SS one_p n1 et1) (SS (v 2) n2 eX) car) (t_uni (v 1) eta)
  (moved_ok l0) (uncarry [v 1; v 0; n1; n2; one_p; et1; v 2; eX; t_uni (v 1) eta]).
Definition s_e : list (Tm name) := ids_to 9 ++ [v 1; eta; b0; b0_ok].
Lemma s_e_ok : ok_sub name T Fi (list_sub s_e) Qt.
Proof.
  unfold s_e, ids_to, list_sub, Qt. cbn [map seq app fold_left].
  apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [exact (ids_into name T Fi Fi (fun i A h => h) fib_ok)|]|]|]|]; computed.
Qed.
Definition e_q := comp (v 1) TT eta (v 1) q_. Definition e_a := comp (v 1) TT eta (v 1) (v 3).
Definition one_E := unit_ star (v 1).
Definition eta_id := subst_tm tid (list_sub s_e). Definition eta_id_ok := subst_tm tid_ok (list_sub s_e).
Theorem unit_lift : (ok_tm name T Fi eta_id (eqv (hom (v 1) (v 1)) e_q e_a) *
  ok_tm name T Fi eta_id_ok (eqv (arr (hom (v 1) (v 1)) e_q e_a) (arc (v 1) (v 1) e_q e_a eta_id) (lwhisker (v 1) TT eta (v 1) q_ (v 3) (v 5))))%type.
Proof.
  destruct transport_id as [x y].
  split; [exact (Kernel.kernel_subst _ _ Qt Fi _ _ _ Qt_ok s_e_ok x)|exact (Kernel.kernel_subst _ _ Qt Fi _ _ _ Qt_ok s_e_ok y)].
Qed.
(* η ; α ≡ η ; q ≡ 1 *)
(* over x, y : ⋆ with its two ends put equal by the substitution: a context in which
   the maps are loops x → x is no pasting context (S136 (H): the planar rule reads
   such a pattern as the globular rule does) *)
Definition D13 : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 3) (v 4)].
Definition join13 := under D13 (ob 0 1) (v 4) (v 2) (map v (seq 0 7)).
Lemma join13_ok : ok_ctx name T (ctx_of D13) * ok_tm name T (ctx_of D13) join13 (eqv (ob 0 1) (v 4) (v 2)). Proof. computed. Qed.
Definition ret := subst_tm join13 (list_sub [v 1; v 1; one_E; e_q; e_a; eE; eta_id]).
Theorem retraction : (ok_tm name T Fi eta (hom (v 1) TT) * ok_tm name T Fi ret (eqv (hom (v 1) (v 1)) (comp (v 1) TT eta (v 1) (v 3)) (unit_ star (v 1))))%type.
Proof.
  destruct unit_lift as [x _]. split; [computed|]. destruct join13_ok as [w j].
  refine (Kernel.kernel_subst _ _ (ctx_of D13) Fi _ _ _ w _ j).
  unfold list_sub, D13, ctx_of. cbn [fold_left].
  apply ok_snoc; [|exact x]. repeat match goal with |- ok_sub _ _ _ (sub_extend _ _) _ => apply ok_snoc end; try computed. constructor.
Qed.

Print Assumptions transport_id.
Print Assumptions retraction.
