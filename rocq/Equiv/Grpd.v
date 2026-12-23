(* Object data for grpd_1 in the kernel without marks
   (notes/grpd-items-under-equiv.md §2, notes/grpd-k-cotensor.md §§1–2).

   A grpd_1 datum on an object C is a plain telescope, with no tag and no
   mark: s : C₁C → C, ε : s ; d ⇒ 1_{C₁C}, and an element (c, w) of Inv(ε),
   that is c : s ; d ≡ 1 and w : |c| ≡ ε. Nothing reads it except terms.
   The terms below use only c. So they hold as well for the datum of the
   kernel sheet (§4), which is s and one ≡ entry s ; d ≡ 1: put that entry
   for c.

   The term use1 is the step (a ⇒ b) of Lemma U at the universal cell: from
   the datum, an element of Inv(u) for the universal cell u : r ⇒ t of the
   cotensor. It moves Inv along c (an ≡ between 1-cells), and conjugates by
   coherences. It is not yet use_1 of spec ch. 3 §3.3, which is for any cell
   θ into C: that still needs the step from u to θ by β, and the levels
   above 1. Lemma R at k = 1 is a derived term s ≡ r.

   The cotensor C₁C = [I, C] has no former in rocq/Equiv yet. It enters as
   context variables (a signature, read as a context):
     r, t : C₁C → C, the end legs, and u : r ⇒ t, the universal cell;
     d : C → C₁C, the degenerate cell Λ(1, 1, 1_{1_C});
     ζr : d ; r ⇒ 1_C and ζt : d ; t ⇒ 1_C, the β-cells at the legs;
     βu : (d ◁ u) ; ζt ⇛ ζr ; 1_{1_C}, the β-cell at u (a cylinder).
   ζr and ζt, each with its element of Inv, are what the witness `cmp` of
   notes/kernel-without-marks-rules.md (BREP-β) gives, by path and path°.
   u and βu, with βu's element of Inv, are the former's up to unitors and
   associators, derived: in rocq/Kernel/GrpdCotensorExamples.v the
   universal cell is t₁ ⇒ r₁ ; 1_C and β at it has associators and unitors
   on both sides. Our u is that cell followed by a right unitor, and our r
   is the leg that file calls t₁, since the limit reads the arrow backwards
   (spec ch. 6 §6.5, "Why Θ°"). So this context has a substitution from the
   real cotensor, and both terms transfer (by hand, checked in the honesty
   review of PR 2736, not by machine). These are replaced by the formers
   when rocq/Equiv or rocq/Core has them.

   Every helper is checked only through the examples in GrpdExamples.v. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Equiv.Syntax Equiv.Rules Equiv.Catt Equiv.Derived.
Import ListNotations.

Definition ctx (l : list Ty) : Ctx := fold_left extend l empty.
Definition subs_from (s : Sub) (l : list Tm) : Sub := fold_left sub_extend l s.
Definition subs (l : list Tm) : Sub := subs_from sub_empty l.
Definition v := var.

(* Composition of 1-cells x → y → z and the unit at x. *)
Definition c0 (x y z p q : Tm) : Tm := comp star x y z p q.
Definition u0 (x : Tm) : Tm := unit star x.

(* Whiskering x ◁ u for x : P → Q and u : r ⇒ t with r, t : Q → R. *)
Definition wh_ctx : Ctx :=
  ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3); arr star (v 1) (v 3);
       arr (arr star (v 1) (v 3)) (v 4) (v 5)].
Definition wh_ty : Ty :=
  arr (arr star (v 0) (v 3)) (c0 (v 0) (v 1) (v 3) (v 2) (v 4)) (c0 (v 0) (v 1) (v 3) (v 2) (v 5)).
Definition wh (P Q R x r t u : Tm) : Tm := coh wh_ctx wh_ty (subs [P; Q; x; R; r; t; u]).

(* Left unitor 1 ; f ⇒ f and its inverse, f : P → Q. *)
Definition disk1 : Ctx := ctx [star; star; arr star (v 0) (v 1)].
Definition lunit (P Q f : Tm) : Tm :=
  coh disk1 (arr (arr star (v 0) (v 1)) (c0 (v 0) (v 0) (v 1) (u0 (v 0)) (v 2)) (v 2)) (subs [P; Q; f]).
Definition lunit_inv (P Q f : Tm) : Tm :=
  coh disk1 (arr (arr star (v 0) (v 1)) (v 2) (c0 (v 0) (v 0) (v 1) (u0 (v 0)) (v 2))) (subs [P; Q; f]).

(* Associator (p ; q) ; r ⇒ p ; (q ; r) over a cell type A, and its inverse. *)
Definition assoc_gen (inv : bool) (A : Ty) (x y z w p q r : Tm) : Tm :=
  let '(Sp, G, s) := sphere A in
  let n := len Sp in
  let X := var n in let Y := var (n+1) in let Pv := var (n+2) in let Z := var (n+3) in
  let Qv := var (n+4) in let W := var (n+5) in let Rv := var (n+6) in
  let D := extend (extend (extend (extend (extend (extend (extend Sp G) G) (arr G X Y)) G)
                  (arr G Y Z)) G) (arr G Z W) in
  let lhs := comp G X Z W (comp G X Y Z Pv Qv) Rv in
  let rhs := comp G X Y W Pv (comp G Y Z W Qv Rv) in
  coh D (if inv then arr (arr G X W) rhs lhs else arr (arr G X W) lhs rhs)
      (subs_from s [x; y; p; z; q; w; r]).
Definition assoc := assoc_gen false.
Definition assoc_inv := assoc_gen true.

(* 1_{s ; f} ⇒ s ◁ 1_f, for s : P → Q, f : Q → R. *)
Definition wu_ctx : Ctx := ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3)].
Definition wu (P Q R s f : Tm) : Tm :=
  let sf := c0 (v 0) (v 1) (v 3) (v 2) (v 4) in
  coh wu_ctx (arr (arr (arr star (v 0) (v 3)) sf sf) (unit (arr star (v 0) (v 3)) sf)
                  (wh (v 0) (v 1) (v 3) (v 2) (v 4) (v 4) (unit (arr star (v 1) (v 3)) (v 4))))
      (subs [P; Q; s; R; f]).

(* An element of Inv for a coherence of the coherence case. *)
Definition inv_coh_cell (k : Tm) : Tm := path k wcoh.
Definition inv_coh_data (k : Tm) : Tm := path_co k wcoh.

Section Cancel.
(* From Inv(φ ; ψ) = (c1, w1) and Inv(ψ) = (c2, w2), an element of Inv(φ),
   for φ : a → b and ψ : b → z over A. *)
Variable Gam : Ctx.
Variable A : Ty.
Variables a b z phi psi c1 w1 c2 w2 : Tm.
Definition psi_inv : Tm := inverse Gam A b z c2.
Definition cancel_cell : Tm := Inv_comp_cell Gam A a z b c1 (sym Gam A b z c2).
Definition cancel_chain : Tm :=
  chain Gam (arr A a b) (comp A a z b (comp A a b z phi psi) psi_inv)
    (comp A a b b phi (comp A b z b psi psi_inv))
    (path (assoc A a b z b phi psi psi_inv) wcoh)
    [(comp A a b b phi (unit A b),
      ap Gam (arr A b b) (arr A a b) (fun x => comp A a b b phi x) (comp A b z b psi psi_inv) (unit A b)
         (inv_r Gam A b z psi c2 w2));
     (phi, sym Gam (arr A a b) phi (comp A a b b phi (unit A b)) (runit A a b phi))].
Definition cancel_data : Tm :=
  trans Gam (arr A a b) (bar A a b cancel_cell) (comp A a z b (comp A a b z phi psi) psi_inv) phi
    (Inv_comp_data Gam A a z b (comp A a b z phi psi) psi_inv c1 w1 (sym Gam A b z c2) (refl psi_inv))
    cancel_chain.
End Cancel.

Section Whisker.
(* From Inv(φ) = (c, w), φ : f ⇒ g with f, g : Q → R, an element of
   Inv(s ◁ φ) for s : P → Q. The data is by ind on c. *)
Variable Gam : Ctx.
Variables P Q R s f g c w phi : Tm.
Let n := len Gam.
Let QR := arr star Q R.
Let PR := arr star P R.
Let F := fun y => c0 P Q R s y.
Let sf := F f.
Definition wl_cell : Tm := ap Gam QR PR F f g c.
Definition wl_motive : Ty :=
  eqv (arr PR sf (F (var n)))
      (bar PR sf (F (var n)) (ap Gam QR PR F f (var n) (var (S n))))
      (wh P Q R s f (var n) (bar QR f (var n) (var (S n)))).
Definition wl_base : Tm :=
  let x0 := bar PR sf sf (ap Gam QR PR F f f (refl f)) in
  chain Gam (arr PR sf sf) x0 (bar PR sf sf (refl sf))
    (ap Gam (eqv PR sf sf) (arr PR sf sf) (fun p => bar PR sf sf p) (ap Gam QR PR F f f (refl f)) (refl sf)
        (ind_comp Gam QR f (eqv PR sf (F (var n))) (id_sub Gam) (refl sf)))
    [(unit PR sf, bar_refl PR sf);
     (wh P Q R s f f (unit QR f), path (wu P Q R s f) wcoh);
     (wh P Q R s f f (bar QR f f (refl f)),
      ap Gam (arr QR f f) (arr PR sf sf) (fun x => wh P Q R s f f x) (unit QR f) (bar QR f f (refl f))
         (sym Gam (arr QR f f) (bar QR f f (refl f)) (unit QR f) (bar_refl QR f)))].
Definition wl_data : Tm :=
  trans Gam (arr PR sf (F g)) (bar PR sf (F g) wl_cell) (wh P Q R s f g (bar QR f g c)) (wh P Q R s f g phi)
    (ind Gam QR f wl_motive (id_sub Gam) wl_base g c)
    (ap Gam (arr QR f g) (arr PR sf (F g)) (fun x => wh P Q R s f g x) (bar QR f g c) phi w).
End Whisker.

Section Along.
(* Inv moves along an ≡ in a parameter: from Inv(F x) = (c0', w0), with
   F y : L y → Rt y over T for y : B, and e : x ≡ x', an element of
   Inv(F x'). Both parts are by ind on e. *)
Variable Gam : Ctx.
Variables (B T : Ty) (L Rt F : Tm -> Tm) (x x' e c0' w0 : Tm).
Let n := len Gam.
Definition along_c_at (y e' : Tm) : Tm :=
  ind Gam B x (eqv T (L (var n)) (Rt (var n))) (id_sub Gam) c0' y e'.
Definition along_motive : Ty :=
  eqv (arr T (L (var n)) (Rt (var n)))
      (bar T (L (var n)) (Rt (var n)) (along_c_at (var n) (var (S n)))) (F (var n)).
Definition along_base : Tm :=
  trans Gam (arr T (L x) (Rt x)) (bar T (L x) (Rt x) (along_c_at x (refl x))) (bar T (L x) (Rt x) c0') (F x)
    (ap Gam (eqv T (L x) (Rt x)) (arr T (L x) (Rt x)) (fun p => bar T (L x) (Rt x) p)
        (along_c_at x (refl x)) c0'
        (ind_comp Gam B x (eqv T (L (var n)) (Rt (var n))) (id_sub Gam) c0'))
    w0.
Definition along_cell : Tm := along_c_at x' e.
Definition along_data : Tm := ind Gam B x along_motive (id_sub Gam) along_base x' e.
End Along.

(* ---------------------------------------------------------------------- *)
(* The context: C, the cotensor stand-ins, and the datum (s, ε, c, w).    *)

Definition C := v 0.   Definition C1 := v 1.
Definition r := v 2.   Definition t := v 3.   Definition u := v 4.
Definition d := v 5.
Definition zr := v 6.  Definition czr := v 7.  Definition wzr := v 8.
Definition zt := v 9.  Definition czt := v 10. Definition wzt := v 11.
Definition bu := v 12. Definition cbu := v 13. Definition wbu := v 14.
Definition s := v 15.  Definition eps := v 16. Definition c := v 17.  Definition w := v 18.

Definition A0 := arr star C C.      (* C → C *)
Definition A1 := arr star C1 C.     (* C₁C → C *)
Definition B1 := arr star C1 C1.    (* C₁C → C₁C *)
Definition oneC := u0 C.
Definition one1 := u0 C1.
Definition dr := c0 C C1 C d r.
Definition dt := c0 C C1 C d t.
Definition sd := c0 C1 C C1 s d.
Definition du := wh C C1 C d r t u.           (* d ◁ u : d ; r ⇒ d ; t *)
Definition lam := unit A0 oneC.               (* the cone's cell 1_{1_C} *)
Definition bu_src := comp A0 dr dt oneC du zt.
Definition bu_tgt := comp A0 dr oneC oneC zr lam.

(* Inv(x) for x : a → b over A: c : a ≡ b, w : |c| ≡ x *)
Definition inv_entries (A : Ty) (a b x ci : Tm) : list Ty :=
  [eqv A a b; eqv (arr A a b) (bar A a b ci) x].

Definition stand_ins : list Ty :=
  [star; star; arr star C1 C; arr star C1 C; arr A1 r t; arr star C C1;
   arr A0 dr oneC] ++ inv_entries A0 dr oneC zr czr ++
  [arr A0 dt oneC] ++ inv_entries A0 dt oneC zt czt ++
  [arr (arr A0 dr oneC) bu_src bu_tgt] ++ inv_entries (arr A0 dr oneC) bu_src bu_tgt bu cbu.
(* the datum telescope over C *)
Definition datum : list Ty :=
  [arr star C1 C; arr B1 sd one1] ++ inv_entries B1 sd one1 eps c.
Definition Gam : Ctx := ctx (stand_ins ++ datum).

(* ---------------------------------------------------------------------- *)
(* use_1: an element of Inv(u), from the datum. The argument cc is the
   element's first component c; the refused example passes ε instead.     *)

Section Use1.
Variable cc : Tm.

(* 1. Inv(ζr ; 1) by (OP-inv), and along βu, Inv((d ◁ u) ; ζt). *)
Definition cell_a : Tm := Inv_comp_cell Gam A0 dr oneC oneC czr (inv_coh_cell lam).
Definition data_a : Tm :=
  Inv_comp_data Gam A0 dr oneC oneC zr lam czr wzr (inv_coh_cell lam) (inv_coh_data lam).
Definition data_b : Tm :=
  trans Gam (arr A0 dr oneC) (bar A0 dr oneC cell_a) bu_tgt bu_src data_a
    (sym Gam (arr A0 dr oneC) bu_src bu_tgt cbu).
(* 2. Inv(d ◁ u), cancelling ζt. *)
Definition cell_du : Tm := cancel_cell Gam A0 dr dt oneC cell_a czt.
Definition data_du : Tm := cancel_data Gam A0 dr dt oneC du zt cell_a data_b czt wzt.
(* 3. Inv(s ◁ (d ◁ u)). *)
Definition s_dr := c0 C1 C C s dr.
Definition s_dt := c0 C1 C C s dt.
Definition sdu_outer := wh C1 C C s dr dt du.
Definition cell_w : Tm := wl_cell Gam C1 C C s dr dt cell_du.
Definition data_w : Tm := wl_data Gam C1 C C s dr dt cell_du data_du du.
(* 4. Inv((s ; d) ◁ u), conjugating by associators. *)
Definition sd_r := c0 C1 C1 C sd r.
Definition sd_t := c0 C1 C1 C sd t.
Definition a_r := assoc star C1 C C1 C s d r.
Definition a_t := assoc_inv star C1 C C1 C s d t.
Definition conj2_inner := comp A1 sd_r s_dr s_dt a_r sdu_outer.
Definition conj2 := comp A1 sd_r s_dt sd_t conj2_inner a_t.
Definition cell_p : Tm := Inv_comp_cell Gam A1 sd_r s_dr s_dt (inv_coh_cell a_r) cell_w.
Definition data_p : Tm :=
  Inv_comp_data Gam A1 sd_r s_dr s_dt a_r sdu_outer (inv_coh_cell a_r) (inv_coh_data a_r) cell_w data_w.
Definition cell_q : Tm := Inv_comp_cell Gam A1 sd_r s_dt sd_t cell_p (inv_coh_cell a_t).
Definition data_q : Tm :=
  Inv_comp_data Gam A1 sd_r s_dt sd_t conj2_inner a_t cell_p data_p (inv_coh_cell a_t) (inv_coh_data a_t).
(* the coherence conj2 ⇛ (s ; d) ◁ u, over the generic pasting context *)
Definition P2 : Ctx :=
  ctx [star; star; arr star (v 0) (v 1); star; arr star (v 1) (v 3); star;
       arr star (v 3) (v 5); arr star (v 3) (v 5); arr (arr star (v 3) (v 5)) (v 6) (v 7)].
Definition g2_ty : Ty :=
  let sd' := c0 (v 0) (v 1) (v 3) (v 2) (v 4) in
  let dr' := c0 (v 1) (v 3) (v 5) (v 4) (v 6) in
  let dt' := c0 (v 1) (v 3) (v 5) (v 4) (v 7) in
  let sdr' := c0 (v 0) (v 3) (v 5) sd' (v 6) in
  let sdt' := c0 (v 0) (v 3) (v 5) sd' (v 7) in
  let s_dr' := c0 (v 0) (v 1) (v 5) (v 2) dr' in
  let s_dt' := c0 (v 0) (v 1) (v 5) (v 2) dt' in
  let A' := arr star (v 0) (v 5) in
  let outer' := wh (v 0) (v 1) (v 5) (v 2) dr' dt' (wh (v 1) (v 3) (v 5) (v 4) (v 6) (v 7) (v 8)) in
  let inner' := comp A' sdr' s_dr' s_dt' (assoc star (v 0) (v 1) (v 3) (v 5) (v 2) (v 4) (v 6)) outer' in
  let conj' := comp A' sdr' s_dt' sdt' inner' (assoc_inv star (v 0) (v 1) (v 3) (v 5) (v 2) (v 4) (v 7)) in
  arr (arr A' sdr' sdt') conj' (wh (v 0) (v 3) (v 5) sd' (v 6) (v 7) (v 8)).
Definition g2 : Tm := coh P2 g2_ty (subs [C1; C; s; C1; d; C; r; t; u]).
Definition sdu := wh C1 C1 C sd r t u.
Definition data_sdu : Tm :=
  trans Gam (arr A1 sd_r sd_t) (bar A1 sd_r sd_t cell_q) conj2 sdu data_q (path g2 wcoh).
(* 5. Along c : s ; d ≡ 1, Inv(1 ◁ u). *)
Definition Lr := fun y => c0 C1 C1 C y r.
Definition Lt := fun y => c0 C1 C1 C y t.
Definition Fu := fun y => wh C1 C1 C y r t u.
Definition cell_1 : Tm := along_cell Gam B1 A1 Lr Lt sd one1 cc cell_q.
Definition data_1 : Tm := along_data Gam B1 A1 Lr Lt Fu sd one1 cc cell_q data_sdu.
(* 6. Inv(u), conjugating by unitors. *)
Definition one_r := Lr one1.
Definition one_t := Lt one1.
Definition l_r := lunit_inv C1 C r.
Definition l_t := lunit C1 C t.
Definition conj1_inner := comp A1 r one_r one_t l_r (Fu one1).
Definition conj1 := comp A1 r one_t t conj1_inner l_t.
Definition cell_x : Tm := Inv_comp_cell Gam A1 r one_r one_t (inv_coh_cell l_r) cell_1.
Definition data_x : Tm :=
  Inv_comp_data Gam A1 r one_r one_t l_r (Fu one1) (inv_coh_cell l_r) (inv_coh_data l_r) cell_1 data_1.
Definition use1_cell : Tm := Inv_comp_cell Gam A1 r one_t t cell_x (inv_coh_cell l_t).
Definition data_y : Tm :=
  Inv_comp_data Gam A1 r one_t t conj1_inner l_t cell_x data_x (inv_coh_cell l_t) (inv_coh_data l_t).
(* the coherence conj1 ⇛ u over the disk of u *)
Definition Pu : Ctx :=
  ctx [star; star; arr star (v 0) (v 1); arr star (v 0) (v 1); arr (arr star (v 0) (v 1)) (v 2) (v 3)].
Definition g1_ty : Ty :=
  let A' := arr star (v 0) (v 1) in
  let or' := c0 (v 0) (v 0) (v 1) (u0 (v 0)) (v 2) in
  let ot' := c0 (v 0) (v 0) (v 1) (u0 (v 0)) (v 3) in
  let inner' := comp A' (v 2) or' ot' (lunit_inv (v 0) (v 1) (v 2)) (wh (v 0) (v 0) (v 1) (u0 (v 0)) (v 2) (v 3) (v 4)) in
  arr (arr A' (v 2) (v 3)) (comp A' (v 2) ot' (v 3) inner' (lunit (v 0) (v 1) (v 3))) (v 4).
Definition g1 : Tm := coh Pu g1_ty (subs [C1; C; r; t; u]).
Definition use1_data : Tm :=
  trans Gam (arr A1 r t) (bar A1 r t use1_cell) conj1 u data_y (path g1 wcoh).
End Use1.

(* ---------------------------------------------------------------------- *)
(* Lemma R at k = 1: s ≡ r, from cc : s ; d ≡ 1 and ζr's element.          *)
Definition lemma_R (cc : Tm) : Tm :=
  chain Gam A1 s (c0 C1 C C s oneC) (runit star C1 C s)
    [(s_dr, ap Gam A0 A1 (fun y => c0 C1 C C s y) oneC dr (sym Gam A0 dr oneC czr));
     (sd_r, path (assoc_inv star C1 C C1 C s d r) wcoh);
     (one_r, ap Gam B1 A1 Lr sd one1 cc);
     (r, path (lunit C1 C r) wcoh)].
