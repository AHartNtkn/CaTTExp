(* Fib(X) with "ℓ is cocartesian" as its last condition: an experiment beside Core/FibData.v,
   after outbox/descent.md and outbox/descent-notes.md §1.

   For any cell a : u → v between maps T → E, and p : E → X, let
     L : t : W → T,  e : W → E,  w : t ; v → e
     R : t, e,  m : t ; u → e,  k : (t ; v) ; p → e ; p,  r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k
     χ(a) : L → R,   w ↦ ((t ◃ a) ; w,  w ▹ p,  a coherence).
   a is cocartesian when χ(a) has an inverse. The base cell that a lies over does not occur, so
   o and c of Core/FibData.v do not occur in χ, and its part at r is one coherence. The context
   [fib'] has the entries E, p, α, o, ℓ, c of [fib], and an inverse of χ(ℓ). A map of fibrations
   [fib_map'] is h, s : h ; p′ ≡ p ; b and an inverse of χ′(ℓ ▹ h).

   Checked in the table with stand-in rows for the last structure R, in the same way as for Q in
   Core/FibDataExamples.v: both contexts are well formed, χ has its type over a generic a, and
   so has the map [move] : R → Q along o and c. At a point w of L, the formulas of [move] take the
   parts k and r of χ(ℓ) to those of P, as terms ([move_chi_k], [move_chi_r]). Its candidate
   inverse [move_back] : Q → R is typed too. NOT here: that the two
   composites of [move] and [move_back] are identities, and the cell χ(ℓ) ; move ≡ P between the maps themselves, which also
   needs the lift cells and (unit) of the last structures. These make the two forms equivalent,
   and are on paper. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples.
Import ListNotations.

Section Data.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation v := (@var K).
(* E, X, p, T, u, v, a; then W, t, e, m, k, r *)
Definition cocart_sig : Ctx K := ctx_of
  [star; star; ob 0 1; star; ob 3 0; ob 3 0; arr (ob 3 0) (v 4) (v 5);
   star; ob 7 3; ob 7 0;
   arr (ob 7 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 9);
   arr (ob 7 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (v 1) (v 2)) (comp (v 7) (v 0) (v 9) (v 1) (v 2));
   eqv (arr (ob 7 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 1) (v 2)) (comp (v 7) (v 0) (v 9) (v 1) (v 2)))
     (whisker (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 9) (v 10) (v 1) (v 2))
     (comp2 (v 7) (v 1) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (v 1) (v 2)) (comp (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (v 1) (v 2))
        (whisker (v 7) (v 0) (comp (v 7) (v 3) (v 8) (v 0) (v 4)) (comp (v 7) (v 3) (v 8) (v 0) (v 5)) (lwhisker (v 7) (v 3) (v 8) (v 0) (v 4) (v 5) (v 6)) (v 1) (v 2))
        (comp (v 7) (v 0) (v 9) (v 1) (v 2)) (v 11))].
Definition cocart_head k i (s : list Tm) : Tm := at_head st k false 7 i (sig_ix cocart_sig) (subs s).
(* (x ; y) ▹ p ≡ (x ▹ p) ; (y ▹ p), for x : g₀ → g₁ and y : g₁ → g₂ between maps a → b *)
Definition chi_r (a b g0 g1 x g2 y X p : Tm) : Tm :=
  under cell [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; cl 0 1 3 5; star; ob 1 7]
    (arr (ob 0 7) (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 1) (v 5) (v 7) (v 8)))
    (whisker (v 0) (v 1) (v 2) (v 5) (cc 0 1 2 3 4 5 6) (v 7) (v 8))
    (comp2 (v 0) (v 7) (comp (v 0) (v 1) (v 2) (v 7) (v 8)) (comp (v 0) (v 1) (v 3) (v 7) (v 8)) (whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8))
       (comp (v 0) (v 1) (v 5) (v 7) (v 8)) (whisker (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8))) [a; b; g0; g1; x; g2; y; X; p].
Section Chi.
Context (E X p T u v_ a : Tm).
Definition Ro : Tm := cocart_head s_form 7 [E; X; p; T; u; v_; a].
Definition chi : Tm :=
  let at_ i := out_head st s_gen i T E v_ in let W := Lo st E T v_ in let t := at_ 4 in let e := at_ 5 in let w := at_ 6 in
  let tu := comp W T t E u in let tv := comp W T t E v_ in let ta := lwhisker W T t E u v_ a in
  cocart_head s_lift 7 [E; X; p; T; u; v_; a; W; t; e; comp2 W E tu tv ta e w; whisker W E tv e w X p;
    chi_r W E tu tv ta e w X p].
Definition cocart1 : Ty := eqv star (Lo st E T v_) Ro.
Definition cocart2 (d : Tm) : Ty := eqv (hom (Lo st E T v_) Ro) (arrow_of cell star (Lo st E T v_) Ro d) chi.
End Chi.
Definition fib' : Ctx K := let T := comma st (v 1) (v 0) (v 2) in let q := pr st (v 1) (v 0) (v 2) in
  extend (extend (Brep.take 7 (fib st cell)) (cocart1 (v 1) (v 0) (v 2) T q (v 3) (v 5))) (cocart2 (v 1) (v 0) (v 2) T q (v 3) (v 5) (v 7)).
Definition fib_map' : Ctx K :=
  let X := v 0 in let E := v 1 in let p := v 2 in let al := v 3 in let X' := v 9 in let E' := v 10 in let p' := v 11 in let b := v 18 in let h := v 19 in
  let T := comma st E X p in let q := pr st E X p in
  let g' := comp T E q E' h in let al' := comp T E al E' h in let l' := whisker T E q al (v 5) E' h in
  let F := extend fib' star in
  extend (extend (extend (extend (extend (instantiate F 1 (subs [v 9]) fib') (ob 0 9)) (ob 1 10))
    (eqv (ob 1 9) (comp E E' h X' p') (comp E X p X' b)))
    (cocart1 E' X' p' T g' al' l')) (cocart2 E' X' p' T g' al' l' (v 21)).
(* For a lift (α, o, ℓ, c) of φ : g ; p → f, the map R(ℓ) → Q over T and E: k moves to
   |t ◃ o|⁻¹ ; k, and r moves along c *)
Section Move.
Context (E X p T g f phi al o l c : Tm).
Section At.
Context (W t e m k r : Tm).
Let tg := comp W T t E g. Let ta := comp W T t E al. Let tl := lwhisker W T t E g al l.
Let n0 := comp W E tg X p. Let n1 := comp W E ta X p. Let n2 := comp W E e X p. Let nf := comp W T t X f.
Definition move_k : Tm := comp2 W X nf n1 (back_of cell W T t E al X p f o) n2 k.
Definition move_r : Tm :=
  let lp := whisker W E tg ta tl X p in let ob_ := back_of cell W T t E al X p f o in let y := path_to W T t E g X p f phi n1 ob_ in
  let from_c := under cell (lift_ctx cell) (arr (ob 0 7) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7) (v 8)) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (v 7) (v 8)))
    (whisker (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (v 8))
    (path_to (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) (v 9) (v 11) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (v 7) (v 8))
       (back_of cell (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) (v 10)))
    [W; T; t; E; g; al; l; X; p; f; o; phi; c] in
  trans_ cell W X n0 n2 (whisker W E tg e m X p) (comp2 W X n0 n1 lp n2 k) (path_to W T t E g X p f phi n2 move_k) r
    (trans_ cell W X n0 n2 (comp2 W X n0 n1 lp n2 k) (comp2 W X n0 n1 y n2 k) (path_to W T t E g X p f phi n2 move_k)
      (cong_l cell W X n0 n1 n2 lp y from_c k) (cassoc cell W X n0 nf (path_first W T t E g X p f phi) n1 ob_ n2 k)).
End At.
Definition move : Tm :=
  let at_ i := cocart_head s_gen i [E; X; p; T; g; al; l] in let W := Ro E X p T g al l in
  let t := at_ 8 in let e := at_ 9 in let k := at_ 11 in
  below_head st s_lift 7 [E; X; p; T; g; f; phi; W; t; e; at_ 10; move_k W t e k; move_r W t e (at_ 10) k (at_ 12)].
(* The candidate inverse Q → R: k goes to |t ◃ o| ; k, and r back along c *)
Section Back.
Context (W t e m k r : Tm).
Let tg := comp W T t E g. Let ta := comp W T t E al. Let tl := lwhisker W T t E g al l.
Let n0 := comp W E tg X p. Let n1 := comp W E ta X p. Let n2 := comp W E e X p. Let nf := comp W T t X f.
(* (t ; α) ; p → t ; f, for o : α ; p ≡ f *)
Definition forth_of (W T t E al X p f o : Tm) : Tm := coh_ cell (ctx_of [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 1 5; eqv (ob 1 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)) (v 7)])
  (arr (ob 0 5) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (v 7))) (subs [W; T; t; E; al; X; p; f; o]).
Definition back_k : Tm := comp2 W X n1 nf (forth_of W T t E al X p f o) n2 k.
Definition back_r : Tm :=
  let lp := whisker W E tg ta tl X p in let fo := forth_of W T t E al X p f o in let first := path_first W T t E g X p f phi in
  let to_c := under cell (lift_ctx cell) (arr (ob 0 7) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7) (v 8)) (comp (v 0) (v 1) (v 2) (v 7) (v 9)))
    (path_first (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) (v 9) (v 11))
    (comp2 (v 0) (v 7) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 7) (v 8)) (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (v 7) (v 8))
       (whisker (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) (lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 7) (v 8))
       (comp (v 0) (v 1) (v 2) (v 7) (v 9)) (forth_of (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) (v 9) (v 10)))
    [W; T; t; E; g; al; l; X; p; f; o; phi; c] in
  let mid := comp2 W X n0 nf (comp2 W X n0 n1 lp nf fo) n2 k in
  trans_ cell W X n0 n2 (whisker W E tg e m X p) (path_to W T t E g X p f phi n2 k) (comp2 W X n0 n1 lp n2 back_k) r
    (trans_ cell W X n0 n2 (path_to W T t E g X p f phi n2 k) mid (comp2 W X n0 n1 lp n2 back_k)
      (cong_l cell W X n0 nf n2 first (comp2 W X n0 n1 lp nf fo) to_c k) (cassoc cell W X n0 n1 lp nf fo n2 k)).
End Back.
Definition move_back : Tm :=
  let at_ i := below_head st s_gen i [E; X; p; T; g; f; phi] in let W := Qo st E X p T g f phi in
  let t := at_ 8 in let e := at_ 9 in let k := at_ 11 in
  cocart_head s_lift 7 [E; X; p; T; g; al; l; W; t; e; at_ 10; back_k W t e k; back_r W t e (at_ 10) k (at_ 12)].
(* At a point w of L, move takes the parts of χ to the parts of P, as terms *)
Section Parts.
Context (W t e w : Tm).
Let tu := comp W T t E g. Let tv := comp W T t E al. Let tl := lwhisker W T t E g al l.
Theorem move_chi_k : move_k W t e (whisker W E tv e w X p) = P_k cell E X p T f al o W t e w.
Proof. reflexivity. Qed.
Theorem move_chi_r : move_r W t e (comp2 W E tu tv tl e w) (whisker W E tv e w X p) (chi_r W E tu tv tl e w X p) = P_r cell E X p T g f phi al o l c W t e w.
Proof. reflexivity. Qed.
End Parts.
End Move.
End Data.

(* The table: the rows for Q with those for R in its place *)
Definition stand_in' (b : st_name) : option (row name) :=
  let Sg := cocart_sig in let q := 7 in let ok A Ar := Some {| premises := [is_ctx Sg]; arity := Ar; result := A |} in
  match s_kind b with
  | s_form => if Nat.eqb (s_i b) q then ok star (Brep.take q Sg) else None
  | s_gen => if Nat.ltb q (s_i b) then match lookup Sg (s_i b) with Some A => ok (subst_ty A (gen_sub n_st false q (sig_ix Sg) Sg)) (Brep.take q Sg) | None => None end else None
  | s_lift => if Nat.eqb (s_i b) q then ok (arr star (var q) (at_head n_st s_form false q q (sig_ix Sg) (ids q))) Sg else None
  | _ => None end.
Definition rows' (k : name) (ix : Data name) : option (row name) := match rows k ix, k with
  | Some r, _ => Some r
  | None, n_st b => if negb (s_first b) && Nat.eqb (s_q b) 7 && eqb_data name name_eqb ix (sig_ix cocart_sig) then stand_in' b else None
  | None, _ => None end.
Definition T' : table name :=
  {| term_rows := rows'; type_rows := fun _ _ => None; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition ck' G t A := checks name T' 60 G t A.
Definition closed' (G : Ctx name) := ck' (extend G star) (var (len G)) star.
Local Notation v := (@var name).
Lemma ck_ctx G : closed' G = true -> ok_ctx name T' G.
Proof. intros c. apply checks_sound in c as [w _]. now inversion w. Qed.
Lemma ck_tm G t A : ck' G t A = true -> ok_tm name T' G t A.
Proof. intros c. apply checks_sound in c as [_ d]. exact d. Qed.
Theorem chi_ok : ok_tm name T' (Brep.take 7 cocart_sig) (chi n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (hom (Lo n_st (v 0) (v 3) (v 5)) (Ro n_st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
Theorem fib'_ok : ok_ctx name T' (fib' n_st n_cell). Proof. apply ck_ctx. vm_compute. reflexivity. Qed.
Theorem fib_map'_ok : ok_ctx name T' (fib_map' n_st n_cell). Proof. apply ck_ctx. vm_compute. reflexivity. Qed.
(* At the generic family: over the entries E, p, α, o, ℓ, c *)
Theorem move_ok : let X := v 0 in let E := v 1 in let p := v 2 in let T := comma n_st E X p in let q := pr n_st E X p in let d := cod n_st E X p in let u := uni n_st E X p in
  ok_tm name T' (Brep.take 7 (fib n_st n_cell)) (move n_st n_cell E X p T q d u (v 3) (v 4) (v 5) (v 6)) (hom (Ro n_st E X p T q (v 3) (v 5)) (Qo n_st E X p T q d u)).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
Theorem move_back_ok : let X := v 0 in let E := v 1 in let p := v 2 in let T := comma n_st E X p in let q := pr n_st E X p in let d := cod n_st E X p in let u := uni n_st E X p in
  ok_tm name T' (Brep.take 7 (fib n_st n_cell)) (move_back n_st n_cell E X p T q d u (v 3) (v 4) (v 5) (v 6)) (hom (Qo n_st E X p T q d u) (Ro n_st E X p T q (v 3) (v 5))).
Proof. apply ck_tm. vm_compute. reflexivity. Qed.
(* Refused: an inverse of χ of the identity of pr in the place of one of χ(ℓ) *)
Example other_arrow_refused : let T := comma n_st (v 1) (v 0) (v 2) in let q := pr n_st (v 1) (v 0) (v 2) in
  closed' (extend (Brep.take 8 (fib' n_st n_cell)) (cocart2 n_st n_cell (v 1) (v 0) (v 2) T q q (coh (ctx_of [star; star; ob 0 1]) (arr (ob 0 1) (v 2) (v 2)) (subs [T; v 1; q])) (v 7))) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions move_ok.
Print Assumptions move_back_ok.
Print Assumptions chi_ok.
Print Assumptions fib'_ok.
Print Assumptions fib_map'_ok.
