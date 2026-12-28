(* A map over O ⊔ O between two pullbacks, from one map for each copy of O.

   For p : E → ⊤, p′ : E′ → ⊤ and x, x′ : O ⊔ O → ⊤, let J = E ×_⊤ (O ⊔ O) and J′ = E′ ×_⊤ (O ⊔ O).
   Given k_i : E ↓ O → E′ for i = 0, 1:
     [h_]         h : J → J′, over O ⊔ O ([h_legs])
     [square_ok]  r_i ; h ≡ k̂_i ; r′_i, where r_i : E ↓ O → J is the inclusion of the copy i and
                  k̂_i : E ↓ O → E′ ↓ O is k_i with the leg to O
     [agree_J]    two maps out of J are joined if they are after r_0 and r_1
     [h_inverse]  h ; h′ ≡ 1 if k̂_i ; k′_i ≡ pr for i = 0, 1
   All over any context. The cases come from Core/FamilyCases.v, by the equivalence of J with
   E ↓ (O ⊔ O) in Core/FamilyMaps.v. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.ConstantTargets Core.Equations Core.TopGroupoid Core.CircleExamples Core.FamilyCases Core.FamilyMaps.
Import ListNotations.

Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation cmp := (@cmp name). Local Notation mp := (@mp name).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation same := (EquationCells.same n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
Local Notation psig := (pull_sig (K := name)). Local Notation csig := (ext_sig (K := name) true).
(* 1. Two objects over the same O: (E, p) and x : O ⊔ O → ⊤ *)
Record ov := mkov { oE : Tm name; op : Tm name; oO : Tm name; ox : Tm name }.
Implicit Type o : ov. Implicit Type f g h : map_ (K := name).
Definition whole o : sq := mksq (oE o) (op o) (Two (oO o)) (ox o).
Definition xm o : map_ := mp (Two (oO o)) top_ (ox o).
Definition og o Z := par (oE o) top_ (op o) Z.
Definition pt o i : sq := mksq (oE o) (op o) (oO o) (tm (at_ (oO o) (xm o) i)).
(* S(ι_i) as the lemmas for maps to Z display it. It does not depend on Z, up to ≡ *)
Definition Srz o Z i : map_ := Si (og o Z) (oO o) (xm o) i.
Definition Sr o i : map_ := Srz o (oE o) i.
Definition Sz_legs o Z i : eq_ * eq_ := let t := inj (oO o) i in let hx := hxr (og o Z) t (xm o) in (S_pr_g Z t (xm o) hx (whole o), S_cd_g Z t (xm o) hx (whole o)).
Definition Sz o Z i : eq_ := let '(p, q) := Sz_legs o Z i in let '(p', q') := Sz_legs o (oE o) i in
  comma_by (whole o) (Srz o Z i) (Sr o i) (thn p (turn p')) (thn q (turn q')).
(* r_i : E ↓ O → E ×_⊤ (O ⊔ O) and its legs *)
Definition r_ o i : map_ := cmp (Sr o i) (d_ (whole o)).
Definition r_pr o i : eq_ := let a := whole o in path (assoc (Sr o i) (d_ a) (pr_ psig a))
  [pre_ (Sr o i) (lift_leg psig false a (pr_ csig a) (cd_ csig a) false); fst (Sz_legs o (oE o) i)].
Definition r_cd o i : eq_ := let a := whole o in path (assoc (Sr o i) (d_ a) (cd_ psig a))
  [pre_ (Sr o i) (lift_leg psig false a (pr_ csig a) (cd_ csig a) true); snd (Sz_legs o (oE o) i)].
(* maps out of E ×_⊤ (O ⊔ O) that agree after r₀ and r₁ *)
Definition through o (f f' : map_ (K := name)) i (b : eq_ (K := name)) : eq_ := let a := whole o in let Z := cod_ f in
  path (post_ (Sz o Z i) (cmp (d_ a) f)) [turn (assoc (Sr o i) (d_ a) f); b; assoc (Sr o i) (d_ a) f'; post_ (turn (Sz o Z i)) (cmp (d_ a) f')].
Definition via o (f : map_ (K := name)) : eq_ := let a := whole o in path (turn (one_l f)) [post_ (turn (cd_one a)) f; assoc (c_ a) (d_ a) f].
Definition agree_J o (f f' : map_ (K := name)) (b0 b1 : eq_ (K := name)) : eq_ := let a := whole o in
  path (via o f) [pre_ (c_ a) (agree (og o (cod_ f)) (oO o) (xm o) (cmp (d_ a) f) (cmp (d_ a) f') (through o f f' 0 b0) (through o f f' 1 b1)); turn (via o f')].
(* 2. h : E ×_⊤ (O ⊔ O) → E′ ×_⊤ (O ⊔ O) over O ⊔ O, from k_i : E ↓ O → E′ *)
Section Map.
Context (o o' : ov) (k0 k1 : map_ (K := name)).
Let a := whole o. Let a' := whole o'.
Definition F_ := by_cases (og o (oE o')) (oO o) (xm o) k0 k1.
Definition h_ : map_ := lift_ psig false a' (cmp (c_ a) F_) (cd_ psig a).
Definition h_over : eq_ := lift_leg psig false a' (cmp (c_ a) F_) (cd_ psig a) true.
Definition ki i := if Nat.eqb i 0 then k0 else k1.
Definition k_hat i : map_ := lift_ csig true (pt o' i) (ki i) (cd_ csig (pt o i)).
Definition square_l i : eq_ :=
  let r := r_ o i in let r' := r_ o' i in let kh := k_hat i in
  path (assoc r h_ (pr_ psig a')) [pre_ r (lift_leg psig false a' (cmp (c_ a) F_) (cd_ psig a) false); turn (assoc r (c_ a) F_);
     post_ (path (assoc (Sr o i) (d_ a) (c_ a)) [pre_ (Sr o i) (dc_one a); one_r (Sr o i)]) F_; post_ (turn (Sz o (oE o') i)) F_; by_cases_at (og o (oE o')) (oO o) (xm o) k0 k1 i;
     turn (path (assoc kh r' (pr_ psig a')) [pre_ kh (r_pr o' i); lift_leg csig true (pt o' i) (ki i) (cd_ csig (pt o i)) false])].
Definition square_r i : eq_ :=
  let r := r_ o i in let r' := r_ o' i in let kh := k_hat i in let ii := inj (oO o) i in
  path (assoc r h_ (cd_ psig a')) [pre_ r h_over; r_cd o i;
     turn (path (assoc kh r' (cd_ psig a')) [pre_ kh (r_cd o' i); turn (assoc kh (cd_ csig (pt o' i)) ii); post_ (lift_leg csig true (pt o' i) (ki i) (cd_ csig (pt o i)) true) ii])].
Definition square i : eq_ := pull_by a' (cmp (r_ o i) h_) (cmp (k_hat i) (r_ o' i)) (square_l i) (square_r i).
End Map.
(* 3. If k̂_i ; k′_i is the first leg, then h ; h′ ≡ 1 *)
Section Inverse.
Context (o o' : ov) (k0 k1 k0' k1' : map_ (K := name)) (u0 u1 : eq_ (K := name)).
Let h1 := h_ o o' k0 k1. Let h2 := h_ o' o k0' k1'.
Let kh i := k_hat o o' k0 k1 i. Let kh' i := k_hat o' o k0' k1' i.
Definition hat_one i : eq_ := let p := pt o i in
  comma_by p (cmp (kh i) (kh' i)) (id_ (C p))
    (path (assoc (kh i) (kh' i) (pr_ csig p)) [pre_ (kh i) (lift_leg csig true p (ki k0' k1' i) (cd_ csig (pt o' i)) false); if Nat.eqb i 0 then u0 else u1; turn (one_l (pr_ csig p))])
    (path (assoc (kh i) (kh' i) (cd_ csig p)) [pre_ (kh i) (lift_leg csig true p (ki k0' k1' i) (cd_ csig (pt o' i)) true);
       lift_leg csig true (pt o' i) (ki k0 k1 i) (cd_ csig p) true; turn (one_l (cd_ csig p))]).
Definition at_point i : eq_ := let r := r_ o i in
  path (turn (assoc r h1 h2)) [post_ (square o o' k0 k1 i) h2; assoc (kh i) (r_ o' i) h2; pre_ (kh i) (square o' o k0' k1' i);
    turn (assoc (kh i) (kh' i) r); post_ (hat_one i) r; one_l r; turn (one_r r)].
Definition h_inverse : eq_ := agree_J o (cmp h1 h2) (id_ (J (whole o))) (at_point 0) (at_point 1).
End Inverse.

(* 4. They are typed over any context *)
Section Typed.
Context (D : Ctx name) (wD : ok_ctx name T D).
Local Notation ok_ := (ok_tm name T D). Local Notation good := (good D). Local Notation goodm := (goodm D). Local Notation goods := (goods D).
Ltac gd := unfold path; lazymatch goal with
  | |- Equations.good _ (thn _ _) => apply good_thn; [exact wD|gd|gd|reflexivity..]
  | |- Equations.good _ (turn _) => apply good_turn; [exact wD|gd]
  | |- Equations.good _ (pre_ _ _) => apply good_pre; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (post_ _ _) => apply good_post; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (assoc _ _ _) => apply good_assoc; [gd|gd|gd|reflexivity|reflexivity]
  | |- Equations.good _ (one_l _) => refine (fst (fst (good_one_l D _ _))); gd
  | |- Equations.good _ (one_r _) => refine (snd (fst (good_one_l D _ _))); gd
  | |- Equations.goodm _ (cmp _ _) => first [match goal with h : ?A |- ?A => exact h end | apply good_cmp; [gd|gd|reflexivity]]
  | |- Equations.goodm _ (id_ _) => apply good_id; gd
  | |- Equations.good _ (lift_leg _ _ _ _ _ _) => match goal with h : forall b : bool, Equations.good _ (lift_leg ?E ?r ?x ?f ?g b) |- Equations.good _ (lift_leg ?E ?r ?x ?f ?g _) => exact (h _) end
  | |- _ => first [match goal with h : ?A |- ?A => exact h end | match goal with h : Equations.goodm _ ?f |- ok_tm _ _ _ (dom ?f) _ => exact (fst (fst h)) | h : Equations.goodm _ ?f |- ok_tm _ _ _ (cod_ ?f) _ => exact (snd (fst h)) end | match goal with |- ?G => idtac "UNSOLVED" G end] end.
Definition goodo o := (ok_ (oE o) star * ok_ (op o) (hom (oE o) top_) * ok_ (oO o) star * ok_ (ox o) (hom (Two (oO o)) top_))%type.
Lemma no_third i : S (S i) < 2 -> False. Proof. intros h. now do 2 apply PeanoNat.Nat.succ_lt_mono in h. Qed.
Ltac two i lt := destruct i as [|[|i]]; [| |exact (False_rect _ (no_third _ lt))].
Section Over.
Context (o : ov) (go : goodo o).
Let a := whole o.
Lemma whole_ok : goods a. Proof. destruct go as [[[? ?] dO] ?]. repeat split; auto. now apply two_ok. Qed.
Lemma pt_ok i : i < 2 -> goods (pt o i).
Proof. intros lt. destruct go as [[[? ?] dO] dx]. repeat split; auto. exact (snd (at_ok D (oO o) (ox o) dO dx i lt)). Qed.
Lemma Srz_ok Z i : i < 2 -> ok_ Z star -> goodm (Srz o Z i).
Proof.
  intros lt dZ. destruct o as [N n O x]. destruct go as [[[dN dn] dO] dx]. cbn [oE op oO ox] in *. destruct (inj_ok D O dO i lt) as [_ ii].
  exact (SR_ok D N top_ n Z dN (top_ok D) dn dZ O (Two O) (tm (inj O i)) x dO (two_ok D O dO) ii dx).
Qed.
Lemma Sz_legs_ok Z i : i < 2 -> ok_ Z star -> good (fst (Sz_legs o Z i)) * good (snd (Sz_legs o Z i)).
Proof.
  intros lt dZ. destruct o as [N n O x]. destruct go as [[[dN dn] dO] dx]. cbn [oE op oO ox] in *. destruct (inj_ok D O dO i lt) as [_ ii].
  exact (S_gen D N n O (Two O) x (tm (inj O i)) Z dN dn dO (two_ok D O dO) dx ii dZ).
Qed.
Lemma oE_ok : ok_ (oE o) star. Proof. exact (fst (fst (fst go))). Qed.
Lemma Sr_ok i : i < 2 -> goodm (Sr o i). Proof. intros. apply Srz_ok; [assumption|exact oE_ok]. Qed.
Lemma Sz_ok Z i : i < 2 -> ok_ Z star -> good (Sz o Z i).
Proof.
  intros lt dZ. pose proof (Srz_ok Z i lt dZ) as s. pose proof (Sr_ok i lt) as s'.
  destruct (Sz_legs_ok Z i lt dZ) as [l1 l2]. destruct (Sz_legs_ok _ i lt oE_ok) as [m1 m2].
  unfold Sz. change (let '(p, q) := Sz_legs o Z i in let '(p', q') := Sz_legs o (oE o) i in comma_by (whole o) (Srz o Z i) (Sr o i) (thn p (turn p')) (thn q (turn q')))
    with (comma_by a (mp (C (pt o i)) (C a) (tm (Srz o Z i))) (mp (C (pt o i)) (C a) (tm (Sr o i))) (thn (fst (Sz_legs o Z i)) (turn (fst (Sz_legs o (oE o) i)))) (thn (snd (Sz_legs o Z i)) (turn (snd (Sz_legs o (oE o) i))))).
  apply (comma_by_ok D a _ _ _ whole_ok (fst (fst s)) _ _ (snd s) (snd s')); [gd|gd|reflexivity|reflexivity].
Qed.
Ltac pieces := destruct (Ob_ok D psig a (left eq_refl) whole_ok) as [p1 p2]; destruct (Ob_ok D csig a (right eq_refl) whole_ok) as [q1 q2];
  destruct (lift_ok D false a (pr_ csig a) (cd_ csig a) whole_ok q1 q2 eq_refl eq_refl eq_refl) as [_ ld]; destruct (cd_ok D wD a whole_ok) as [[[gc gd_] cd1] dc1].
Lemma r_ok i : i < 2 -> goodm (r_ o i) * good (r_pr o i) * good (r_cd o i).
Proof. intros lt. pieces. pose proof (Sr_ok i lt) as s. destruct (Sz_legs_ok _ i lt oE_ok) as [s1 s2]. unfold r_, r_pr, r_cd. refine (pair (pair _ _) _); gd. Qed.
Lemma agree_J_ok (f f' : map_ (K := name)) (b0 b1 : eq_ (K := name)) : goodm f -> goodm f' -> dom f = J a -> dom f' = J a -> cod_ f = cod_ f' ->
  let e i (b : eq_ (K := name)) := ((from b = C (pt o i)) * (to b = cod_ f) * (lhs b = tm (cmp (r_ o i) f)) * (rhs b = tm (cmp (r_ o i) f')))%type in
  good b0 -> good b1 -> e 0 b0 -> e 1 b1 -> good (agree_J o f f' b0 b1).
Proof.
  intros gf gf' e1 e2 e3 e d0 d1 [[[x0 x1] x2] x3] [[[y0 y1] y2] y3]. destruct f as [A Z f], f' as [A' Z' f']. cbn [dom cod_] in *. subst A A' Z'.
  destruct b0 as [a0 z0 l0 r0 q0], b1 as [a1 z1 l1 r1 q1']. cbn [from to lhs rhs] in *. subst.
  pieces. pose proof (Sr_ok 0 ltac:(repeat constructor)) as s0. pose proof (Sr_ok 1 ltac:(repeat constructor)) as s1.
  pose proof (Sz_ok Z 0 ltac:(repeat constructor) (snd (fst gf))) as w0. pose proof (Sz_ok Z 1 ltac:(repeat constructor) (snd (fst gf))) as w1.
  assert (m : goodm (cmp (d_ a) (mp (J a) Z f))) by gd. assert (m' : goodm (cmp (d_ a) (mp (J a) Z f'))) by gd.
  unfold agree_J, via. cbv zeta. fold a. set (t0 := through _ _ _ 0 _). set (t1 := through _ _ _ 1 _).
  assert (g0 : good t0) by (unfold t0, through; fold a; gd). assert (g1 : good t1) by (unfold t1, through; fold a; gd). destruct go as [[[dN dn] dO] dx].
  pose proof (agree_ok D wD (oE o) (op o) Z dN dn (snd (fst gf)) (oO o) (ox o) dO dx _ _ (pf t0) (pf t1) (snd m) (snd m') g0 g1) as A.
  match goal with |- context [agree ?g ?O ?x ?u ?w t0 t1] => assert (A' : good (agree g O x u w t0 t1)) by exact A end. clear A.
  gd.
Qed.
End Over.
Section TwoOver.
Context (o : ov) (E' p' x' : Tm name). Let o' := mkov E' p' (oO o) x'. Context (go : goodo o) (go' : goodo o').
Context (k0 k1 : Tm name). Let K i k := mp (C (pt o i)) E' k. Let K0 := K 0 k0. Let K1 := K 1 k1.
Context (d0 : ok_ k0 (hom (C (pt o 0)) E')) (d1 : ok_ k1 (hom (C (pt o 1)) E')).
Let a := whole o. Let a' := whole o'.
Lemma E'_ok : ok_ E' star. Proof. exact (fst (fst (fst go'))). Qed.
Lemma K_ok : goodm K0 * goodm K1.
Proof.
  pose proof E'_ok. destruct (Ob_ok D csig (pt o 0) (right eq_refl) (pt_ok o go 0 ltac:(repeat constructor))) as [[[c0 _] _] _].
  destruct (Ob_ok D csig (pt o 1) (right eq_refl) (pt_ok o go 1 ltac:(repeat constructor))) as [[[c1 _] _] _]. now repeat split.
Qed.
Lemma F_ok : goodm (F_ o o' K0 K1) * forall i, i < 2 -> good (by_cases_at (og o E') (oO o) (xm o) K0 K1 i).
Proof.
  destruct go as [[[dN dn] dO] dx]. split.
  - exact (by_cases_ok D wD (oE o) (op o) E' dN dn E'_ok (oO o) (ox o) dO dx k0 k1 d0 d1).
  - intros i lt. exact (by_cases_at_ok D wD (oE o) (op o) E' dN dn E'_ok (oO o) (ox o) dO dx k0 k1 d0 d1 i lt).
Qed.
Lemma h_legs : goodm (h_ o o' K0 K1) * forall b : bool, good (lift_leg psig false a' (cmp (c_ a) (F_ o o' K0 K1)) (cd_ psig a) b).
Proof.
  destruct F_ok as [F _]. destruct (cd_ok D wD a (whole_ok o go)) as [[[gc _] _] _]. destruct (Ob_ok D psig a (left eq_refl) (whole_ok o go)) as [_ p2].
  apply (lift_ok D false a' (cmp (c_ a) (F_ o o' K0 K1)) (cd_ psig a) (whole_ok o' go')); [gd|exact p2|reflexivity..].
Qed.
Lemma hat_legs i : i < 2 -> goodm (k_hat o o' K0 K1 i) * forall b : bool, good (lift_leg csig true (pt o' i) (ki K0 K1 i) (cd_ csig (pt o i)) b).
Proof.
  intros lt. destruct (Ob_ok D csig (pt o i) (right eq_refl) (pt_ok o go i lt)) as [_ q2]. destruct K_ok as [g0 g1].
  apply (lift_ok D true (pt o' i) (ki K0 K1 i) (cd_ csig (pt o i)) (pt_ok o' go' i lt)); [two i lt; assumption|exact q2|two i lt; reflexivity..].
Qed.
(* r_i ; h ≡ k̂_i ; r′_i *)
Theorem square_ok i : i < 2 -> good (square o o' K0 K1 i).
Proof.
  intros lt. destruct F_ok as [F Fi]. specialize (Fi i lt). destruct h_legs as [gh lh]. destruct (hat_legs i lt) as [gk lk].
  destruct (Ob_ok D psig a' (left eq_refl) (whole_ok o' go')) as [p1' p2']. destruct (Ob_ok D psig a (left eq_refl) (whole_ok o go)) as [p1 p2].
  destruct (Ob_ok D csig (pt o' i) (right eq_refl) (pt_ok o' go' i lt)) as [q1' q2']. destruct (Ob_ok D csig (pt o i) (right eq_refl) (pt_ok o go i lt)) as [q1 q2].
  destruct (cd_ok D wD a (whole_ok o go)) as [[[gc gd_] _] dc]. destruct (r_ok o go i lt) as [[r rp] rc]. destruct (r_ok o' go' i lt) as [[r' rp'] rc'].
  pose proof (Sr_ok o go i lt) as s. pose proof (Srz_ok o go E' i lt E'_ok) as sz. pose proof (Sz_ok o go E' i lt E'_ok) as w. pose proof (inj_ok D (oO o) (snd (fst go)) i lt) as ii.
  assert (l : good (square_l o o' K0 K1 i)).
  { unfold square_l. cbv zeta. fold a a'. two i lt; gd. }
  assert (l' : good (square_r o o' K0 K1 i)).
  { unfold square_r, h_over. cbv zeta. fold a a'. two i lt; gd. }
  assert (m : ok_ (tm (cmp (r_ o i) (h_ o o' K0 K1))) (hom (C (pt o i)) (J a'))) by (refine (snd (_ : goodm (cmp (r_ o i) (h_ o o' K0 K1)))); gd).
  assert (m' : ok_ (tm (cmp (k_hat o o' K0 K1 i) (r_ o' i))) (hom (C (pt o i)) (J a'))).
  { assert (m' : goodm (cmp (k_hat o o' K0 K1 i) (r_ o' i))) by gd. two i lt; exact (snd m'). }
  pose proof (pull_by_ok D a' (C (pt o i)) _ _ (whole_ok o' go') (fst (fst r)) _ _ m m' l l') as sq_.
  two i lt; apply sq_; reflexivity.
Qed.
End TwoOver.
(* 5. h is an equivalence if the k̂_i are *)
Section Back.
Context (o : ov) (E' p' x' : Tm name). Let o' := mkov E' p' (oO o) x'. Context (go : goodo o) (go' : goodo o').
Context (k0 k1 l0 l1 : Tm name). Let K0 := mp (C (pt o 0)) E' k0. Let K1 := mp (C (pt o 1)) E' k1.
Let L0 := mp (C (pt o' 0)) (oE o) l0. Let L1 := mp (C (pt o' 1)) (oE o) l1.
Context (dk0 : ok_ k0 (hom (C (pt o 0)) E')) (dk1 : ok_ k1 (hom (C (pt o 1)) E')) (dl0 : ok_ l0 (hom (C (pt o' 0)) (oE o))) (dl1 : ok_ l1 (hom (C (pt o' 1)) (oE o))).
Let u_ty i := let p := pt o i in eqv (hom (C p) (oE o)) (tm (cmp (k_hat o o' K0 K1 i) (ki L0 L1 i))) (tm (pr_ csig p)).
Context (u0 u1 : Tm name) (du0 : ok_ u0 (u_ty 0)) (du1 : ok_ u1 (u_ty 1)).
Let U i u := let p := pt o i in eqn (C p) (oE o) (tm (cmp (k_hat o o' K0 K1 i) (ki L0 L1 i))) (tm (pr_ csig p)) u.
Lemma hat_one_ok i : i < 2 -> good (hat_one o o' K0 K1 L0 L1 (U 0 u0) (U 1 u1) i).
Proof.
  intros lt. destruct (hat_legs o E' p' x' go go' k0 k1 dk0 dk1 i lt) as [gk lk]. fold o' K0 K1 in gk, lk.
  destruct (hat_legs o' (oE o) (op o) (ox o) go' go l0 l1 dl0 dl1 i lt) as [gl ll].
  change (mkov (oE o) (op o) (oO o') (ox o)) with (mkov (oE o) (op o) (oO o) (ox o)) in *. replace (mkov (oE o) (op o) (oO o) (ox o)) with o in * by (now destruct o). fold L0 L1 in gl, ll.
  destruct (Ob_ok D csig (pt o' i) (right eq_refl) (pt_ok o' go' i lt)) as [q1' q2']. destruct (Ob_ok D csig (pt o i) (right eq_refl) (pt_ok o go i lt)) as [q1 q2].
  assert (g0 : good (U 0 u0)) by exact du0. assert (g1 : good (U 1 u1)) by exact du1.
  assert (one : goodm (id_ (C (pt o i)))) by exact (good_id D _ (fst (fst q1))).
  unfold hat_one. cbv zeta. two i lt.
  - assert (m : goodm (cmp (k_hat o o' K0 K1 0) (k_hat o' o L0 L1 0))) by gd. cbn [Nat.eqb].
    apply (comma_by_ok D (pt o 0) (C (pt o 0)) _ _ (pt_ok o go 0 lt) (fst (fst q1)) _ _ (snd m) (snd one)); [gd|gd|reflexivity|reflexivity].
  - assert (m : goodm (cmp (k_hat o o' K0 K1 1) (k_hat o' o L0 L1 1))) by gd. cbn [Nat.eqb].
    apply (comma_by_ok D (pt o 1) (C (pt o 1)) _ _ (pt_ok o go 1 lt) (fst (fst q1)) _ _ (snd m) (snd one)); [gd|gd|reflexivity|reflexivity].
Qed.
Lemma at_point_ok i : i < 2 -> good (at_point o o' K0 K1 L0 L1 (U 0 u0) (U 1 u1) i).
Proof.
  intros lt. pose proof (hat_one_ok i lt) as one.
  destruct (hat_legs o E' p' x' go go' k0 k1 dk0 dk1 i lt) as [gk _]. destruct (h_legs o E' p' x' go go' k0 k1 dk0 dk1) as [gh _]. pose proof (square_ok o E' p' x' go go' k0 k1 dk0 dk1 i lt) as sq1.
  destruct (hat_legs o' (oE o) (op o) (ox o) go' go l0 l1 dl0 dl1 i lt) as [gl _]. destruct (h_legs o' (oE o) (op o) (ox o) go' go l0 l1 dl0 dl1) as [gh' _]. pose proof (square_ok o' (oE o) (op o) (ox o) go' go l0 l1 dl0 dl1 i lt) as sq2.
  change (mkov (oE o) (op o) (oO o') (ox o)) with (mkov (oE o) (op o) (oO o) (ox o)) in *. replace (mkov (oE o) (op o) (oO o) (ox o)) with o in * by (now destruct o).
  fold o' K0 K1 in gk, gh, sq1. fold L0 L1 in gl, gh', sq2.
  destruct (r_ok o go i lt) as [[r _] _]. destruct (r_ok o' go' i lt) as [[r' _] _].
  unfold at_point. cbv zeta. two i lt; gd.
Qed.
Lemma back_ok : goodm (h_ o o' K0 K1) * goodm (h_ o' o L0 L1).
Proof.
  destruct (h_legs o E' p' x' go go' k0 k1 dk0 dk1) as [gh _]. destruct (h_legs o' (oE o) (op o) (ox o) go' go l0 l1 dl0 dl1) as [gh' _].
  change (mkov (oE o) (op o) (oO o') (ox o)) with (mkov (oE o) (op o) (oO o) (ox o)) in *. replace (mkov (oE o) (op o) (oO o) (ox o)) with o in * by (now destruct o). now split.
Qed.
Theorem h_inverse_ok : good (h_inverse o o' K0 K1 L0 L1 (U 0 u0) (U 1 u1)).
Proof.
  destruct back_ok as [g1 g2]. destruct (Ob_ok D psig (whole o) (left eq_refl) (whole_ok o go)) as [[[j _] _] _].
  assert (one : goodm (id_ (J (whole o)))) by exact (good_id D _ j). assert (m : goodm (cmp (h_ o o' K0 K1) (h_ o' o L0 L1))) by gd.
  unfold h_inverse. apply (agree_J_ok o go _ _ _ _ m one); try reflexivity; try (now apply at_point_ok; repeat constructor); repeat split; reflexivity.
Qed.
End Back.
End Typed.
Print Assumptions h_inverse_ok.
