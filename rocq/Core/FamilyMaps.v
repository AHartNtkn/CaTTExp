(* Over ⊤, the pullback E ×_⊤ D and the comma source E ↓ D are equivalent.

   `pull_sig` and `ext_sig true` are two last signatures that differ in the kind of the last
   cell, ≡ or →. All parallel cells between maps to ⊤ agree (`tbar`, `teq` of Core/TopGroupoid.v,
   [same_arrow]), so a map into either object is given by its two legs ([lift_]), and two maps
   with the same legs are joined ([pull_by], [comma_by]). So c : E ↓ D → E ×_⊤ D and d back have
   c ; d ≡ 1 and d ; c ≡ 1 ([cd_ok]). Over any context. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianEquiv Core.LastLifts Core.ConstantTargets Core.Equations Core.TopGroupoid Core.CircleExamples Core.FamilyCases.
Import ListNotations.

Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation cmp := (@cmp name). Local Notation mp := (@mp name).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation same := (EquationCells.same n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
(* 5. Over ⊤, E ×_⊤ D is a retract of E ↓ D *)
Definition Fx := par (v 0) top_ (v 1) (v 0).
Definition same_arrow (V f g al al' : Tm name) : Tm name :=
  let k := tbar V f g al in let k' := tbar V f g al' in let H := ob 0 1 in let ar i := arrow_of n_cell H (v 2) (v 3) (v i) in
  under [star; star; H; H; eqv H (v 2) (v 3); eqv H (v 2) (v 3); eqv (eqv H (v 2) (v 3)) (v 4) (v 5); arr H (v 2) (v 3); eqv (arr H (v 2) (v 3)) (ar 4) (v 7); arr H (v 2) (v 3); eqv (arr H (v 2) (v 3)) (ar 5) (v 9)]
    (arr H (v 2) (v 3)) (v 7) (v 9) [V; top_; f; g; k; k'; top_same V f g k k'; al; teq V f g al; al'; teq V f g al'].
(* A map h : V → L into the last structure L of E₀, a signature with one carrier W, two maps out of
   W and a last cell over ⊤, is the lift of any structure (V, a, b, c) with h ; pr ≡ a, h ; qr ≡ b *)
Section Into.
Context (E0 : Ctx name) (g : list (Tm name)) (join_last : Tm name -> Tm name -> Tm name -> Tm name -> Tm name -> Tm name).
Definition L_ : Tm name := at_head n_st s_form false 5 5 (sig_ix E0) (list_sub g).
Definition leg i : Tm name := at_head n_st s_gen false 5 i (sig_ix E0) (list_sub g).
Definition into V a b c : map_ := mp V L_ (last_lift n_st 5 E0 g [V; a; b; c]).
Definition legc (sg : list (Tm name)) (h : map_) i B (X : Tm name) (hs ta : list (Tm name)) (u : eq_) : Tm name :=
  let V := dom h in let s := mp V X (nth (i - 5) sg (v 0)) in
  let E1 := Brep.take i E0 in let S1 := firstn (i - 5) sg in let p := tm (cmp (id_ V) s) in
  pf (path (eqn V X (along n_st 5 E1 B (g ++ S1) ta hs p) p (constant n_st 5 E1 B (g ++ S1) ta hs p)) [one_l s; turn u]).
Definition ty_at i := match lookup E0 i with Some B => B | None => star end.
Definition into_C : Ty name := let U := at_head n_st s_form false 5 5 (sig_ix E0) (list_sub (Row 0 5)) in eqv (hom (v 5) U) (v 9) (last_lift n_st 5 E0 (Row 0 5) (Row 5 4)).
Definition is_into (h : map_) (X Y a b c : Tm name) (ua ub : eq_) : eq_ :=
  let V := dom h in let sg := [V; a; b; c] in let l := into V a b c in
  let ka := legc sg h 6 (ty_at 6) X [tm h] [L_] ua in let kb := legc sg h 7 (ty_at 7) Y [tm h; ka] [L_; leg 6] ub in
  (* `comp_ty` reads the parameters as the first five variables *)
  let gen i := at_head n_st (if Nat.eqb i 5 then s_form else s_gen) false 5 i (sig_ix E0) (list_sub (Row 0 5)) in let hc k := v (k + 4) in
  let kc := match subst_ty (comp_ty n_st n_cell Kernel.bare_same Kernel.multimap 5 E0 8 (ty_at 8) (ids 9) (list_sub (Row 0 5 ++ map gen [5; 6; 7; 8])) hc hc) (list_sub (g ++ sg ++ [tm h; ka; kb])) with
    | eqv (eqv _ s t) x y | eqv (arr _ s t) x y => join_last V s t x y | _ => v 0 end in
  eqn V L_ (tm h) (tm l) (former (n_st (mk_st s_unit false 5 0)) (d_ctx E0 [] (d_ty into_C d_nil)) (list_sub (g ++ sg ++ [tm h; ka; kb; kc; refl_ n_cell (hom V L_) (tm l)]))).
(* so maps into L are equal if their two legs are *)
Definition legs_eq (h h' : map_) (X Y c : Tm name) (ua ub : eq_) : eq_ :=
  let a := cmp h' (mp L_ X (leg 6)) in let b := cmp h' (mp L_ Y (leg 7)) in
  thn (is_into h X Y (tm a) (tm b) c ua ub) (turn (is_into h' X Y (tm a) (tm b) c (same a) (same b))).
End Into.
(* E, p, D, x, V, h, h′ and the legs, for E ×_⊤ D and E ↓ D *)
Definition gp := [v 0; top_; v 1; v 2; v 3].
Definition Pb i : list (Ty name) := [star; hom (v 0) top_; star; hom (v 2) top_; star; hom (v 4) i; hom (v 4) i].
Definition Up E0 := L_ E0 gp.
Definition Dp E0 := let U := Up E0 in let m k X i := tm (cmp (mp (v 4) U (v k)) (mp U X (leg E0 gp i))) in
  Pb U ++ [eqv (ob 4 0) (m 5 (v 0) 6) (m 6 (v 0) 6); eqv (ob 4 2) (m 5 (v 2) 7) (m 6 (v 2) 7)].
Definition lg E0 k X i := let U := Up E0 in cmp (mp (v 4) U (v k)) (mp U X (leg E0 gp i)).
Definition la E0 := eqn (v 4) (v 0) (tm (lg E0 5 (v 0) 6)) (tm (lg E0 6 (v 0) 6)) (v 7).
Definition lb E0 := eqn (v 4) (v 2) (tm (lg E0 5 (v 2) 7)) (tm (lg E0 6 (v 2) 7)) (v 8).
Definition hh E0 k := mp (v 4) (Up E0) (v k).
Definition cP := let f i X k := tm (cmp (lg pull_sig 6 X i) (mp X top_ (v k))) in top_cc (v 4) (f 6 (v 0) 1) (f 7 (v 2) 3).
Definition cC := let f i X k := tm (cmp (lg (ext_sig true) 6 X i) (mp X top_ (v k))) in arrow_of n_cell (hom (v 4) top_) (f 6 (v 0) 1) (f 7 (v 2) 3) (top_cc (v 4) (f 6 (v 0) 1) (f 7 (v 2) 3)).
Definition pull_legs := legs_eq pull_sig gp top_same (hh pull_sig 5) (hh pull_sig 6) (v 0) (v 2) cP (la pull_sig) (lb pull_sig).
Definition comma_legs := legs_eq (ext_sig true) gp same_arrow (hh (ext_sig true) 5) (hh (ext_sig true) 6) (v 0) (v 2) cC (la (ext_sig true)) (lb (ext_sig true)).



(* 6. The two objects over (E, p, D, x), their legs, and lifts to them *)
Local Notation psig := (pull_sig (K := name)). Local Notation csig := (ext_sig (K := name) true).
Record sq := mksq { sE : Tm name; sp : Tm name; sD : Tm name; sx : Tm name }.
Definition sl a := [sE a; top_; sp a; sD a; sx a].
Implicit Type a b : sq. Implicit Type f g h : map_ (K := name).
Section Objects.
Context (E0 : Ctx name).
Definition Ob a : Tm name := L_ E0 (sl a).
Definition pr_ a : map_ := mp (Ob a) (sE a) (leg E0 (sl a) 6).
Definition cd_ a : map_ := mp (Ob a) (sD a) (leg E0 (sl a) 7).
Definition ends_ a (f g : map_) := (tm (cmp f (mp (sE a) top_ (sp a))), tm (cmp g (mp (sD a) top_ (sx a)))).
Definition lift_ (arrow : bool) a (f g : map_) : map_ := let '(l, r) := ends_ a f g in let t := top_cc (dom f) l r in
  into E0 (sl a) (dom f) (tm f) (tm g) (if arrow then arrow_of n_cell (hom (dom f) top_) l r t else t).
Definition lift_leg (arrow : bool) a (f g : map_) (second : bool) : eq_ (K := name) :=
  let '(l, r) := ends_ a f g in let t := top_cc (dom f) l r in let c := if arrow then arrow_of n_cell (hom (dom f) top_) l r t else t in
  let k := if second then g else f in let lg := if second then cd_ a else pr_ a in
  eqn (dom f) (cod_ k) (tm (cmp (lift_ arrow a f g) lg)) (tm k)
    (pf (turn (eqn (dom f) (cod_ k) (tm k) (tm (cmp (lift_ arrow a f g) lg))
      (usual_lift_cell_at n_st n_cell Kernel.bare_same Kernel.multimap false 5 (if second then 7 else 6) (sig_ix E0) (list_sub (sl a ++ [dom f; tm f; tm g; c])))))).
End Objects.
Definition legs_by (legs : eq_) a (h h' : map_) (ua ub : eq_) : eq_ :=
  eqn (dom h) (cod_ h) (tm h) (tm h') (subst_tm (pf legs) (list_sub [sE a; sp a; sD a; sx a; dom h; tm h; tm h'; pf ua; pf ub])).
Definition pull_by := legs_by pull_legs. Definition comma_by := legs_by comma_legs.
Definition J a := Ob psig a. Definition C a := Ob csig a.
Definition c_ a : map_ := lift_ csig true a (pr_ psig a) (cd_ psig a).
Definition d_ a : map_ := lift_ psig false a (pr_ csig a) (cd_ csig a).
(* c ; d ≡ 1 and d ; c ≡ 1 *)
Definition cd_one a : eq_ := let l (s : bool) := path (assoc (c_ a) (d_ a) (if s then cd_ psig a else pr_ psig a))
    [pre_ (c_ a) (lift_leg psig false a (pr_ csig a) (cd_ csig a) s); lift_leg csig true a (pr_ psig a) (cd_ psig a) s; turn (one_l (if s then cd_ psig a else pr_ psig a))] in
  pull_by a (cmp (c_ a) (d_ a)) (id_ (J a)) (l false) (l true).
Definition dc_one a : eq_ := let l (s : bool) := path (assoc (d_ a) (c_ a) (if s then cd_ csig a else pr_ csig a))
    [pre_ (d_ a) (lift_leg csig true a (pr_ psig a) (cd_ psig a) s); lift_leg psig false a (pr_ csig a) (cd_ csig a) s; turn (one_l (if s then cd_ csig a else pr_ csig a))] in
  comma_by a (cmp (d_ a) (c_ a)) (id_ (C a)) (l false) (l true).
Definition Do : list (Ty name) := [star; hom (v 0) top_; star; hom (v 2) top_]. Definition ao := mksq (v 0) (v 1) (v 2) (v 3).

(* S(t) keeps the first leg and moves the second along t *)
Definition S_pr_g (Z : Tm name) (t x : map_) (hx : Tm name) (a : sq) : eq_ := (* over E₂-prefix data, a = (E, p, cod t, x) *)
  let g := par (sE a) top_ (sp a) Z in let y := cmp t x in
  let W := Cm gg (v 4) (v 5) in let W' := Cm gg (v 6) (v 7) in
  let prg w z := at_head n_st s_gen false 5 6 (sig_ix csig) (list_sub [v 0; v 1; v 2; v w; v z]) in
  let S := former (n_st (mk_st s_nat true 4 0)) Sidx (list_sub (Row 0 10 ++ [one1 W])) in
  let CC := eqv (hom W (v 0)) (comp W W' S (v 0) (prg 6 7)) (prg 4 5) in
  let b := mksq (sE a) (sp a) (dom t) (tm y) in let p0 := pr_ csig b in
  eqn (C b) (sE a) (tm (cmp (Smap g y t x hx) (pr_ csig a))) (tm p0)
   (former (n_st (mk_st s_nat true 4 0)) (d_ctx E2 [] (d_ty CC d_nil)) (list_sub (Sl g y t x hx ++ [pf (thn (post_ (Sone_eq g y) p0) (one_l p0))]))).
Definition S_cd_g (Z : Tm name) (t x : map_) (hx : Tm name) (a : sq) : eq_ :=
  let g := par (sE a) top_ (sp a) Z in let y := cmp t x in
  let W := Cm gg (v 4) (v 5) in let W' := Cm gg (v 6) (v 7) in
  let cdg w z := at_head n_st s_gen false 5 7 (sig_ix csig) (list_sub [v 0; v 1; v 2; v w; v z]) in
  let S := former (n_st (mk_st s_nat true 4 0)) Sidx (list_sub (Row 0 10 ++ [one1 W])) in
  let CC := eqv (hom W (v 6)) (comp W W' S (v 6) (cdg 6 7)) (comp W (v 4) (cdg 4 5) (v 6) (v 8)) in
  let b := mksq (sE a) (sp a) (dom t) (tm y) in let p0 := cd_ csig b in
  eqn (C b) (cod_ t) (tm (cmp (Smap g y t x hx) (cd_ csig a))) (tm (cmp p0 t))
   (former (n_st (mk_st s_nat true 4 0)) (d_ctx E2 [] (d_ty CC d_nil)) (list_sub (Sl g y t x hx ++ [pf (path (post_ (Sone_eq g y) p0) [one_l p0; turn (one_r p0)])]))).
Definition Ds : list (Ty name) := [star; hom (v 0) top_; star; star; hom (v 3) top_; ob 2 3; star].
Definition ts := mp (v 2) (v 3) (v 5). Definition xs := mp (v 3) top_ (v 4). Definition as_ := mksq (v 0) (v 1) (v 3) (v 4).
Definition gs := par (v 0) top_ (v 1) (v 6).



(* 7. They are typed over any context *)
Section Typed.
Context (D : Ctx name) (wD : ok_ctx name T D).
Local Notation ok_ := (ok_tm name T D). Local Notation good := (good D). Local Notation goodm := (goodm D).
Tactic Notation "leaf" uconstr(P) uconstr(e) uconstr(l) := unfold Equations.good; apply (inst D P (pf e) (eq_ty e) l); [vm_compute; reflexivity|args|vm_compute; reflexivity|vm_compute; reflexivity].
Tactic Notation "leafm" uconstr(P) uconstr(t) uconstr(A) uconstr(l) := apply (inst D P t A l); [vm_compute; reflexivity|args|vm_compute; reflexivity|vm_compute; reflexivity].
Definition goods a := (ok_ (sE a) star * ok_ (sp a) (hom (sE a) top_) * ok_ (sD a) star * ok_ (sx a) (hom (sD a) top_))%type.
Definition shape (E0 : Ctx name) := ({E0 = psig} + {E0 = csig})%type.
Lemma Ob_ok E0 a : shape E0 -> goods a -> goodm (pr_ E0 a) * goodm (cd_ E0 a).
Proof.
  destruct a as [N n M x]. unfold goods. cbn [sE sp sD sx]. intros sh [[[dN dn] dM] dx].
  assert (o : ok_ (Ob E0 (mksq N n M x)) star * ok_ (tm (pr_ E0 (mksq N n M x))) (hom (Ob E0 (mksq N n M x)) N) * ok_ (tm (cd_ E0 (mksq N n M x))) (hom (Ob E0 (mksq N n M x)) M)).
  { repeat split; destruct sh as [->| ->].
    - leafm Do (Ob psig ao) (@star name) [N; n; M; x]. - leafm Do (Ob csig ao) (@star name) [N; n; M; x].
    - leafm Do (tm (pr_ psig ao)) (hom (Ob psig ao) (v 0)) [N; n; M; x]. - leafm Do (tm (pr_ csig ao)) (hom (Ob csig ao) (v 0)) [N; n; M; x].
    - leafm Do (tm (cd_ psig ao)) (hom (Ob psig ao) (v 2)) [N; n; M; x]. - leafm Do (tm (cd_ csig ao)) (hom (Ob csig ao) (v 2)) [N; n; M; x]. }
  destruct o as [[o1 o2] o3]. now repeat split.
Qed.
Section Lifts.
Context (N n M x V f h : Tm name) (dN : ok_ N star) (dn : ok_ n (hom N top_)) (dM : ok_ M star) (dx : ok_ x (hom M top_)) (dV : ok_ V star) (df : ok_ f (hom V N)) (dh : ok_ h (hom V M)).
Let a := mksq N n M x. Let F := mp V N f. Let H := mp V M h.
Definition Dl : list (Ty name) := Do ++ [star; ob 4 0; ob 4 2]. Definition fl := mp (v 4) (v 0) (v 5). Definition hl := mp (v 4) (v 2) (v 6).
Lemma lift_p : ok_ (tm (lift_ psig false a F H)) (hom V (J a)). Proof. leafm Dl (tm (lift_ psig false ao fl hl)) (hom (v 4) (J ao)) [N; n; M; x; V; f; h]. Qed.
Lemma lift_c : ok_ (tm (lift_ csig true a F H)) (hom V (C a)). Proof. leafm Dl (tm (lift_ csig true ao fl hl)) (hom (v 4) (C ao)) [N; n; M; x; V; f; h]. Qed.
Lemma leg_p (b : bool) : good (lift_leg psig false a F H b).
Proof. destruct b; [leaf Dl (lift_leg psig false ao fl hl true) [N; n; M; x; V; f; h]|leaf Dl (lift_leg psig false ao fl hl false) [N; n; M; x; V; f; h]]. Qed.
Lemma leg_c (b : bool) : good (lift_leg csig true a F H b).
Proof. destruct b; [leaf Dl (lift_leg csig true ao fl hl true) [N; n; M; x; V; f; h]|leaf Dl (lift_leg csig true ao fl hl false) [N; n; M; x; V; f; h]]. Qed.
End Lifts.
(* the same for maps as records *)
Lemma lift_ok (arrow : bool) a (f h : map_ (K := name)) : goods a -> goodm f -> goodm h -> dom f = dom h -> cod_ f = sE a -> cod_ h = sD a ->
  let E0 := if arrow then csig else psig in goodm (lift_ E0 arrow a f h) * (forall b : bool, good (lift_leg E0 arrow a f h b)).
Proof.
  intros ga gf gh e1 e2 e3. destruct a as [N n M x], f as [V N' f], h as [V' M' h]. cbn [dom cod_ sE sD] in e1, e2, e3. subst V' N' M'.
  destruct (Ob_ok psig (mksq N n M x) (left eq_refl) ga) as [[[jo _] _] _]. destruct (Ob_ok csig (mksq N n M x) (right eq_refl) ga) as [[[co _] _] _].
  destruct ga as [[[dN dn] dM] dx], gf as [[dV _] df], gh as [_ dh]. cbn [dom cod_ tm sE sp sD sx] in *.
  destruct arrow; (split; [split; [split; [exact dV|]|]|]); [exact co|now apply lift_c|intros; now apply leg_c|exact jo|now apply lift_p|intros; now apply leg_p].
Qed.
Section Legs.
Context (a : sq) (V h h' : Tm name) (ga : goods a) (dV : ok_ V star).
Lemma pull_by_ok (ua ub : eq_ (K := name)) : ok_ h (hom V (J a)) -> ok_ h' (hom V (J a)) -> good ua -> good ub ->
  eq_ty ua = eqv (hom V (sE a)) (tm (cmp (mp V (J a) h) (pr_ psig a))) (tm (cmp (mp V (J a) h') (pr_ psig a))) ->
  eq_ty ub = eqv (hom V (sD a)) (tm (cmp (mp V (J a) h) (cd_ psig a))) (tm (cmp (mp V (J a) h') (cd_ psig a))) ->
  good (pull_by a (mp V (J a) h) (mp V (J a) h') ua ub).
Proof.
  destruct a as [N n M x], ua as [a1 b1 l1 r1 q1], ub as [a2 b2 l2 r2 q2], ga as [[[dN dn] dM] dx]. unfold Equations.good. cbn [sE sp sD sx pf] in *. intros d1 d2 d3 d4 e1 e2. rewrite e1 in d3. rewrite e2 in d4.
  unfold J. leafm (Dp psig) (pf pull_legs) (eq_ty pull_legs) [N; n; M; x; V; h; h'; q1; q2].
Qed.
Lemma comma_by_ok (ua ub : eq_ (K := name)) : ok_ h (hom V (C a)) -> ok_ h' (hom V (C a)) -> good ua -> good ub ->
  eq_ty ua = eqv (hom V (sE a)) (tm (cmp (mp V (C a) h) (pr_ csig a))) (tm (cmp (mp V (C a) h') (pr_ csig a))) ->
  eq_ty ub = eqv (hom V (sD a)) (tm (cmp (mp V (C a) h) (cd_ csig a))) (tm (cmp (mp V (C a) h') (cd_ csig a))) ->
  good (comma_by a (mp V (C a) h) (mp V (C a) h') ua ub).
Proof.
  destruct a as [N n M x], ua as [a1 b1 l1 r1 q1], ub as [a2 b2 l2 r2 q2], ga as [[[dN dn] dM] dx]. unfold Equations.good. cbn [sE sp sD sx pf] in *. intros d1 d2 d3 d4 e1 e2. rewrite e1 in d3. rewrite e2 in d4.
  unfold C. leafm (Dp csig) (pf comma_legs) (eq_ty comma_legs) [N; n; M; x; V; h; h'; q1; q2].
Qed.
End Legs.
(* Steps of the calculus, with the typed pieces as hypotheses *)
Ltac gd := unfold path; lazymatch goal with
  | |- Equations.good _ (thn _ _) => apply good_thn; [exact wD|gd|gd|reflexivity..]
  | |- Equations.good _ (turn _) => apply good_turn; [exact wD|gd]
  | |- Equations.good _ (pre_ _ _) => apply good_pre; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (post_ _ _) => apply good_post; [exact wD|gd|gd|reflexivity]
  | |- Equations.good _ (assoc _ _ _) => apply good_assoc; [gd|gd|gd|reflexivity|reflexivity]
  | |- Equations.good _ (one_l _) => refine (fst (fst (good_one_l D _ _))); gd
  | |- Equations.good _ (one_r _) => refine (snd (fst (good_one_l D _ _))); gd
  | |- Equations.goodm _ (cmp _ _) => first [assumption | apply good_cmp; [gd|gd|reflexivity]]
  | |- Equations.goodm _ (id_ _) => apply good_id; gd
  | |- _ => first [assumption | match goal with h : forall b : bool, _ |- _ => apply h end | match goal with h : Equations.goodm _ ?f |- ok_tm _ _ _ (dom ?f) _ => exact (fst (fst h)) | h : Equations.goodm _ ?f |- ok_tm _ _ _ (cod_ ?f) _ => exact (snd (fst h)) end] end.
Section Retract.
Context (a : sq) (ga : goods a).
Lemma cd_ok : goodm (c_ a) * goodm (d_ a) * good (cd_one a) * good (dc_one a).
Proof.
  destruct (Ob_ok psig a (left eq_refl) ga) as [p1 p2]. destruct (Ob_ok csig a (right eq_refl) ga) as [q1 q2].
  destruct (lift_ok true a (pr_ psig a) (cd_ psig a) ga p1 p2 eq_refl eq_refl eq_refl) as [gc lc]. destruct (lift_ok false a (pr_ csig a) (cd_ csig a) ga q1 q2 eq_refl eq_refl eq_refl) as [gd_ ld].
  fold (c_ a) in gc. fold (d_ a) in gd_. pose proof (snd (fst p1)) as dN. 
  assert (jj : goodm (id_ (J a))) by exact (good_id D _ (fst (fst p1))). assert (cc : goodm (id_ (C a))) by exact (good_id D _ (fst (fst q1))).
  assert (m1 : goodm (cmp (c_ a) (d_ a))) by gd. assert (m2 : goodm (cmp (d_ a) (c_ a))) by gd.
  repeat split; try apply gc; try apply gd_.
  - unfold cd_one. apply (pull_by_ok a (J a) _ _ ga (fst (fst p1)) _ _ (snd m1) (snd jj)); [gd|gd|reflexivity|reflexivity].
  - unfold dc_one. apply (comma_by_ok a (C a) _ _ ga (fst (fst q1)) _ _ (snd m2) (snd cc)); [gd|gd|reflexivity|reflexivity].
Qed.
End Retract.
Lemma S_gen N n A V x t Z : ok_ N star -> ok_ n (hom N top_) -> ok_ A star -> ok_ V star -> ok_ x (hom V top_) -> ok_ t (hom A V) -> ok_ Z star ->
  let a := mksq N n V x in let F := mp A V t in let X := mp V top_ x in let hx := hxr (par N top_ n Z) F X in good (S_pr_g Z F X hx a) * good (S_cd_g Z F X hx a).
Proof. cbv zeta. intros. split; [leaf Ds (S_pr_g (v 6) ts xs (hxr gs ts xs) as_) [N; n; A; V; x; t; Z]|leaf Ds (S_cd_g (v 6) ts xs (hxr gs ts xs) as_) [N; n; A; V; x; t; Z]]. Qed.
End Typed.
