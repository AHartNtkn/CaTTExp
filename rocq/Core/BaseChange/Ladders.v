(* Ladders: cells between arrows along equations at their ends, their composites, and the calculation of equations between them. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.CylinderArrow Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts.
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB.
(* Ladders. A cell of ladders from r : s → t to r′ : s′ → t′ (maps W → S) is e : s ≡ s′, e′ : t ≡ t′ and w : r carried along e and e′ is r′.
   They compose and turn, and [lcalc] compares two composites by one coherence, as [calc] does for cells ≡. *)
Record led := lde { lW : Tm name; lS : Tm name; lr : Tm name; lr' : Tm name; ls : eq_ (K := name); lt_ : eq_ (K := name); lw : Tm name }.
Definition cdt (W S r : Tm name) (a b : eq_ (K := name)) := cd_ W S (lhs a) (lhs b) r (rhs a) (pf a) (rhs b) (pf b).
Definition lsph (W S : Tm name) (a b : eq_ (K := name)) := arr (hom W S) (rhs a) (rhs b).
Definition lty (x : led) := eqv (lsph (lW x) (lS x) (ls x) (lt_ x)) (cdt (lW x) (lS x) (lr x) (ls x) (lt_ x)) (lr' x).
Definition cgw W S r (a b a' b' : eq_ (K := name)) wa wb := ccg [W; S; lhs a; lhs b; r; rhs a; rhs b; pf a; pf a'; wa; pf b; pf b'; wb].
(* the third part of x ≡ y *)
Definition ltr (x y : led) wa wb := trc (lW x) (lS x) (rhs (ls x)) (rhs (lt_ x)) (cdt (lW x) (lS x) (lr x) (ls x) (lt_ x)) (cdt (lW x) (lS x) (lr x) (ls y) (lt_ y)) (lr' x) (cgw (lW x) (lS x) (lr x) (ls x) (lt_ x) (ls y) (lt_ y) wa wb) (lw y).
Definition lsa (x y : led) := eqt_ (ls x) (ls y). Definition lsb (x y : led) := eqt_ (lt_ x) (lt_ y). Definition lsw (x y : led) wa wb := eqv (lty x) (lw x) (ltr x y wa wb).
(* variables: node i has s, t, r at 2 + 6 i, 4 + 6 i, 6 + 6 i except node 0, at 2 3 4; the edge to node S k has its cells at 6 k + 6, 6 k + 8, 6 k + 10 *)
Definition ns i := match i with 0 => 2 | S k => 6 * k + 5 end. Definition nt_ i := match i with 0 => 3 | S k => 6 * k + 7 end. Definition nr i := match i with 0 => 4 | S k => 6 * k + 9 end.
Definition vl i j a b w := lde (v 0) (v 1) (v (nr i)) (v (nr j)) (eqn (v 0) (v 1) (v (ns i)) (v (ns j)) (v a)) (eqn (v 0) (v 1) (v (nt_ i)) (v (nt_ j)) (v b)) (v w).
Definition le (es : list (nat * led)) k := match nth_error es k with Some (i, _) => vl i (S k) (6 * k + 6) (6 * k + 8) (6 * k + 10) | None => vl 0 0 0 0 0 end.
Definition lnode : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3].
Definition lentry x (i : nat) : list (Ty name) := [ob 0 1; eq_ty (ls x); ob 0 1; eq_ty (lt_ x); arr (ob 0 1) (rhs (ls x)) (rhs (lt_ x)); lty x].
Definition ltree (es : list (nat * led)) := lnode ++ flat_map (fun k => lentry (le es k) k) (seq 0 (length es)).
Definition Dth := ltree [(0, le [] 0); (1, le [] 0)].
Definition gl2 k := le [(0, le [] 0); (1, le [] 0)] k.
Definition mid (es : list (nat * led)) k := match nth_error es k with Some (_, x) => [rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x] | None => [] end.
Definition st (x : led) := [lW x; lS x; lhs (ls x); lhs (lt_ x); lr x].
Definition lthn (x y : led) := let X := gl2 0 in let Y := gl2 1 in let a := thn (ls X) (ls Y) in let b := thn (lt_ X) (lt_ Y) in
  lde (lW x) (lS x) (lr x) (lr' y) (thn (ls x) (ls y)) (thn (lt_ x) (lt_ y)) (under Dth (lsph (v 0) (v 1) a b) (cdt (v 0) (v 1) (v 4) a b) (lr' Y) (st x ++ mid [(0, x); (0, y)] 0 ++ mid [(0, x); (0, y)] 1)).
Definition ltrn (x : led) := let X := gl2 0 in let a := turn (ls X) in let b := turn (lt_ X) in
  lde (lW x) (lS x) (lr' x) (lr x) (turn (ls x)) (turn (lt_ x)) (under (firstn 11 Dth) (lsph (v 0) (v 1) a b) (cdt (v 0) (v 1) (lr' X) a b) (v 4) (st x ++ mid [(0, x)] 0)).
Fixpoint lpath (x : led) (l : list led) := match l with [] => x | y :: l => lpath (lthn x y) l end.
Definition lcells := (nat -> led) -> (nat -> led) -> led.
Record lsol_ := lso { li1 : nat; li2 : nat; lx : led; lF : lcells; lpa : Tm name; lpb : Tm name; lpw : Tm name }.
Definition lsv (es : list (nat * led)) (ss : list lsol_) m := let n := 5 + 6 * length es + 6 * m in match nth_error ss m with Some x => vl (li1 x) (li2 x) n (n + 2) (n + 4) | None => vl 0 0 0 0 0 end.
Definition lctx es ss := ltree es ++ flat_map (fun m => match nth_error ss m with Some x => let e := lsv es ss m in let f := lF x (le es) (lsv es ss) in let n := 5 + 6 * length es + 6 * m in
  [eq_ty (ls e); lsa e f; eq_ty (lt_ e); lsb e f; lty e; lsw e f (v (n + 1)) (v (n + 3))] | None => [] end) (seq 0 (length ss)).
Definition largs (es : list (nat * led)) (ss : list lsol_) := match es with (_, x) :: _ => st x | [] => [] end ++ flat_map (fun k => mid es k) (seq 0 (length es)) ++
  flat_map (fun x => [pf (ls (lx x)); lpa x; pf (lt_ (lx x)); lpb x; lw (lx x); lpw x]) ss.
Definition dl0 : led := vl 0 0 0 0 0.
Definition ons (e : eq_ (K := name)) := lde (from e) (to e) (v 0) (v 0) e e (v 0).
Definition part1 (P : led -> eq_ (K := name)) (F : lcells) : cells := fun g s => P (F (fun k => ons (g k)) (fun m => ons (s m))).
Definition lcs (P : led -> eq_ (K := name)) (Q : lsol_ -> Tm name) (es : list (nat * led)) (ss : list lsol_) (L R : lcells) : Tm name :=
  calc (map (fun '(i, x) => (i, true, P x)) es) (map (fun x => (li1 x, li2 x, P (lx x), part1 P (lF x), Q x)) ss) (part1 P L) (part1 P R).
Definition lcalc es ss (L R : lcells) := let g := le es in let s := lsv es ss in let D := lctx es ss in let l := L g s in let r := R g s in let a := largs es ss in
  let es' := map (fun k => (match nth_error es k with Some (i, _) => i | None => 0 end, g k)) (seq 0 (length es)) in
  let ss' := map (fun m => match nth_error ss m with Some x => let n := 5 + 6 * length es + 6 * m in lso (li1 x) (li2 x) (s m) (lF x) (v (n + 1)) (v (n + 3)) (v (n + 5)) | None => lso 0 0 dl0 (fun _ _ => dl0) (v 0) (v 0) (v 0) end) (seq 0 (length ss)) in
  (lcs ls lpa es ss L R, lcs lt_ lpb es ss L R, under D (lty l) (lw l) (ltr l r (lcs ls lpa es' ss' L R) (lcs lt_ lpb es' ss' L R)) a).
(* A coherence over the entries of D that its sides need, and those in xs *)
Definition vtm (t : Tm name) := tm_vars t. Definition vty (A : Ty name) := ty_vars A.
Definition mem_ x l := existsb (Nat.eqb x) l.
Definition close1 (D : list (Ty name)) (l : list nat) := filter (fun x => mem_ x l || existsb (fun y => mem_ y l && mem_ x (vty (nth y D star))) (seq 0 (length D))) (seq 0 (length D)).
Fixpoint iter {A} n (f : A -> A) a := match n with 0 => a | S n => iter n f (f a) end.
Definition need D l := iter 12 (close1 D) l.
Definition posn x l := (fix go l i := match l with [] => 0 | y :: l => if Nat.eqb x y then i else go l (S i) end) l 0.
Definition cohp (D : list (Ty name)) (xs : list nat) (A : Ty name) (x y : Tm name) (l : list (Tm name)) := let N := need D (xs ++ vty A ++ vtm x ++ vtm y) in
  let r := list_sub (map (fun i => v (posn i N)) (seq 0 (length D))) in under (map (fun i => subst_ty (nth i D star) r) N) (subst_ty A r) (subst_tm x r) (subst_tm y r) (map (fun i => nth i l (v 0)) N).
(* the three parts of L ≡ R, for cells of ladders over D *)
Definition lrel D xs xt xw (L R : led) l := let wa := cohp D xs (eq_ty (ls L)) (pf (ls L)) (pf (ls R)) in let wb := cohp D xt (eq_ty (lt_ L)) (pf (lt_ L)) (pf (lt_ R)) in let ids := map v (seq 0 (length D)) in
  (wa l, wb l, cohp D xw (lty L) (lw L) (ltr L R (wa ids) (wb ids)) l).
Definition lchk D (L R : led) '(a, b, c) := (ctm (ctx_of D) a (lsa L R), ctm (ctx_of D) b (lsb L R), ctm (ctx_of D) c (lsw L R a b)).
Definition lok D (L : led) := ctm (ctx_of D) (lw L) (lty L).
(* arrows of maps *)
Record arw := aw { aW : Tm name; aV : Tm name; as_ : Tm name; at_ : Tm name; ai : Tm name }.
Definition a_s (i : arw) := mp (aW i) (aV i) (as_ i). Definition a_t (i : arw) := mp (aW i) (aV i) (at_ i).
Definition wh (i : arw) (h : map_ (K := name)) := aw (aW i) (cod_ h) (tm (cmp (a_s i) h)) (tm (cmp (a_t i) h)) (whisker (aW i) (aV i) (as_ i) (at_ i) (ai i) (cod_ h) (tm h)).
Definition arty i := arr (hom (aW i) (aV i)) (as_ i) (at_ i).
Definition vaw a b s t i := aw (v a) (v b) (v s) (v t) (v i).
(* i ▹ e, for e : F ≡ G *)
Definition Dliv : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; ob 1 5; eqv (ob 1 5) (v 6) (v 7)].
Definition liv0 := let i := vaw 0 1 2 3 4 in let e := eqn (v 1) (v 5) (v 6) (v 7) (v 8) in lde (v 0) (v 5) (ai (wh i (mpv 1 5 6))) (ai (wh i (mpv 1 5 7))) (pre_ (a_s i) e) (pre_ (a_t i) e) (v 0).
Definition liv (i : arw) (e : eq_ (K := name)) := let F := mp (from e) (to e) (lhs e) in let G := mp (from e) (to e) (rhs e) in
  lde (aW i) (to e) (ai (wh i F)) (ai (wh i G)) (pre_ (a_s i) e) (pre_ (a_t i) e)
    (under Dliv (lsph (v 0) (v 5) (ls liv0) (lt_ liv0)) (cdt (v 0) (v 5) (lr liv0) (ls liv0) (lt_ liv0)) (lr' liv0) [aW i; aV i; as_ i; at_ i; ai i; to e; lhs e; rhs e; pf e]).
(* (i ▹ f) ▹ g to i ▹ (f ; g) *)
Definition Dlas : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; star; ob 5 7].
Definition las0 := let i := vaw 0 1 2 3 4 in let f := mpv 1 5 6 in let g := mpv 5 7 8 in lde (v 0) (v 7) (ai (wh (wh i f) g)) (ai (wh i (cmp f g))) (assoc (a_s i) f g) (assoc (a_t i) f g) (v 0).
Definition las (i : arw) (f g : map_ (K := name)) := lde (aW i) (cod_ g) (ai (wh (wh i f) g)) (ai (wh i (cmp f g))) (assoc (a_s i) f g) (assoc (a_t i) f g)
    (under Dlas (lsph (v 0) (v 7) (ls las0) (lt_ las0)) (cdt (v 0) (v 7) (lr las0) (ls las0) (lt_ las0)) (lr' las0) [aW i; aV i; as_ i; at_ i; ai i; cod_ f; tm f; cod_ g; tm g]).
(* a cell of ladders, then a map *)
Definition fr (x : led) := aw (lW x) (lS x) (lhs (ls x)) (lhs (lt_ x)) (lr x). Definition to_ (x : led) := aw (lW x) (lS x) (rhs (ls x)) (rhs (lt_ x)) (lr' x).
Definition Dpo : list (Ty name) := firstn 11 Dth ++ [star; ob 1 11].
Definition lpo0 (x : led) (h : map_ (K := name)) := lde (lW x) (cod_ h) (ai (wh (fr x) h)) (ai (wh (to_ x) h)) (post_ (ls x) h) (post_ (lt_ x) h).
Definition lpo (x : led) (h : map_ (K := name)) := let y := lpo0 (gl2 0) (mpv 1 11 12) (v 0) in lpo0 x h
    (under Dpo (lsph (v 0) (v 11) (ls y) (lt_ y)) (cdt (v 0) (v 11) (lr y) (ls y) (lt_ y)) (lr' y) (st x ++ mid [(0, x)] 0 ++ [cod_ h; tm h])).
(* a cell c ≡ c′ between the same maps *)
Definition Dce : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5)].
Definition lce (i j : arw) (w : Tm name) := let r a b x := eqn a b x x (refl_ n_cell (hom a b) x) in let y := cdt (v 0) (v 1) (v 4) (r (v 0) (v 1) (v 2)) (r (v 0) (v 1) (v 3)) in
  lde (aW i) (aV i) (ai i) (ai j) (r (aW i) (aV i) (as_ i)) (r (aW i) (aV i) (at_ i)) (under Dce (cl 0 1 2 3) y (v 5) [aW i; aV i; as_ i; at_ i; ai i; ai j; w]).
Definition vi := vaw 0 1 2 3 4.

Definition ia i := [aW i; aV i; as_ i; at_ i; ai i].
(* r2: i ▹ e and i ▹ e′ for e ≡ e′ *)
Definition Dr2 : list (Ty name) := Dliv ++ [eqv (ob 1 5) (v 6) (v 7); eqv (eqv (ob 1 5) (v 6) (v 7)) (v 8) (v 9)].
Definition e8 k := eqn (v 1) (v 5) (v 6) (v 7) (v k).
Definition r2 i (e e' : eq_ (K := name)) w := lrel Dr2 [10] [10] [10] (liv vi (e8 8)) (liv vi (e8 9)) (ia i ++ [to e; lhs e; rhs e; pf e; pf e'; w]).
(* r3: along a composite of n + 1 cells *)
Fixpoint chn n k : list (Ty name) := match n with 0 => [] | S n => [ob 1 5; eqv (ob 1 5) (v k) (v (k + 1))] ++ [] end.
Definition che k := match k with 0 => e8 8 | S k => eqn (v 1) (v 5) (v (match k with 0 => 7 | S k => 9 + 2 * k end)) (v (9 + 2 * k)) (v (10 + 2 * k)) end.
Definition Dr3 n := Dliv ++ flat_map (fun k => [ob 1 5; eq_ty (che (S k))]) (seq 0 n).
Definition lpl (l : list led) := match l with x :: l => lpath x l | [] => dl0 end.
Definition r3L n := liv vi (pathl (map che (seq 0 (S n)))). Definition r3R n := lpl (map (fun k => liv vi (che k)) (seq 0 (S n))).
Definition r3 i (l : list (eq_ (K := name))) := let n := length l - 1 in lrel (Dr3 n) [] [] [] (r3L n) (r3R n) (ia i ++ [to (hd_ l); lhs (hd_ l)] ++ flat_map (fun e => [rhs e; pf e]) l).
(* r4 *)
Definition r4_ i (e : eq_ (K := name)) := lrel Dliv [] [] [] (liv vi (turn (e8 8))) (ltrn (liv vi (e8 8))) (ia i ++ [to e; lhs e; rhs e; pf e]).
(* r5: i ▹ (e ▹ p) *)
Definition Dr5 : list (Ty name) := Dliv ++ [star; ob 5 9].
Definition r5L i (e : eq_ (K := name)) (p : map_ (K := name)) := liv i (post_ e p). 
Definition r5R i (e : eq_ (K := name)) (p : map_ (K := name)) := let F := mp (from e) (to e) (lhs e) in let G := mp (from e) (to e) (rhs e) in lpath (ltrn (las i F p)) [lpo (liv i e) p; las i G p].
Definition r5 i (e : eq_ (K := name)) (p : map_ (K := name)) := lrel Dr5 [] [] [] (r5L vi (e8 8) (mpv 5 9 10)) (r5R vi (e8 8) (mpv 5 9 10)) (ia i ++ [to e; lhs e; rhs e; pf e; cod_ p; tm p]).
(* r6: i ▹ assoc *)
Definition Dr6 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; star; ob 5 7; star; ob 7 9].
Definition r6L i (f g h : map_ (K := name)) := liv i (assoc f g h).
Definition r6R i (f g h : map_ (K := name)) := lpath (ltrn (las i (cmp f g) h)) [ltrn (lpo (las i f g) h); las (wh i f) g h; las i f (cmp g h)].
Definition r6 i (f g h : map_ (K := name)) := lrel Dr6 [] [] [] (r6L vi (mpv 1 5 6) (mpv 5 7 8) (mpv 7 9 10)) (r6R vi (mpv 1 5 6) (mpv 5 7 8) (mpv 7 9 10)) (ia i ++ [cod_ f; tm f; cod_ g; tm g; cod_ h; tm h]).
(* r7: i ▹ (f ◃ e) *)
Definition Dr7 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; star; ob 1 5; star; ob 5 7; ob 5 7; eqv (ob 5 7) (v 8) (v 9)].
Definition r7L i (f : map_ (K := name)) (e : eq_ (K := name)) := liv i (pre_ f e).
Definition r7R i (f : map_ (K := name)) (e : eq_ (K := name)) := lpath (ltrn (las i f (mp (from e) (to e) (lhs e)))) [liv (wh i f) e; las i f (mp (from e) (to e) (rhs e))].
Definition r7 i (f : map_ (K := name)) (e : eq_ (K := name)) := let e0 := eqn (v 5) (v 7) (v 8) (v 9) (v 10) in lrel Dr7 [] [] [] (r7L vi (mpv 1 5 6) e0) (r7R vi (mpv 1 5 6) e0) (ia i ++ [cod_ f; tm f; to e; lhs e; rhs e; pf e]).
(* r8: a cell of ladders x and e *)
Definition Dr8 : list (Ty name) := firstn 11 Dth ++ [star; ob 1 11; ob 1 11; eqv (ob 1 11) (v 12) (v 13)].
Definition r8L x (e : eq_ (K := name)) := liv (to_ x) e.
Definition r8R x (e : eq_ (K := name)) := lpath (ltrn (lpo x (mp (from e) (to e) (lhs e)))) [liv (fr x) e; lpo x (mp (from e) (to e) (rhs e))].
Definition xa x := st x ++ mid [(0, x)] 0.
Definition r8 x (e : eq_ (K := name)) := let e0 := eqn (v 1) (v 11) (v 12) (v 13) (v 14) in lrel Dr8 [] [] [] (r8L (gl2 0) e0) (r8R (gl2 0) e0) (xa x ++ [to e; lhs e; rhs e; pf e]).
(* r9: x and assoc *)
Definition Dr9 : list (Ty name) := firstn 11 Dth ++ [star; ob 1 11; star; ob 11 13].
Definition r9L x (f g : map_ (K := name)) := las (to_ x) f g.
Definition r9R x (f g : map_ (K := name)) := lpath (ltrn (lpo (lpo x f) g)) [las (fr x) f g; lpo x (cmp f g)].
Definition r9 x (f g : map_ (K := name)) := lrel Dr9 [] [] [] (r9L (gl2 0) (mpv 1 11 12) (mpv 11 13 14)) (r9R (gl2 0) (mpv 1 11 12) (mpv 11 13 14)) (xa x ++ [cod_ f; tm f; cod_ g; tm g]).
(* r10: x ▹ h, for x ≡ a composite of n cells; r10t: turned; r11: turned twice; r12: x ≡ a · k · b solved for k *)
Definition chain n : list (nat * led) := (fix go n k (acc : list (nat * led)) := match n with 0 => acc | S n => go n (S k) (acc ++ [(k, le (acc ++ [(k, dl0)]) k)]) end) n 0 [].
Definition ch_s n := [lso 0 n dl0 (fun g s => lpl (map g (seq 0 n))) (v 0) (v 0) (v 0)].
Definition nxt n := 11 + 6 * n.
Definition Dr10 n := lctx (chain n) (ch_s n) ++ [star; ob 1 (nxt n)].
Definition vh n := mpv 1 (nxt n) (nxt n + 1).
Definition sch n := lsv (chain n) (ch_s n) 0.
Definition r10L n := lpo (sch n) (vh n). Definition r10R n := lpl (map (fun k => lpo (le (chain n) k) (vh n)) (seq 0 n)).
Definition trip := (Tm name * Tm name * Tm name)%type.
Definition r10 (x : led) (l : list led) (h : map_ (K := name)) (w : trip) := let n := length l in let '(a, b, c) := w in let m := 5 + 6 * n in
  lrel (Dr10 n) [m + 1] [m + 3] [m + 1; m + 3; m + 5] (r10L n) (r10R n) (st x ++ flat_map (fun y => mid [(0, y)] 0) l ++ [pf (ls x); a; pf (lt_ x); b; lw x; c] ++ [cod_ h; tm h]).
Definition r10t (x : led) (h : map_ (K := name)) := lrel Dpo [] [] [] (lpo (ltrn (gl2 0)) (mpv 1 11 12)) (ltrn (lpo (gl2 0) (mpv 1 11 12))) (xa x ++ [cod_ h; tm h]).
Definition r11 (x : led) := lrel (firstn 11 Dth) [] [] [] (gl2 0) (ltrn (ltrn (gl2 0))) (xa x).
Definition r11' (x : led) := lrel (firstn 11 Dth) [] [] [] (ltrn (ltrn (gl2 0))) (gl2 0) (xa x).
(* the relation of i ▹ hE = α, the components and the arrow, over Dtr *)
Definition u_arr := vaw 0 1 4 5 6.
Definition u_l := aw (v 0) (v 2) (v 9) (v 11) tLa.
Definition u_x := lde (v 0) (v 2) (ai (wh u_arr tL)) tLa (tx 0) (tx 1) (refl_ n_cell (arr (ob 0 2) (v 9) (v 11)) tLa).
Definition u_lE := lde (v 0) (v 3) (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 3) (v 13)) (v 19) (tl_ 0) (tl_ 1) (v 20).
Definition u_Up := lce (wh u_l tu) (aw (v 0) (v 3) (tm (cmp (ta_ 0) tu)) (tm (cmp (ta_ 1) tu)) (v 19)) (trv (Row 0 21)).
Definition u_R := lpath (liv u_arr tU) [ltrn (las u_arr tL tu); lpo u_x tu; u_Up].
Definition ru l := lrel Dtr [16] [18] [16; 18; 20] u_lE u_R l.
(* The components of the arrow agree over S in the given way: over BX, with 35 κ and 36-38 what C is along the arrow of V *)
Definition oi := aw (v 5) (v 10) (v 11) (v 12) (v 13). Definition omu := wh oi bL.
Definition olam := aw (v 5) jP (v 6) (v 7) Lam.
Definition oal := aw (v 5) (v 0) (tm (cmp (bz 0) jup)) (tm (cmp (bz 1) jup)) (v 8). Definition obe := aw (v 5) (v 3) (tm (cmp (bz 0) jdn)) (tm (cmp (bz 1) jdn)) (v 9).
Definition oxi := lde (v 5) jP (ai omu) Lam (vx 0) (vx 1) (refl_ n_cell (arr (hom (v 5) jP) (v 6) (v 7)) Lam).
Definition olE := lde (v 5) (v 0) (ai (wh oi bhE)) (v 8) (blE 0) (blE 1) (v 23). Definition olY := lde (v 5) (v 3) (ai (wh oi bhY)) (v 9) (blX 0) (blX 1) (v 26).
Definition oUp := lce (wh olam jup) oal Lup. Definition oDn := lce (wh olam jdn) obe Ldn.
Definition oK := lde (v 5) (v 1) (ai (wh obe di)) (ai (wh oal dp)) (turn (mce (bz 0))) (turn (mce (bz 1))) (v 35).
Definition oKR := lpath (ltrn (lpo olY di)) [las oi bhY di; ltrn (liv oi bC); ltrn (las oi bhE dp); lpo olE dp].
Definition OMl := BXl ++ [lty oK; lsa oK oKR; lsb oK oKR; lsw oK oKR (v 36) (v 37)].
Definition OM := ctx_of OMl.
Definition oLU := cmp bL jup. Definition oLD := cmp bL jdn.
Definition ozu := cmp jup dp. Definition ozd := cmp jdn di.
Definition og : list (nat * led) := [(0, lpo (liv oi bU) dp); (1, ltrn (lpo (las oi bL jup) dp)); (2, las omu jup dp); (3, liv omu jcl); (4, ltrn (las omu jdn di)); (5, lpo (las oi bL jdn) di); (6, ltrn (lpo (liv oi bD) di));
  (2, lpo (lpo oxi jup) dp); (8, lpo oUp dp); (5, lpo (lpo oxi jdn) di); (10, lpo oDn di); (3, lpo oxi ozu); (4, lpo oxi ozd); (0, las oi bhE dp); (7, las oi bhY di); (1, las oi oLU dp); (3, las oi bL ozu); (4, las oi bL ozd); (6, las oi oLD di)].
Definition mk i j x F (w : trip) := let '(a, b, c) := w in lso i j x F a b c.
Definition uar (z e y l : nat) u := [v 5; v 10; jP; v z; v 11; v 12; v 13; v 17; tm u; v 6; v 29; v 7; v 32; v e; v y; v l].
Definition tuE := Row 5 1 ++ [v 10; jP; v 0; v 11; v 12; v 13; v 17; tm jup; v 6; v 29; v 7; v 32; v 14; v 18; v 21; sve 0; v 22; sve 1; v 8; v 23].
Definition tuY := Row 5 1 ++ [v 10; jP; v 3; v 11; v 12; v 13; v 17; tm jdn; v 6; v 29; v 7; v 32; v 15; v 19; v 24; svx 0; v 25; svx 1; v 9; v 26].
Definition olEl := [liv oi bU; ltrn (las oi bL jup); lpo oxi jup; oUp]. Definition olYl := [liv oi bD; ltrn (las oi bL jdn); lpo oxi jdn; oDn].
Definition cR5 := [post_ bU dp; assoc bL jup dp; pre_ bL jcl; turn (assoc bL jdn di); turn (post_ bD di)].
Definition os : list lsol_ := [
  mk 1 2 (lpo (ltrn (las oi bL jup)) dp) (fun g s => g 1) (r10t (las oi bL jup) dp);
  mk 0 9 (lpo olE dp) (fun g s => lpath (g 0) [s 0; g 7; g 8]) (r10 olE olEl dp (ru tuE));
  mk 7 6 (lpo (liv oi bD) di) (fun g s => ltrn (g 6)) (r11 (lpo (liv oi bD) di));
  mk 6 5 (lpo (ltrn (las oi bL jdn)) di) (fun g s => ltrn (g 5)) (r10t (las oi bL jdn) di);
  mk 7 11 (lpo olY di) (fun g s => lpath (s 2) [s 3; g 9; g 10]) (r10 olY olYl di (ru tuY));
  mk 14 16 (liv oi (post_ bU dp)) (fun g s => lpath (ltrn (g 13)) [g 0; g 15]) (r5 oi bU dp);
  mk 16 17 (liv oi (assoc bL jup dp)) (fun g s => lpath (ltrn (g 15)) [g 1; g 2; g 16]) (r6 oi bL jup dp);
  mk 17 18 (liv oi (pre_ bL jcl)) (fun g s => lpath (ltrn (g 16)) [g 3; g 17]) (r7 oi bL jcl);
  mk 5 4 (las omu jdn di) (fun g s => ltrn (g 4)) (r11 (las omu jdn di));
  mk 19 18 (liv oi (assoc bL jdn di)) (fun g s => lpath (ltrn (g 18)) [ltrn (g 5); s 8; g 17]) (r6 oi bL jdn di);
  mk 18 19 (liv oi (turn (assoc bL jdn di))) (fun g s => ltrn (s 9)) (r4_ oi (assoc bL jdn di));
  mk 15 19 (liv oi (post_ bD di)) (fun g s => lpath (ltrn (g 14)) [s 2; g 18]) (r5 oi bD di);
  mk 19 15 (liv oi (turn (post_ bD di))) (fun g s => ltrn (s 11)) (r4_ oi (post_ bD di));
  mk 14 15 (liv oi bCR) (fun g s => lpath (s 5) [s 6; s 7; s 10; s 12]) (r3 oi cR5);
  mk 14 15 (liv oi bC) (fun g s => s 13) (r2 oi bC bCR (v 20));
  mk 11 9 oK (fun g s => lpath (ltrn (s 4)) [g 14; ltrn (s 14); ltrn (g 13); s 1]) (v 36, v 37, v 38);
  mk 8 12 (las olam jup dp) (fun g s => lpath (ltrn (g 7)) [g 2; g 11]) (r9 oxi jup dp);
  mk 10 13 (las olam jdn di) (fun g s => lpath (ltrn (g 9)) [s 8; g 12]) (r9 oxi jdn di);
  mk 12 13 (liv olam jcl) (fun g s => lpath (ltrn (g 11)) [g 3; g 12]) (r8 oxi jcl);
  mk 13 12 (liv olam (turn jcl)) (fun g s => ltrn (s 18)) (r4_ olam jcl)].
Definition oFL : lcells := fun g s => s 15.
Definition oFR : lcells := fun g s => lpath (ltrn (g 10)) [s 17; s 19; ltrn (s 16); g 8].
Definition oL := oK.
Definition oN := lpath (las olam jdn di) [liv olam (turn jcl); ltrn (las olam jup dp)].
Definition oR := lpath (ltrn (lpo oDn di)) [las olam jdn di; liv olam (turn jcl); ltrn (las olam jup dp); lpo oUp dp].
Definition og' i := match nth_error og i with Some (_, x) => x | None => dl0 end. Definition os' i := match nth_error os i with Some x => lx x | None => dl0 end.
