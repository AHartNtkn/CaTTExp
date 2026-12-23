(* Morphisms between points of a structure, and the lifts of points.

   A structure σ over parameters has components at the entries q, q + 1, … of its context E (the
   format of Core/Structures.v). A morphism h : σ → τ has a component for each entry. The kernel's
   component at an entry is its raw form: it carries σ_k along the transport of constant families.
     [usual_op], [raw_op]  between the raw component at a map into a parameter and a cell
                           σ_k ≡ h ; τ_k, both ways ([uo]: one after the other is the identity)
     [fuse_]               for a morphism h : σ → τ, the cell h ; [τ] ≡ [σ] between the lifts
     [fuse_at_g]           what this cell is after the universal component at an entry k
   These are programs that write terms. Core/PullLifts.v, Core/PointLifts.v and Core/PushMaps.v
   check them at the structures where they are used. Section 1 has the lemmas that type a term at
   long arguments. Sections 2 and 4 have tools for cells between cells. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).

(* 1. Typing without checking the context again, and typing of long lists of arguments *)
Definition ctm (G : Ctx name) t A := is_type name T (infer name T (check_premises name T 60) G t) A.
Definition same_ty (A B : Ty name) := is_type name T (Some A) B.
Lemma ctm_sound G t A : ctm G t A = true -> ok_tm name T G t A.
Proof. intros e. apply (infer_sound _ _ _ (check_premises_sound name T 60)). exact (is_type_sound _ _ _ _ e). Qed.
Definition sub_ (t : Tm name) l := subst_tm t (list_sub l).
(* the type that a list of arguments gives to the entry i of D *)
Definition typ (D : Ctx name) i (l : list (Tm name)) := match lookup D i with Some A => subst_ty A (list_sub (firstn i l)) | None => star end.
(* every argument has the type that its entry asks for, except those in [but] *)
Definition args_but (G D : Ctx name) (but : list nat) (l : list (Tm name)) := Nat.eqb (length l) (len D) &&
  forallb (fun i => if existsb (Nat.eqb i) but then true else match lookup D i with Some _ => ctm G (nth i l (v 0)) (typ D i l) | None => false end) (seq 0 (len D)).
Lemma list_sub_S (l : list (Tm name)) n : n < length l -> list_sub (firstn (S n) l) = sub_extend (list_sub (firstn n l)) (nth n l (v 0)).
Proof.
  intros h. assert (e : firstn (S n) l = firstn n l ++ [nth n l (v 0)]).
  { revert n h. induction l as [|x l IH]; intros n h; [cbn in h; lia|]. destruct n; [reflexivity|]. cbn [firstn nth app]. f_equal. apply IH. cbn in h. lia. }
  rewrite e. unfold list_sub. now rewrite fold_left_app.
Qed.
Lemma args_sound G D but l : args_but G D but l = true -> (forall i, existsb (Nat.eqb i) but = true -> ok_tm name T G (nth i l (v 0)) (typ D i l)) -> ok_sub name T G (list_sub l) D.
Proof.
  unfold args_but. intros all skipped. apply andb_true_iff in all as [n all]. apply Nat.eqb_eq in n. rewrite forallb_forall in all.
  assert (each : forall i A, lookup D i = Some A -> ok_tm name T G (nth i l (v 0)) (subst_ty A (list_sub (firstn i l)))).
  { intros i A found. specialize (all i). specialize (skipped i). unfold typ in all, skipped. rewrite found in all, skipped.
    destruct (existsb (Nat.eqb i) but); [now apply skipped|]. apply ctm_sound. apply all. apply in_seq. pose proof (lookup_below D i A found). lia. }
  assert (upto : forall E, len E <= len D -> (forall i A, lookup E i = Some A -> lookup D i = Some A) -> ok_sub name T G (list_sub (firstn (len E) l)) E).
  { induction E as [|E IH A]; intros le into; [constructor|]. cbn [len] in *. rewrite list_sub_S by lia. constructor.
    - apply IH; [lia|]. intros i B found. apply into. cbn [lookup]. pose proof (lookup_below E i B found). destruct (Nat.eqb_spec i (len E)); [lia|exact found].
    - apply each. apply into. cbn [lookup]. now rewrite Nat.eqb_refl. }
  specialize (upto D (le_n _) (fun _ _ e => e)). now rewrite <- n, firstn_all in upto.
Qed.
Fixpoint known G D (l : list (Tm name)) (but : list nat) : Type := match but with [] => unit | i :: but => ok_tm name T G (nth i l (v 0)) (typ D i l) * known G D l but end.
Lemma args_known G D but l : args_but G D but l = true -> known G D l but -> ok_sub name T G (list_sub l) D.
Proof.
  intros all k. apply (args_sound G D but l all). clear all. induction but as [|j but IH]; intros i e; [discriminate|]. destruct k as [a k].
  cbn [existsb] in e. destruct (Nat.eqb i j) eqn:q; [apply Nat.eqb_eq in q; rewrite q; exact a|exact (IH k i e)].
Qed.
Lemma put G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> same_ty (subst_ty A (list_sub l)) B = true -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d e. unfold same_ty in e. apply is_type_sound in e. injection e as <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
Lemma ok_as G t A B : ok_tm name T G t A -> same_ty A B = true -> ok_tm name T G t B.
Proof. intros d e. unfold same_ty in e. apply is_type_sound in e. injection e as <-. exact d. Qed.
Lemma ctx_tail G B : ok_ctx name T (extend G B) -> ok_ctx name T G. Proof. intros w. now inversion w. Qed.
Lemma weak1 G B t A : ok_ctx name T G -> ok_tm name T G t A -> ok_tm name T (extend G B) t A.
Proof.
  intros w d. rewrite <- (proj1 (proj2 (subst_ids (len G))) t), <- (proj1 (subst_ids (len G)) A). apply (Kernel.kernel_subst _ _ G); [exact w| |exact d].
  apply ids_into; [|exact w]. intros i C found. cbn [lookup]. pose proof (lookup_below G i C found). destruct (Nat.eqb_spec i (len G)); [lia|exact found].
Qed.
(* a term in the place of the last entry *)
Definition at_last (G : Ctx name) (t x : Tm name) := subst_tm t (sub_extend (ids (len G)) x).
Lemma put_last G B x t A A' : ok_ctx name T G -> ok_tm name T G x B -> ok_ctx name T (extend G B) -> ok_tm name T (extend G B) t A -> subst_ty A (sub_extend (ids (len G)) x) = A' -> ok_tm name T G (at_last G t x) A'.
Proof.
  intros w d w' e <-. apply (Kernel.kernel_subst _ _ (extend G B)); [exact w'| |exact e]. constructor; [apply ids_into; [auto|exact w]|].
  now rewrite (proj1 (subst_ids (len G)) B).
Qed.
Definition same_tm (t u : Tm name) := same_ty (eqv star t t) (eqv star t u).
Lemma same_tm_eq t u : same_tm t u = true -> t = u. Proof. intros e. unfold same_tm, same_ty in e. apply is_type_sound in e. now injection e. Qed.
Lemma good_sound G (e : eq_ (K := name)) : ctm G (pf e) (eq_ty e) = true -> good G e. Proof. apply ctm_sound. Qed.
Ltac vmc := vm_cast_no_check (eq_refl true).
(* a program for equations, moved along a substitution *)
Definition se_ (e : eq_ (K := name)) l : eq_ := eqn (sub_ (from e) l) (sub_ (to e) l) (sub_ (lhs e) l) (sub_ (rhs e) l) (sub_ (pf e) l).
Definition sm (m : map_ (K := name)) l : map_ := mp (sub_ (dom m) l) (sub_ (cod_ m) l) (sub_ (tm m) l).
Definition rfl A B f : eq_ := eqn A B f f (refl_ n_cell (hom A B) f).

(* 2. Components of a morphism at an entry *)
Definition Row a k : list (Tm name) := map v (seq a k).
Definition raw_head q E e A := nat_head n_st n_cell Kernel.bare_same Kernel.multimap q E e A.
Definition ones q E n := map (fun i => one_at n_st n_cell Kernel.bare_same Kernel.multimap q E i) (seq q (n - q)).
(* the operation at the entry k : X → F, F over the parameters: from the raw component to σ_k ≡ h ; τ_k *)
Definition opP (W : Tm name) (x : map_) := tm (cmp (id_ W) x).
(* the target of the entry k, over the parameters *)
Definition tgt_ (E : Ctx name) k := match lookup E k with Some (arr star _ t) => t | _ => v 0 end.
Definition con q E k (ps sg ta hs : list (Tm name)) F x : eq_ := let W := nt sg 0 in let m := k - q in let p := opP W (mp W F x) in
  let E0 := Brep.take k E in let B := arr star (v q) (tgt_ E k) in
  eqn W F (along n_st q E0 B (ps ++ firstn m sg) (firstn m ta) (firstn m hs) p) p (constant n_st q E0 B (ps ++ firstn m sg) (firstn m ta) (firstn m hs) p).
Definition usual_op q E k ps sg ta hs F : eq_ := let W := nt sg 0 in let i := k - q in let x := nt sg i in
  let c := con q E k ps sg ta hs F x in
  path (turn (one_l (mp W F x))) [turn c; eqn W F (lhs c) (tm (cmp (mp W (nt ta 0) (nt hs 0)) (mp (nt ta 0) F (nt ta i)))) (nt hs i)].
Definition raw_op q E k ps sg ta hs F (u : eq_) : Tm name := let W := nt sg 0 in let i := k - q in let c := con q E k ps sg ta hs F (nt sg i) in
  pf (path c [one_l (mp W F (nt sg i)); u]).
Definition lhs_of (A : Ty name) := match A with eqv _ x _ | arr _ x _ => x | _ => v 0 end.
Definition ty_of (A : Ty name) := match A with eqv B _ _ | arr B _ _ => B | _ => star end.
(* f ≡ g carried: a : f ≡ f′, b : g ≡ g′ give f′ ≡ g′ *)
Definition Dv : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7)].
Definition cv (W S f g c f' a g' b : Tm name) := under Dv (ob 0 1) (v 5) (v 7) [W; S; f; g; c; f'; a; g'; b].
(* The type of the component at a cell entry e, over Γ, σ (with the cell), τ, h before e *)
Definition cty q E e : Ty name := let m := e - q in let s i := v (if Nat.ltb i q then i else i + 1 + m) in
  match lookup E e with Some A => comp_ty n_st n_cell Kernel.bare_same Kernel.multimap q E e A (list_sub (Row 0 (S e))) (list_sub (map s (seq 0 (S e)))) (fun k => v (S e + m + (k - q))) (fun k => v (S e + m + (k - q))) | None => star end.
Definition raw_c q E e := lhs_of (cty q E e). Definition raw_t q E e := ty_of (cty q E e).
(* a cell u : f ≡ h ; x′ for f : W → E₀, followed by p : E₀ → S₀ *)
Definition side (E0 S0 p : Tm name) (h : map_) (u : eq_) (x' : map_) : eq_ :=
  thn (post_ u (mp E0 S0 p)) (assoc h x' (mp E0 S0 p)).
Definition kn_beta q ix (l : list (Tm name)) := former (n_st (mk_st s_nat_beta true q 0)) ix (list_sub l).
Definition con_ix q E k F := let E0 := Brep.take k E in let B := arr star (v q) F in over_frame E0 B (constant_C n_st q E0 B).
(* for σ and 1_σ : the usual component at k is the unit *)
Definition Du : list (Ty name) := [star; star; ob 0 1; ob 0 1; let o := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) in eqv (ob 0 1) (v 3) o; let o := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) in eqv (ob 0 1) (v 3) o;
  let o := comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2) in eqv (eqv (ob 0 1) (v 3) o) (v 4) (v 5)].
Definition usual_one q E k (ps sg : list (Tm name)) F : Tm name := let m := k - q in let W := nt sg 0 in let x := nt sg m in let X := mp W F x in let on := map (fun t => subst_tm t (list_sub (ps ++ sg))) (ones q E (S k)) in
  let c := con q E k ps sg sg on F x in let a1 := lhs c in let one_ := nt on m in
  let c0 := eqn (v 0) (v 1) (v 3) (opP (v 0) (mp (v 0) (v 1) (v 2))) (v 4) in
  under Du (eqv (ob 0 1) (v 2) (opP (v 0) (mp (v 0) (v 1) (v 2))))
    (pf (path (turn (one_l (mp (v 0) (v 1) (v 2)))) [turn c0; eqn (v 0) (v 1) (v 3) (opP (v 0) (mp (v 0) (v 1) (v 2))) (v 5)]))
    (pf (turn (one_l (mp (v 0) (v 1) (v 2)))))
    [W; F; x; a1; pf c; one_; kn_beta q (con_ix q E k (tgt_ E k)) (ps ++ firstn m sg ++ [opP W X; along_one n_st q (Brep.take k E) (arr star (v q) (tgt_ E k)) (ps ++ firstn m sg) (opP W X)])].

(* 3. The kernel's whiskering of ≡ by a map, which is an induction term, and the same as one coherence *)
(* whiskering by the kernel's second form and by one coherence *)
Definition Pw : list (Ty name) := [star; star; ob 0 1; star; ob 1 3].
Definition Pwc := ctx_of Pw.
Definition hv_ f := comp (v 0) (v 1) (v 2) (v 3) f.
Definition WN f g c := whiskN n_cell [false] (v 0) (v 1) (v 2) (v 3) [(f, g)] c.
Definition BU W A0 h S0 f g q := under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5)) [W; A0; h; S0; f; g; q].
Definition BU0 f g c := BU (v 0) (v 1) (v 2) (v 3) f g c.
Definition rf := refl_ n_cell (ob 1 3) (v 4).
Definition Rr := refl_ n_cell (ob 0 3) (hv_ (v 4)).
Definition Aw : Ty name := eqv (ob 0 3) (hv_ (v 4)) (hv_ (v 5)).
Definition jc := J_comp n_cell Pwc (ob 1 3) (v 4) Aw (ids 5) Rr.
Definition wt := eqv (ob 0 3) (hv_ (v 4)) (hv_ (v 4)).
Definition rb := under Pw wt Rr (BU0 (v 4) (v 4) rf) (Row 0 5).
Definition wb0 := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 7)] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 7)
  [v 0; v 3; hv_ (v 4); hv_ (v 4); WN (v 4) (v 4) rf; Rr; jc; BU0 (v 4) (v 4) rf; rb].
Definition WBt := eqv Aw (WN (v 4) (v 5) (v 6)) (BU0 (v 4) (v 5) (v 6)).
Definition WBg := ind n_cell Pwc (ob 1 3) (v 4) WBt false (list_sub (Row 0 7 ++ [wb0])).
Definition WB W X h Y f g c := subst_tm WBg (list_sub [W; X; h; Y; f; g; c]).
(* p ≡ q ≡ r ≡ s between two maps f ≡ g *)
Definition tr2 W S0 f g p q r a b := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 7)] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 7)
  [W; S0; f; g; p; q; a; r; b].
Definition mpv a b f := mp (K := name) (v a) (v b) (v f). Definition eqvv a b f g c := eqn (K := name) (v a) (v b) f g (v c).
(* 4. The lift of a point along a morphism *)
(* The lift, fused: h ; [τ] ≡ [σ] for a morphism h : σ → τ with raw components *)
Section Fuse.
Context (q : nat) (E : Ctx name).
Let n := len E. Let m := n - q. Let Gm := Brep.take q E.
Definition Uo ps := at_head n_st s_form false q q (sig_ix E) (list_sub ps).
Definition lft ps sg := last_lift n_st q E ps sg.
Definition fphi := fun l => lft (Row 0 q) l.
Definition fuse_ ps (sg ta hs : list (Tm name)) : eq_ := let W := nt sg 0 in
  eqn W (Uo ps) (tm (cmp (mp W (nt ta 0) (nt hs 0)) (mp (nt ta 0) (Uo ps) (lft ps ta)))) (lft ps sg) (subst_tm (natural n_st n_cell q E Gm (list_sub (Row 0 q)) (Uo (Row 0 q)) fphi (Row q m) (Row n m) (Row (n + m) m)) (list_sub (ps ++ sg ++ ta ++ hs))).
(* σ_k ≡ [σ] ; υ_k *)
Definition gn ps k := nt (last_all n_st q E ps) (k - q).
Definition lk ps sg k F : eq_ := usual_op q E k ps sg (last_all n_st q E ps) (last_lifts n_st q E ps sg) F.
(* what the fused cell is at the operation k *)
Definition at_k ps sg ta hs k F : eq_ := post_ (fuse_ ps sg ta hs) (mp (Uo ps) F (gn ps k)).
Definition at_k' ps sg ta hs k F : eq_ := let W := nt sg 0 in let h := mp W (nt ta 0) (nt hs 0) in
  path (assoc h (mp (nt ta 0) (Uo ps) (lft ps ta)) (mp (Uo ps) F (gn ps k))) [pre_ h (turn (lk ps ta k F)); turn (usual_op q E k ps sg ta hs F); lk ps sg k F].
Definition at_C ps sg ta hs k F := let e := at_k ps sg ta hs k F in eqv (eq_ty e) (pf e) (pf (at_k' ps sg ta hs k F)).
Definition at_base k F : Tm name := let ps := Row 0 q in let sg := Row q m in let W := v q in let l := lft ps sg in let u := gn ps k in let P := Uo ps in
  let hs := ones q E n in let fz := pf (fuse_ ps sg sg hs) in let e := nt sg (k - q) in
  let D : list (Ty name) := [star; star; star; ob 0 2; ob 0 1; ob 1 2; eqv (ob 0 2) (v 3) (comp (v 0) (v 1) (v 4) (v 2) (v 5));
     eqv (ob 0 1) (opP (v 0) (mp (v 0) (v 1) (v 4))) (v 4); eqv (eqv (ob 0 1) (opP (v 0) (mp (v 0) (v 1) (v 4))) (v 4)) (v 7) (unit_l n_cell (v 0) (v 1) (v 4));
     eqv (ob 0 2) (v 3) (opP (v 0) (mp (v 0) (v 2) (v 3))); eqv (eqv (ob 0 2) (v 3) (opP (v 0) (mp (v 0) (v 2) (v 3)))) (v 9) (pf (turn (one_l (mp (v 0) (v 2) (v 3)))))] in
  let h := id_ (v 0) in let L := mp (v 0) (v 1) (v 4) in let U := mp (v 1) (v 2) (v 5) in let le := eqn (v 0) (v 2) (v 3) (comp (v 0) (v 1) (v 4) (v 2) (v 5)) (v 6) in
  let a := post_ (eqn (v 0) (v 1) (opP (v 0) L) (v 4) (v 7)) U in
  let b := path (assoc h L U) [pre_ h (turn le); turn (eqn (v 0) (v 2) (v 3) (opP (v 0) (mp (v 0) (v 2) (v 3))) (v 9)); le] in
  under D (eq_ty a) (pf a) (pf b)
    [W; P; F; e; l; u; pf (lk ps sg k F); fz; former (n_st (mk_st s_nat_beta true q 0)) (d_ctx E [] (d_ctx Gm [] (d_sub (list_sub (Row 0 q)) (d_ty (natural_C q E Gm (Uo (Row 0 q)) fphi) d_nil)))) (list_sub (Row 0 n ++ [unit_l n_cell W P l]));
     pf (usual_op q E k ps sg sg hs F); usual_one q E k ps sg F].
Definition fuse_at_g k F := former (n_st (mk_st s_nat true q 0)) (d_ctx E [] (d_ty (at_C (Row 0 q) (Row q m) (Row n m) (Row (n + m) m) k F) d_nil)) (list_sub (Row 0 (n + m + m) ++ [at_base k F])).
End Fuse.
(* usual after raw gives the cell back *)
Definition uo q E k ps sg ta hs F (u : eq_) : Tm name := let W := nt sg 0 in let x := nt sg (k - q) in let c := con q E k ps sg ta hs F x in
  let X := mp (v 0) (v 1) (v 2) in let c0 := eqn (v 0) (v 1) (v 4) (opP (v 0) X) (v 5) in let u0 := eqn (v 0) (v 1) (v 2) (v 3) (v 6) in
  under [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (opP (v 0) X); eqv (ob 0 1) (v 2) (v 3)] (eqv (ob 0 1) (v 2) (v 3))
   (pf (path (turn (one_l X)) [turn c0; path c0 [one_l X; u0]])) (v 6) [W; F; x; rhs u; lhs c; pf c; pf u].
(* 5. Cells between cells. Agreement in solved form: a ≡ c · b · q⁻¹, for cv c a b ≡ q *)
Definition Dk4 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); eqv (ob 0 1) (v 5) (v 7)].
Definition sol4 := pf (path (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) [eqn (v 0) (v 1) (v 3) (v 7) (v 8); turn (eqn (v 0) (v 1) (v 5) (v 7) (v 9))]).
Definition cv4 := cv (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Definition solve s := under (Dk4 ++ [eqv (eqv (ob 0 1) (v 5) (v 7)) cv4 (v 9)]) (eqv (ob 0 1) (v 2) (v 5)) (v 6) sol4 s.
Definition unsolve s := under (Dk4 ++ [eqv (eqv (ob 0 1) (v 2) (v 5)) (v 6) sol4]) (eqv (ob 0 1) (v 5) (v 7)) cv4 (v 9) s.
(* c, a, b, q as cells *)
Definition l4 (c a b q : eq_ (K := name)) := [from c; to c; lhs c; rhs c; pf c; rhs a; pf a; rhs b; pf b; pf q].
Definition solved (c a b q : eq_ (K := name)) := pf (path c [b; turn q]).
Definition sol_ty c a b q := eqv (eqv (hom (from c) (to c)) (lhs c) (rhs a)) (pf a) (solved c a b q).
Definition buq (h : map_ (K := name)) (z : eq_) : eq_ := eqn (dom h) (to z) (tm (cmp h (lhs_m z))) (tm (cmp h (rhs_m z))) (BU (dom h) (cod_ h) (tm h) (to z) (lhs z) (rhs z) (pf z)).
(* cells between two cells of type ≡ *)
Definition ctr (a b : Tm name) (e1 e2 e3 : eq_ (K := name)) := tr2 (from e1) (to e1) (lhs e1) (rhs e1) (pf e1) (pf e2) (pf e3) a b.
Definition csy (e1 e2 : eq_ (K := name)) (a : Tm name) := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)] (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4)
  [from e1; to e1; lhs e1; rhs e1; pf e1; pf e2; a].
(* Chains of cells between maps A → B, bracketed in two ways. In [es], true is a cell e_i : x_i ≡ x_{i+1}, false one x_{i+1} ≡ x_i *)
Definition che (i : nat) (d : bool) : eq_ (K := name) := let n j := v (match j with 0 => 2 | S k => 3 + 2 * k end) in
  if d then eqn (v 0) (v 1) (n i) (n (S i)) (v (4 + 2 * i)) else eqn (v 0) (v 1) (n (S i)) (n i) (v (4 + 2 * i)).
Definition chD (ds : list bool) : list (Ty name) := [star; star; ob 0 1] ++ flat_map (fun '(i, d) => let e := che i d in ([ob 0 1; eqv (ob 0 1) (lhs e) (rhs e)] : list (Ty name))) (combine (seq 0 (length ds)) ds).
Definition ne (es : list (eq_ (K := name))) i := nth i es (eqn (v 0) (v 0) (v 0) (v 0) (v 0)).
(* the same with one more cell out of the node j, last in the lists *)
Definition rebrk1 (es : list (bool * eq_)) j (L : eq_ (K := name)) (F G : list (eq_ (K := name)) -> eq_ (K := name)) : Tm name :=
  let ds := map fst es in let gs := map (fun '(i, d) => che i d) (combine (seq 0 (length ds)) ds) in let k := 3 + 2 * length ds in
  let n j := v (match j with 0 => 2 | S k => 3 + 2 * k end) in let gs := gs ++ [eqn (v 0) (v 1) (n j) (v k) (v (S k))] in
  let e0 := match es with (d, e) :: _ => (from e, to e, if d then lhs e else rhs e) | _ => (v 0, v 0, v 0) end in
  under (chD ds ++ [ob 0 1; eqv (ob 0 1) (n j) (v k)]) (eq_ty (F gs)) (pf (F gs)) (pf (G gs))
    ([fst (fst e0); snd (fst e0); snd e0] ++ flat_map (fun de : bool * eq_ (K := name) => let (d, e) := de in [if d then rhs e else lhs e; pf e]) es ++ [rhs L; pf L]).
(* (f₁ · f₂⁻¹) ▹ u ≡ (f₁ ▹ u) · (f₂ ▹ u)⁻¹ ≡ g₁ · g₂⁻¹ *)
Definition Dp2 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 5) (v 3); star; ob 1 7].
Definition postpath (f1 f2 : eq_ (K := name)) (u : map_) := let a := eqvv 0 1 (v 2) (v 3) 4 in let b := eqvv 0 1 (v 5) (v 3) 6 in let u' := mpv 1 7 8 in
  under Dp2 (eq_ty (post_ (path a [turn b]) u')) (pf (post_ (path a [turn b]) u')) (pf (path (post_ a u') [turn (post_ b u')])) [from f1; to f1; lhs f1; rhs f1; pf f1; lhs f2; pf f2; cod_ u; tm u].
Definition Dc2 : list (Ty name) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); ob 0 1; eqv (ob 0 1) (v 7) (v 3); eqv (ob 0 1) (v 7) (v 3); eqv (eqv (ob 0 1) (v 7) (v 3)) (v 8) (v 9)].
Definition cong2 (f1 g1 f2 g2 : eq_ (K := name)) q1 q2 := let P i j := path (eqvv 0 1 (v 2) (v 3) i) [turn (eqvv 0 1 (v 7) (v 3) j)] in
  under Dc2 (eqv (ob 0 1) (v 2) (v 7)) (pf (P 4 8)) (pf (P 5 9)) [from f1; to f1; lhs f1; rhs f1; pf f1; pf g1; q1; lhs f2; pf f2; pf g2; q2].
