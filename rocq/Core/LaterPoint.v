(* The type at a cell c : a ≡ y is a retract of the type at a and refl: an operation there has
   one back that undoes it (Core/LaterPaths.v). Everything is built from the row (con). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractPoint Core.ContractInduction Core.LaterPaths.
Import ListNotations.

Section Paths.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall co ix r, coh_rows cell (same_name K T) (con_name co) ix = Some r -> term_rows K T (cell (con_name co)) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell). Local Notation start := (start cell).
(* The types at which refl is typed, and moves with a substitution *)
Context (fine : Ty K -> bool) (fine_subst : forall A s, fine (subst_ty A s) = fine A) (fine_eqv : forall A a b, fine (eqv A a b) = fine A)
  (refl_fine : forall G A a, ok_ctx G -> ok_ty G A -> fine A = true -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a))
  (refl_move : forall G A a s, ok_ty G A -> fine A = true -> subst_tm (refl_ A a) s = refl_ (subst_ty A s) (subst_tm a s)).

Ltac isfine := rewrite ?fine_eqv, ?fine_subst, ?fine_eqv; assumption.
Ltac mv A a s := let h := fresh in eassert (h : ok_ty _ A) by eassumption; rewrite (refl_move _ A a s h) by isfine; clear h.
Ltac nf := subst_nf mv. Ltac fit H := fit_by mv H. Ltac give H := give_by mv H.

Local Notation retr := (retr T). Local Notation undone := (undone T).
Local Notation tm_at := (tm_at T). Local Notation ty_at := (ty_at T). Local Notation snoc := (snoc T). Local Notation ids_sub := (ids_sub T). Local Notation pair_facts := (pair_facts T). Local Notation ext_facts := (ext_facts T).
Local Notation undone_at := (undone_at T). Local Notation retr_at := (retr_at T).
Local Notation elim := (elim cell T rows name_refl fine refl_fine refl_move). Local Notation eqv_trans := (eqv_trans cell T rows name_refl fine refl_fine refl_move).
Local Notation cong_here := (cong_here cell T rows name_refl fine fine_subst refl_fine refl_move). Local Notation undone_trans := (undone_trans cell T rows name_refl fine fine_subst refl_fine refl_move).
Local Notation retr_path := (retr_path cell T rows name_refl fine fine_subst refl_fine refl_move).
(* Along e : c1 ≡ c2 between cells a ≡ y, the types Z(y, c1) and Z(y, c2) are retracts of each other *)
Section Point.
Context (P : Ctx K) (B : Ty K) (a : Tm K) (wP : ok_ctx P) (dB : ok_ty P B) (fB : fine B = true) (da : ok_tm P a B).
Local Notation n := (len P). Local Notation M := (pair_ctx true P B a).
Context (Z : Ty K) (dZ : ok_ty M Z) (fZ : fine Z = true) (sZ : is_star Z = false).
Local Notation at_ s y c := (sub_extend (sub_extend s y) c).
Lemma wM_ : ok_ctx M. Proof. now apply pair_ok. Qed.
Lemma at_ok G s y c : ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_sub G (at_ s y c) M.
Proof. intros. now apply (pair_sub T true). Qed.
Lemma move_point G s y c1 c2 e : ok_ctx G -> ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c1 (eqv (subst_ty B s) (subst_tm a s) y) -> ok_tm G c2 (eqv (subst_ty B s) (subst_tm a s) y) ->
  ok_tm G e (eqv (eqv (subst_ty B s) (subst_tm a s) y) c1 c2) -> retr G (subst_ty Z (at_ s y c1)) (subst_ty Z (at_ s y c2)) * retr G (subst_ty Z (at_ s y c2)) (subst_ty Z (at_ s y c1)).
Proof.
  intros w ds dy d1 d2 de. set (W := eqv (subst_ty B s) (subst_tm a s) y) in *.
  assert (dBs : ok_ty G (subst_ty B s)) by exact (ty_at _ _ _ _ wP dB ds). assert (das : ok_tm G (subst_tm a s) (subst_ty B s)) by exact (tm_at _ _ _ _ _ wP da ds).
  assert (dW : ok_ty G W) by now apply eqv_ok. assert (fW : fine W = true) by (unfold W; now rewrite fine_eqv, fine_subst).
  destruct (ext_facts _ _ w dW) as [[[w1 i1] l1] t1]. assert (ds' : ok_sub (extend G W) s P) by now apply wk_sub_any.
  assert (dC : ok_ty (extend G W) (subst_ty Z (at_ s y (var (len G))))) by (apply (ty_at _ _ _ _ wM_ dZ); apply at_ok; [exact ds'|now apply wk_tm|exact l1]).
  assert (go : forall (d : bool) u v, ok_tm G u W -> ok_tm G v W -> ok_tm G e (if d then eqv W u v else eqv W v u) -> retr G (subst_ty Z (at_ s y u)) (subst_ty Z (at_ s y v))).
  { intros d u v du dv dd. destruct (pair_facts d G W u w dW du) as [[[[[wD iD] vD] cD] tD] uD].
    pose proof (retr_path d G W u (subst_ty Z (at_ s y (var (len G)))) w dW fW du ltac:(now destruct Z) dC ltac:(now rewrite fine_subst)) as r.
    assert (a1 : ok_sub G (at_ (ids (len G)) v e) (pair_ctx d G W u)) by (apply pair_sub; auto; [now apply ids_sub|now ids_off|now ids_off]).
    assert (t0 : ok_ty G (subst_ty (subst_ty Z (at_ s y (var (len G)))) (sub_extend (ids (len G)) u))) by (apply (ty_at _ _ _ _ w1 dC); apply snoc; [now apply ids_sub|now ids_off]).
    apply (retr_at _ _ _ G (at_ (ids (len G)) v e)) in r; auto; [|rewrite <- (proj1 (subst_ids (len G)) (subst_ty _ (sub_extend (ids (len G)) u))); exact (ty_at _ _ _ _ w t0 iD)|unfold pair_ctx in *; inversion wD; subst; now apply wk_ty].
    match type of r with retr _ ?X ?Y => replace (subst_ty Z (at_ s y u)) with X; [replace (subst_ty Z (at_ s y v)) with Y; [exact r|]|] end; unfold W in *; nf; reflexivity. }
  split; [exact (go true c1 c2 d1 d2 de)|exact (go false c2 c1 d2 d1 de)].
Qed.

(* The composite of c : a ≡ y with q : y ≡ x, or q : x ≡ y, joined to c at q = refl *)
Local Notation W := (eqv B a (var n)).
Lemma over_M : ok_ty M B * ok_tm M a B * ok_tm M (var n) B * ok_tm M (var (S n)) W * ok_ty M W * ok_sub M (ids n) P * ok_sub M (ids (S (S n))) M.
Proof.
  destruct (pair_facts true P B a wP dB da) as [[[[[wD iD] vD] cD] tD] uD]. repeat split; auto; [now apply eqv_ok|exact (ids_sub _ wD)].
Qed.
Lemma compose_cell d : { cq & (ok_tm (pair_ctx d M B (var n)) cq (eqv B a (var (S (S n)))) * { b & ok_tm M b (eqv W (subst_tm cq (start M B (var n))) (var (S n))) })%type }.
Proof.
  destruct over_M as [[[[[[tB ta] ty] tc] tW] iP] iM]. assert (wM := wM_). destruct (pair_facts d M B (var n) wM tB ty) as [[[[[wE iE] vE] cE] tE] uE]. cbn [len pair_ctx] in iE, vE, cE.
  assert (iPE : ok_sub (pair_ctx d M B (var n)) (ids n) P) by (inversion iE as [|? ? ? ? ? k _]; subst; inversion k; assumption).
  destruct (elim d M B (var n) (eqv B a (var (S (S n)))) (var (S n)) wM tB fB ty eq_refl) as [cq [dcq [b db]]].
  - apply eqv_ok; auto. fit (tm_at _ _ _ _ _ wP da iPE).
  - fit tc.
  - exists cq. split; [exact dcq|]. exists b. fit db.
Qed.
Lemma compose_at d cq : ok_tm (pair_ctx d M B (var n)) cq (eqv B a (var (S (S n)))) -> forall G s y c x q, ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_tm G x (subst_ty B s) ->
  ok_tm G q (if d then eqv (subst_ty B s) y x else eqv (subst_ty B s) x y) -> ok_tm G (subst_tm cq (at_ (at_ s y c) x q)) (eqv (subst_ty B s) (subst_tm a s) x).
Proof.
  intros dcq G s y c x q ds dy dc dx dq. destruct over_M as [[[[[[tB ta] ty] tc] tW] iP] iM]. assert (wM := wM_). pose proof (at_ok G s y c ds dy dc) as a1.
  fit (tm_at _ _ _ _ _ (pair_ok T d M B (var n) wM tB ty) dcq (pair_sub T d G M B (var n) _ x q tB ty a1 ltac:(lens; now rewrite !(proj1 unused) by scope) ltac:(lens; rewrite !(proj1 unused) by scope; cbn [subst_tm]; rewrite sub_before, sub_last by num; exact dq))).
Qed.
Lemma Z_at G s y c : ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_ty G (subst_ty Z (at_ s y c)).
Proof. intros. apply (ty_at _ _ _ _ wM_ dZ). now apply at_ok. Qed.
(* An operation out of Z moved along q : y ≡ x, or q : x ≡ y *)
Lemma carry d cq f : ok_tm (pair_ctx d M B (var n)) cq (eqv B a (var (S (S n)))) ->
  ok_tm (extend M Z) f (subst_ty Z (at_ (ids n) (var n) (subst_tm cq (start M B (var n))))) ->
  { F & (ok_tm (pair_ctx d (extend M Z) B (var n)) F (subst_ty Z (at_ (ids n) (var (S (S (S n)))) (subst_tm cq (at_ (ids (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n)))))))))
     * { b & ok_tm (extend M Z) b (eqv (subst_ty Z (at_ (ids n) (var n) (subst_tm cq (start M B (var n))))) (subst_tm F (start (extend M Z) B (var n))) f) })%type }.
Proof.
  intros dcq df. destruct over_M as [[[[[[tB ta] ty] tc] tW] iP] iM]. assert (wM := wM_). destruct (ext_facts _ _ wM dZ) as [[[wN iN] lN] _].
  assert (tB' : ok_ty (extend M Z) B) by now apply wk_ty. assert (ty' : ok_tm (extend M Z) (var n) B) by now apply wk_tm.
  destruct (pair_facts d (extend M Z) B (var n) wN tB' ty') as [[[[[wE iE] vE] cE] tE] uE]. cbn [len pair_ctx] in iE, vE, cE.
  assert (iPE : ok_sub (pair_ctx d (extend M Z) B (var n)) (ids n) P) by (inversion iE as [|? ? ? ? ? k _]; subst; inversion k as [|? ? ? ? ? k2 _]; subst; inversion k2; assumption).
  assert (cE' : ok_tm (pair_ctx d (extend M Z) B (var n)) (var (S n)) W) by (inversion iE as [|? ? ? ? ? k _]; subst; inversion k as [|? ? ? ? ? _ k2]; subst; unfold towards in k2; fit k2).
  destruct (elim d (extend M Z) B (var n) (subst_ty Z (at_ (ids n) (var (S (S (S n)))) (subst_tm cq (at_ (ids (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n))))))))) f wN tB' fB ty') as [F [dF [b db]]].
  - now destruct Z.
  - apply Z_at; [exact iPE|now ids_off|]. ids_off. pose proof (compose_at d cq dcq _ (ids n) (var n) (var (S n)) (var (S (S (S n)))) (var (S (S (S (S n))))) iPE) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k. apply k; auto.
  - fit df.
  - exists F. split; [exact dF|]. exists b. fit db.
Qed.

(* Over y, c and q : y ≡ x, the type Z(y, c) is a retract of Z(x, cq), with cq the composite *)
Local Notation E := (pair_ctx true M B (var n)).
Lemma retr_along : { cq & (ok_tm E cq (eqv B a (var (S (S n)))) * { b & ok_tm M b (eqv W (subst_tm cq (start M B (var n))) (var (S n))) } * retr E Z (subst_ty Z (at_ (ids n) (var (S (S n))) cq)))%type }.
Proof.
  destruct over_M as [[[[[[tB ta] ty] tc] tW] iP] iM]. assert (wM := wM_). destruct (ext_facts _ _ wM dZ) as [[[wN iN] lN] tN]. cbn [len pair_ctx] in iN, lN.
  assert (fW : fine W = true) by now rewrite fine_eqv.
  destruct (compose_cell true) as [cq [dcq [bq dbq]]]. destruct (compose_cell false) as [cr [dcr [br dbr]]].
  exists cq. split; [split; [exact dcq|now exists bq]|].
  set (cq0 := subst_tm cq (start M B (var n))) in *. set (cr0 := subst_tm cr (start M B (var n))) in *.
  assert (ry : ok_tm M (refl_ B (var n)) (eqv B (var n) (var n))) by now apply refl_fine.
  assert (dcq0 : ok_tm M cq0 W) by (unfold cq0; fit (tm_at _ _ _ _ _ (pair_ok T true M B (var n) wM tB ty) dcq (point_sub cell T true M B (var n) wM tB ty ry))).
  assert (dcr0 : ok_tm M cr0 W) by (unfold cr0; fit (tm_at _ _ _ _ _ (pair_ok T false M B (var n) wM tB ty) dcr (point_sub cell T false M B (var n) wM tB ty ry))).
  assert (eZ : subst_ty Z (at_ (ids n) (var n) (var (S n))) = Z) by (nf; reflexivity).
  assert (R0 : retr M Z (subst_ty Z (at_ (ids n) (var n) cq0))).
  { rewrite <- eZ at 1. apply (snd (move_point M (ids n) (var n) cq0 (var (S n)) bq wM iP ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off))). }
  assert (R1 : retr M Z (subst_ty Z (at_ (ids n) (var n) cr0))).
  { rewrite <- eZ at 1. apply (snd (move_point M (ids n) (var n) cr0 (var (S n)) br wM iP ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off))). }
  destruct R0 as [f0 u0], R1 as [f1 u1].
  assert (df0 : ok_tm (extend M Z) f0 (subst_ty Z (at_ (ids n) (var n) cq0))) by (destruct u0 as (? & ? & (k & _) & _); exact k).
  assert (df1 : ok_tm (extend M Z) f1 (subst_ty Z (at_ (ids n) (var n) cr0))) by (destruct u1 as (? & ? & (k & _) & _); exact k).
  destruct (carry true cq f0 dcq df0) as [F [dF [b1 db1]]]. destruct (carry false cr f1 dcr df1) as [S_ [dS [bS dbS]]].
  (* the operations at any arguments *)
  assert (opS : forall G s x e t y' q, ok_sub G s P -> ok_tm G x (subst_ty B s) -> ok_tm G e (eqv (subst_ty B s) (subst_tm a s) x) -> ok_tm G t (subst_ty Z (at_ s x e)) -> ok_tm G y' (subst_ty B s) ->
    ok_tm G q (eqv (subst_ty B s) y' x) -> ok_tm G (subst_tm S_ (at_ (sub_extend (at_ s x e) t) y' q)) (subst_ty Z (at_ s y' (subst_tm cr (at_ (at_ s x e) y' q))))).
  { intros G s x e t y' q ds dx de dt dy' dq. pose proof (at_ok G s x e ds dx de) as a1.
    assert (tB' : ok_ty (extend M Z) B) by now apply wk_ty. assert (ty' : ok_tm (extend M Z) (var n) B) by now apply wk_tm.
    assert (a2 : ok_sub G (sub_extend (at_ s x e) t) (extend M Z)) by now apply snoc.
    fit (tm_at _ _ _ _ _ (pair_ok T false (extend M Z) B (var n) wN tB' ty') dS (pair_sub T false G (extend M Z) B (var n) _ y' q tB' ty' a2 ltac:(lens; now rewrite !(proj1 unused) by scope)
      ltac:(lens; rewrite !(proj1 unused) by scope; cbn [subst_tm]; rewrite !sub_before, sub_last by num; exact dq))). }
  assert (opF : forall G s y c z x q, ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_tm G z (subst_ty Z (at_ s y c)) -> ok_tm G x (subst_ty B s) ->
    ok_tm G q (eqv (subst_ty B s) y x) -> ok_tm G (subst_tm F (at_ (sub_extend (at_ s y c) z) x q)) (subst_ty Z (at_ s x (subst_tm cq (at_ (at_ s y c) x q))))).
  { intros G s x e t y' q ds dx de dt dy' dq. pose proof (at_ok G s x e ds dx de) as a1.
    assert (tB' : ok_ty (extend M Z) B) by now apply wk_ty. assert (ty' : ok_tm (extend M Z) (var n) B) by now apply wk_tm.
    assert (a2 : ok_sub G (sub_extend (at_ s x e) t) (extend M Z)) by now apply snoc.
    fit (tm_at _ _ _ _ _ (pair_ok T true (extend M Z) B (var n) wN tB' ty') dF (pair_sub T true G (extend M Z) B (var n) _ y' q tB' ty' a2 ltac:(lens; now rewrite !(proj1 unused) by scope)
      ltac:(lens; rewrite !(proj1 unused) by scope; cbn [subst_tm]; rewrite !sub_before, sub_last by num; exact dq))). }
  (* back and forth along q the composite is c again *)
  destruct (pair_facts true M B (var n) wM tB ty) as [[[[[wE iE] vE] cE] tE] uE]. cbn [len pair_ctx] in iE, vE, cE.
  assert (iPE : ok_sub E (ids n) P) by (inversion iE as [|? ? ? ? ? k _]; subst; inversion k; assumption).
  assert (cE' : ok_tm E (var (S n)) W) by (inversion iE as [|? ? ? ? ? _ k2]; subst; unfold towards in k2; fit k2).
  assert (tWE : ok_ty E W) by (pose proof (ty_at _ _ _ _ wM tW iE) as k; now rewrite (proj1 (subst_ids _)) in k).
  assert (dback : ok_tm E (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))) W).
  { pose proof (compose_at false cr dcr E (ids n) (var (S (S n))) cq (var n) (var (S (S (S n)))) iPE) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k. now apply k. }
  assert (J : { j & ok_tm E j (eqv W (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))) (var (S n))) }).
  { assert (w1 : ok_ctx (extend P B)) by now constructor. destruct (ext_facts _ _ wP dB) as [[[_ i1] l1] t1].
    assert (tW1 : ok_ty (extend P B) W) by (apply eqv_ok; auto; now apply wk_tm).
    pose proof (cong_here (extend P B) W W cr0 M cq0 (var (S n)) w1 tW1 fW tW1 fW dcr0 wM ltac:(unfold pair_ctx; now apply wk_sub) dcq0 tc (existT _ _ dbq)) as c1.
    assert (d1 : ok_tm M (subst_tm cr0 (sub_extend (ids (len (extend P B))) cq0)) W) by (apply (tm_at _ _ _ M (sub_extend (ids (len (extend P B))) cq0) wM) in dcr0 as k; [fit k|apply snoc; [unfold pair_ctx; now apply wk_sub|now ids_off]]).
    assert (eq2 : subst_tm cr0 (sub_extend (ids (len (extend P B))) (var (S n))) = cr0) by (cbn [len]; nf; reflexivity). rewrite eq2 in c1.
    destruct (eqv_trans M W _ _ _ wM tW fW d1 dcr0 tc c1 (existT _ _ dbr)) as [j0 dj0].
    destruct (elim true M B (var n) (eqv W (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))) (var (S n))) j0 wM tB fB ty eq_refl) as [j [dj _]].
    - now apply eqv_ok.
    - unfold cr0, cq0 in dj0. fit dj0.
    - now exists j. }
  destruct J as [j dj].
  assert (R2 : retr E (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))))) Z).
  { pose proof (move_point E (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))) (var (S n)) j wE iPE) as k.
    rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k. exact (fst (k uE dback cE' dj)). }
  destruct R2 as [f2 u2]. assert (df2 : ok_tm (extend E (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n))))))))) f2 Z) by (destruct u2 as (? & ? & (k & _) & _); exact k).
  assert (tZb : ok_ty E (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n))))))))) by (apply Z_at; [exact iPE|now ids_off|now ids_off]).
  assert (tZ : ok_ty E Z) by (pose proof (ty_at _ _ _ _ wM dZ iE) as k; now rewrite (proj1 (subst_ids _)) in k).
  assert (tq : ok_ty M (subst_ty Z (at_ (ids n) (var n) cq0))) by (apply Z_at; [exact iP|now ids_off|now ids_off]).
  assert (tr : ok_ty M (subst_ty Z (at_ (ids n) (var n) cr0))) by (apply Z_at; [exact iP|now ids_off|now ids_off]).
  assert (sy : ok_sub M (at_ (ids n) (var n) cq0) M) by (apply at_ok; [exact iP|now ids_off|now ids_off]).
  (* the three operations at refl have one back *)
  assert (v1 := undone_at _ _ _ _ _ _ wM dZ tr wM sy u1).
  assert (sE : ok_sub M (start M B (var n)) E) by exact (point_sub cell T true M B (var n) wM tB ty ry).
  assert (v2 := undone_at _ _ _ _ _ _ wE tZb tZ wM sE u2).
  assert (e1 : subst_ty (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))))) (start M B (var n)) = subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0)).
  { unfold cr0, cq0. nf. reflexivity. }
  assert (e2 : subst_ty Z (start M B (var n)) = Z) by (nf; reflexivity). rewrite e1, e2 in v2.
  assert (ts : ok_ty M (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0))) by exact (ty_at _ _ _ _ wM tr sy).
  assert (v3 := undone_trans M _ _ _ _ _ wM dZ fZ tq ltac:(now rewrite fine_subst) ts u0 v1). assert (v4 := undone_trans M _ _ _ _ _ wM dZ fZ ts ltac:(now rewrite !fine_subst) dZ v3 v2).
  destruct v4 as (g & h & (_ & dg) & dh). clear v1 v2 v3 e1 e2 u0 u1 u2.
  assert (opg : forall G m t, ok_sub G m M -> ok_tm G t (subst_ty Z m) -> ok_tm G (subst_tm g (sub_extend m t)) (subst_ty Z m)).
  { intros G m t dm dt. assert (a1 : ok_sub G (sub_extend m t) (extend M Z)) by now apply snoc. fit (tm_at _ _ _ _ _ wN dg a1). }
  assert (op2 : forall G s y c x q t, ok_sub G (at_ (at_ s y c) x q) E -> ok_sub G s P -> ok_tm G t (subst_ty Z (at_ s y (subst_tm cr (at_ (at_ s x (subst_tm cq (at_ (at_ s y c) x q))) y q)))) ->
    ok_tm G (subst_tm f2 (sub_extend (at_ (at_ s y c) x q) t)) (subst_ty Z (at_ s y c))).
  { intros G s y c x q t de ds dt. destruct (ext_facts _ _ wE tZb) as [[[wX _] _] _].
    assert (a1 : ok_sub G (sub_extend (at_ (at_ s y c) x q) t) (extend E (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n)))))))))).
    { apply snoc; [exact de|]. fit dt. }
    fit (tm_at _ _ _ _ _ wX df2 a1). }
  (* the type over x and q *)
  assert (dZx : ok_ty E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) by (apply Z_at; [exact iPE|now ids_off|now ids_off]).
  destruct (ext_facts _ _ wE tZ) as [[[wEz iEz] lEz] _]. destruct (ext_facts _ _ wE dZx) as [[[wEx iEx] lEx] _]. cbn [len pair_ctx] in iEz, lEz, iEx, lEx.
  exists (subst_tm F (at_ (sub_extend (ids (S (S n))) (var (S (S (S (S n)))))) (var (S (S n))) (var (S (S (S n)))))),
    (subst_tm g (sub_extend (ids (S (S n))) (subst_tm f2 (sub_extend (ids (S (S (S (S n))))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n)))))))))).
  assert (up : forall t A X, ok_ty E X -> ok_tm E t A -> ok_tm (extend E X) t A) by (intros; now apply wk_tm).
  assert (iPz : ok_sub (extend E Z) (ids n) P) by now apply wk_sub_any. assert (iPx : ok_sub (extend E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) (ids n) P) by now apply wk_sub_any.
  assert (iMx : ok_sub (extend E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) (ids (S (S n))) M) by now apply wk_sub_any.
  assert (dF_ : ok_tm (extend E Z) (subst_tm F (at_ (sub_extend (ids (S (S n))) (var (S (S (S (S n)))))) (var (S (S n))) (var (S (S (S n)))))) (subst_ty Z (at_ (ids n) (var (S (S n))) cq))).
  { pose proof (opF (extend E Z) (ids n) (var n) (var (S n)) (var (S (S (S (S n))))) (var (S (S n))) (var (S (S (S n)))) iPz) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k.
    fit (k (up _ _ _ tZ uE) (up _ _ _ tZ cE') lEz (up _ _ _ tZ vE) (up _ _ _ tZ cE)). }
  assert (dS_ : ok_tm (extend E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n))))))
    (subst_ty Z (at_ (ids n) (var n) (subst_tm cr (at_ (at_ (ids n) (var (S (S n))) cq) (var n) (var (S (S (S n))))))))).
  { pose proof (opS _ (ids n) (var (S (S n))) cq (var (S (S (S (S n))))) (var n) (var (S (S (S n)))) iPx) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k.
    exact (k (up _ _ _ dZx vE) (up _ _ _ dZx dcq) lEx (up _ _ _ dZx uE) (up _ _ _ dZx cE)). }
  assert (d2_ : ok_tm (extend E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) (subst_tm f2 (sub_extend (ids (S (S (S (S n))))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n)))))))) Z).
  { pose proof (op2 _ (ids n) (var n) (var (S n)) (var (S (S n))) (var (S (S (S n)))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n)))))) iEx iPx) as k. rewrite eZ in k.
    apply k. fit dS_. }
  assert (dg_ : ok_tm (extend E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) (subst_tm g (sub_extend (ids (S (S n))) (subst_tm f2 (sub_extend (ids (S (S (S (S n))))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n)))))))))) Z).
  { pose proof (opg _ (ids (S (S n))) (subst_tm f2 (sub_extend (ids (S (S (S (S n))))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S n))) cq) (var (S (S (S (S n)))))) (var n) (var (S (S (S n)))))))) iMx) as k.
    rewrite !(proj1 (subst_ids _)) in k. exact (k d2_). }
  assert (opT : forall G s y c x q t, ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_sub G (at_ (at_ s y c) x q) E ->
    ok_tm G t (subst_ty Z (at_ s y (subst_tm cr (at_ (at_ s x (subst_tm cq (at_ (at_ s y c) x q))) y q)))) ->
    ok_tm G (subst_tm g (sub_extend (at_ s y c) (subst_tm f2 (sub_extend (at_ (at_ s y c) x q) t)))) (subst_ty Z (at_ s y c))).
  { intros G s y c x q t ds dy dc de dt. apply opg; [now apply at_ok|now apply op2]. }
  assert (opW : forall G s y c x q t, ok_sub G s P -> ok_tm G y (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) y) -> ok_tm G x (subst_ty B s) -> ok_tm G q (eqv (subst_ty B s) y x) -> ok_sub G (at_ (at_ s y c) x q) E ->
    ok_tm G t (subst_ty Z (at_ s x (subst_tm cq (at_ (at_ s y c) x q)))) ->
    ok_tm G (subst_tm g (sub_extend (at_ s y c) (subst_tm f2 (sub_extend (at_ (at_ s y c) x q) (subst_tm S_ (at_ (sub_extend (at_ s x (subst_tm cq (at_ (at_ s y c) x q))) t) y q)))))) (subst_ty Z (at_ s y c))).
  { intros G s y c x q t ds dy dc dx dq de dt. apply opT; auto. apply opS; auto. now apply (compose_at true). }
  (* the composite at the point *)
  assert (toN : forall t A, ok_tm M t A -> ok_tm (extend M Z) t A) by (intros; now apply wk_tm).
  assert (iPN : ok_sub (extend M Z) (ids n) P) by now apply wk_sub_any. assert (sEN : ok_sub (extend M Z) (start M B (var n)) E) by (apply wk_sub_any; auto; exact sE).
  set (F0 := subst_tm F (start (extend M Z) B (var n))) in *.
  assert (dF0 : ok_tm (extend M Z) F0 (subst_ty Z (at_ (ids n) (var n) cq0))).
  { pose proof (opF (extend M Z) (ids n) (var n) (var (S n)) (var (S (S n))) (var n) (refl_ B (var n)) iPN) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k.
    exact (k (toN _ _ ty) (toN _ _ tc) lN (toN _ _ ty) (toN _ _ ry)). }
  destruct (ext_facts _ _ wM tq) as [[[wMq iMq] lMq] _]. destruct (ext_facts _ _ wM ts) as [[[wMs iMs] lMs] _]. cbn [len pair_ctx] in iMq, lMq, iMs, lMs.
  set (X := subst_tm g (sub_extend (ids (S (S n))) (subst_tm f2 (sub_extend (start M B (var n)) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var n) cq0) (var (S (S n)))) (var n) (refl_ B (var n)))))))).
  assert (dX : ok_tm (extend M (subst_ty Z (at_ (ids n) (var n) cq0))) X Z).
  { pose proof (opW (extend M (subst_ty Z (at_ (ids n) (var n) cq0))) (ids n) (var n) (var (S n)) (var n) (refl_ B (var n)) (var (S (S n)))) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k.
    apply k; try (now apply wk_tm); try (apply wk_sub_any; auto; exact sE). exact lMq. }
  set (Y := subst_tm g (sub_extend (ids (S (S n))) (subst_tm f2 (sub_extend (start M B (var n)) (var (S (S n))))))).
  assert (dY : ok_tm (extend M (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0))) Y Z).
  { pose proof (opT (extend M (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0))) (ids n) (var n) (var (S n)) (var n) (refl_ B (var n)) (var (S (S n)))) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k.
    apply k; try (now apply wk_tm); try (apply wk_sub_any; auto; exact sE). clear - lMs lMq dcq dcr dcq0 dcr0 dZ dB da wP ry fine_subst fine_eqv refl_move fB. unfold cr0, cq0 in *. fit lMs. }
  pose proof (cong_here M _ Z X (extend M Z) F0 f0 wM tq ltac:(now rewrite fine_subst) dZ fZ dX wN iN dF0 df0 (existT _ _ db1)) as c1.
  assert (syN : ok_sub (extend M Z) (sub_extend (at_ (ids n) (var n) cq0) f0) (extend M Z)) by (apply snoc; [now apply wk_sub_any|exact df0]).
  set (T1 := subst_tm S_ (at_ (sub_extend (at_ (ids n) (var n) cq0) f0) (var n) (refl_ B (var n)))).
  set (T2 := subst_tm f1 (sub_extend (at_ (ids n) (var n) cq0) f0)).
  assert (dT2 : ok_tm (extend M Z) T2 (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0))) by (unfold T2; fit (tm_at _ _ _ _ _ wN df1 syN)).
  assert (dT1 : ok_tm (extend M Z) T1 (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0))).
  { pose proof (opS (extend M Z) (ids n) (var n) cq0 f0 (var n) (refl_ B (var n)) iPN) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k.
    pose proof (k (toN _ _ ty) (toN _ _ dcq0) df0 (toN _ _ ty) (toN _ _ ry)) as k2. unfold T1, cr0. fit k2. }
  assert (e12 : { e & ok_tm (extend M Z) e (eqv (subst_ty (subst_ty Z (at_ (ids n) (var n) cr0)) (at_ (ids n) (var n) cq0)) T1 T2) }).
  { unfold T1, T2. give (tm_at _ _ _ _ _ wN dbS syN). unfold cr0. nf. reflexivity. }
  pose proof (cong_here M _ Z Y (extend M Z) T1 T2 wM ts ltac:(now rewrite !fine_subst) dZ fZ dY wN iN dT1 dT2 e12) as c2.
  assert (g1 : subst_tm X (sub_extend (ids (len M)) f0) = subst_tm Y (sub_extend (ids (len M)) T1)) by (unfold X, Y, T1; cbn [len]; nf; reflexivity).
  match type of dh with Typing.ok_tm _ _ _ _ (eqv _ ?t _) => assert (g2 : subst_tm Y (sub_extend (ids (len M)) T2) = t) by (unfold Y, T2; cbn [len]; nf; reflexivity) end.
  rewrite g1 in c1. rewrite g2 in c2.
  assert (opZ : forall f t A, ok_ty M A -> ok_tm (extend M A) f Z -> ok_tm (extend M Z) t A -> ok_tm (extend M Z) (subst_tm f (sub_extend (ids (len M)) t)) Z).
  { intros f t A dA df dt. assert (wA : ok_ctx (extend M A)) by now constructor. assert (i : ok_sub (extend M Z) (sub_extend (ids (len M)) t) (extend M A)) by (apply snoc; [exact iN|now ids_off]).
    fit (tm_at _ _ _ _ _ wA df i). }
  pose proof (opZ X F0 _ tq dX dF0) as x0. pose proof (opZ Y T1 _ ts dY dT1) as x1. pose proof (opZ Y T2 _ ts dY dT2) as x2. rewrite g2 in x2.
  destruct (eqv_trans (extend M Z) Z _ _ _ wN tN fZ x1 x2 lN c2 (existT _ _ dh)) as [e3 de3].
  destruct (eqv_trans (extend M Z) Z _ _ _ wN tN fZ x0 x1 lN c1 (existT _ _ de3)) as [e4 de4].
  (* the same along q *)
  assert (tBN : ok_ty (extend M Z) B) by now apply wk_ty. assert (tyN : ok_tm (extend M Z) (var n) B) by now apply wk_tm.
  destruct (pair_facts true (extend M Z) B (var n) wN tBN tyN) as [[[[[wH iH] vH] cH] tH] uH]. cbn [len pair_ctx] in iH, vH, cH.
  assert (iMH : ok_sub (pair_ctx true (extend M Z) B (var n)) (ids (S (S n))) M) by (inversion iH; assumption).
  assert (lH : ok_tm (pair_ctx true (extend M Z) B (var n)) (var (S (S n))) Z) by (inversion iH as [|? ? ? ? ? _ k]; subst; fit k).
  assert (iPH : ok_sub (pair_ctx true (extend M Z) B (var n)) (ids n) P) by (inversion iMH as [|? ? ? ? ? k _]; subst; inversion k; assumption).
  assert (cM : ok_tm (pair_ctx true (extend M Z) B (var n)) (var (S n)) W) by (inversion iMH as [|? ? ? ? ? _ k]; subst; unfold towards in k; fit k).
  assert (iEH : ok_sub (pair_ctx true (extend M Z) B (var n)) (at_ (ids (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n)))))) E).
  { apply pair_sub; auto; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. }
  set (Hh := eqv Z (subst_tm g (sub_extend (ids (S (S n))) (subst_tm f2 (sub_extend (at_ (ids (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n)))))) (subst_tm S_ (at_ (sub_extend (at_ (ids n) (var (S (S (S n)))) (subst_tm cq (at_ (ids (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n)))))))) F) (var n) (var (S (S (S (S n)))))))))) ) (var (S (S n)))).
  assert (tHh : ok_ty (pair_ctx true (extend M Z) B (var n)) Hh).
  { apply eqv_ok; [exact wH| |exact lH]. pose proof (opW _ (ids n) (var n) (var (S n)) (var (S (S (S n)))) (var (S (S (S (S n))))) F iPH) as k. rewrite !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))), eZ in k.
    exact (k uH cM vH cH iEH dF). }
  destruct (elim true (extend M Z) B (var n) Hh e4 wN tBN fB tyN eq_refl tHh) as [h1 [dh1 _]].
  { unfold Hh. unfold X, F0 in de4. cbn [len] in de4. fit de4. }
  (* NOW *)
  exists (subst_tm h1 (at_ (sub_extend (ids (S (S n))) (var (S (S (S (S n)))))) (var (S (S n))) (var (S (S (S n)))))).
  split; [split; [exact dF_|exact dg_]|].
  assert (into : ok_sub (extend E Z) (at_ (sub_extend (ids (S (S n))) (var (S (S (S (S n)))))) (var (S (S n))) (var (S (S (S n))))) (pair_ctx true (extend M Z) B (var n))).
  { apply pair_sub; auto; [apply snoc; [now apply wk_sub_any|now ids_off]|..]; rewrite !(proj1 unused) by scope; ids_off; auto. cbn [subst_tm]. rewrite sub_before, ids_lookup by num. auto. }
  unfold Hh in dh1. pose proof (tm_at _ _ _ _ _ wH dh1 into) as last_. clear - last_ dh1 dcq dcr dF dS dg df2 dZ. eapply cast_tm; [exact last_|reflexivity|].
  time (cbn [len pair_ctx]; nf). reflexivity.
Qed.

(* The type at c is a retract of the type at a and refl *)
Theorem retr_point : retr M Z (subst_ty Z (start P B a)).
Proof.
  destruct over_M as [[[[[[tB ta] ty] tc] tW] iP] iM]. assert (wM := wM_). destruct retr_along as [cq [[dcq [bq dbq]] R]].
  assert (ra : ok_tm P (refl_ B a) (eqv B a a)) by now apply refl_fine. assert (st : ok_sub P (start P B a) M) by exact (point_sub cell T true P B a wP dB da ra).
  assert (tV : ok_ty P (eqv B a a)) by now apply eqv_ok. assert (fV : fine (eqv B a a) = true) by now rewrite fine_eqv.
  destruct (elim true P B a (eqv B (var n) a) (refl_ B a) wP dB fB da eq_refl ltac:(now apply eqv_ok)) as [q0 [dq0 [r0 dr0]]].
  { fit ra. }
  destruct (pair_facts true M B (var n) wM tB ty) as [[[[[wE iE] vE] cE] tE] uE]. cbn [len pair_ctx] in iE, vE, cE.
  assert (tVM : ok_ty M (eqv B a a)) by now apply eqv_ok. assert (raM : ok_tm M (refl_ B a) (eqv B a a)) by now apply refl_fine.
  assert (iPi : ok_sub P (ids n) P) by now apply ids_sub.
  assert (dq1 : ok_tm P (subst_tm q0 (start P B a)) (eqv B a a)) by (fit (tm_at _ _ _ _ _ wM dq0 st)).
  assert (sq : ok_sub M (at_ (ids (S (S n))) a q0) E) by (apply (pair_sub T true); auto; ids_off; auto).
  assert (dm : ok_tm M (subst_tm cq (at_ (ids (S (S n))) a q0)) (eqv B a a)) by (fit (tm_at _ _ _ _ _ wE dcq sq)).
  (* c with its inverse q0 is joined to refl *)
  assert (m : { m & ok_tm M m (eqv (eqv B a a) (subst_tm cq (at_ (ids (S (S n))) a q0)) (refl_ B a)) }).
  { set (g := subst_tm cq (at_ (start P B a) a (var n))).
    destruct (ext_facts _ _ wP tV) as [[[w1 i1] l1] t1].
    assert (s1 : ok_sub (extend P (eqv B a a)) (at_ (start P B a) a (var n)) E).
    { apply (pair_sub T true); auto; [apply wk_sub_any; auto|..].
      - fit (wk_tm T P (eqv B a a) a B wP da).
      - fit l1. }
    assert (dg : ok_tm (extend P (eqv B a a)) g (eqv B a a)) by (unfold g; fit (tm_at _ _ _ _ _ wE dcq s1)).
    pose proof (cong_here P _ _ g P (subst_tm q0 (start P B a)) (refl_ B a) wP tV fV tV fV dg wP iPi dq1 ra) as c1.
    assert (e1 : { e & ok_tm P e (eqv (eqv B a a) (subst_tm q0 (start P B a)) (refl_ B a)) }) by give dr0. specialize (c1 e1).
    assert (e2 : { e & ok_tm P e (eqv (eqv B a a) (subst_tm g (sub_extend (ids n) (refl_ B a))) (refl_ B a)) }) by (unfold g; give (tm_at _ _ _ _ _ wM dbq st)).
    assert (gs : forall t, ok_tm P t (eqv B a a) -> ok_tm P (subst_tm g (sub_extend (ids n) t)) (eqv B a a)).
    { intros t dt. fit (tm_at _ _ _ P (sub_extend (ids n) t) w1 dg ltac:(apply snoc; [exact iPi|now ids_off])). }
    destruct (eqv_trans P _ _ _ _ wP tV fV (gs _ dq1) (gs _ ra) ra c1 e2) as [m0 dm0].
    destruct (elim true P B a (eqv (eqv B a a) (subst_tm cq (at_ (ids (S (S n))) a q0)) (refl_ B a)) m0 wP dB fB da eq_refl ltac:(now apply eqv_ok)) as [m [dm1 _]].
    - unfold g in dm0. fit dm0.
    - now exists m. }
  destruct m as [m dm1].
  assert (tZ : ok_ty E Z) by (pose proof (ty_at _ _ _ _ wM dZ iE) as k; now rewrite (proj1 (subst_ids _)) in k).
  assert (iPE : ok_sub E (ids n) P) by (inversion iE as [|? ? ? ? ? k _]; subst; inversion k; assumption).
  assert (tZx : ok_ty E (subst_ty Z (at_ (ids n) (var (S (S n))) cq))) by (apply Z_at; [exact iPE|now ids_off|now ids_off]).
  assert (R1 := retr_at _ _ _ _ _ wE tZ tZx wM sq R).
  assert (R2 := fst (move_point M (ids n) a (subst_tm cq (at_ (ids (S (S n))) a q0)) (refl_ B a) m wM iP ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off) ltac:(now ids_off))).
  assert (e1 : subst_ty Z (at_ (ids (S (S n))) a q0) = Z) by (nf; reflexivity).
  assert (e2 : subst_ty (subst_ty Z (at_ (ids n) (var (S (S n))) cq)) (at_ (ids (S (S n))) a q0) = subst_ty Z (at_ (ids n) a (subst_tm cq (at_ (ids (S (S n))) a q0)))) by (nf; reflexivity).
  rewrite e1, e2 in R1. revert R1 R2. apply (retr_trans cell T rows name_refl fine fine_subst refl_fine refl_move); auto; rewrite ?fine_subst; auto; apply Z_at; ids_off; auto.
Qed.
End Point.
End Paths.
