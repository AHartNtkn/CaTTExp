(* Later entries after a contraction, from the row (con) alone. The context is Θ, y : B,
   c : a ≡ y, followed by any entries, whose types may name y and c; (con) itself contracts
   y and c only when they are last. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractPoint Core.ContractInduction.
Import ListNotations.

(* Moving substitutions to the leaves *)
Section Scopes.
Context {K : Type} (T : table K).
Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Lemma scope_ty Q A m : ok_ty Q A -> len Q <= m -> ty_in m A = true.
Proof. intros d l. exact (proj1 (in_more _ _ l) _ (ty_scope K T _ _ d)). Qed.
Lemma scope_tm Q t A m : ok_tm Q t A -> len Q <= m -> tm_in m t = true.
Proof. intros d l. exact (proj1 (proj2 (in_more _ _ l)) _ (tm_scope K T _ _ _ d)). Qed.
Lemma scope_sub Q s D m : ok_sub Q s D -> len Q <= m -> sub_in m s = true.
Proof. intros d l. exact (proj2 (proj2 (in_more _ _ l)) _ (proj1 (sub_scope K T _ _ _ d))). Qed.
Lemma comp_len (r s : Sub K) : sub_len (compose r s) = sub_len r.
Proof. induction r; cbn; congruence. Qed.
Lemma cast_tm G t t' X Y : ok_tm G t X -> t = t' -> X = Y -> ok_tm G t' Y. Proof. now intros d <- <-. Qed.
End Scopes.
Ltac ids_off := rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))).
Ltac lens := repeat match goal with h : Typing.ok_sub _ _ _ ?s _ |- _ => match goal with e : sub_len s = _ |- _ => fail 1 | _ => pose proof (sub_length _ _ _ _ h) end end.
Ltac num := repeat (cbn [len sub_len pair_ctx]; first [rewrite ids_len | rewrite comp_len | match goal with e : sub_len ?s = _ |- context [sub_len ?s] => rewrite e end]); cbn [len sub_len pair_ctx]; lia.
Ltac scope := cbn [ty_in tm_in sub_in]; repeat (apply andb_true_iff; split); first
  [ assumption
  | match goal with d : Typing.ok_ty _ _ _ ?A |- ty_in _ ?A = true => refine (scope_ty _ _ _ _ d _); num end
  | match goal with d : Typing.ok_tm _ _ _ ?t _ |- tm_in _ ?t = true => refine (scope_tm _ _ _ _ _ d _); num end
  | match goal with d : Typing.ok_sub _ _ _ ?s _ |- sub_in _ ?s = true => refine (scope_sub _ _ _ _ _ d _); num end
  | apply ids_in; num | apply Nat.ltb_lt; num | reflexivity ].
(* [mv] moves a substitution inside refl *)
Ltac subst_nf mv := lens; unfold Contract.start; repeat first [ progress cbn [compose subst_ty subst_tm] | progress ids_off
  | rewrite (proj2 (proj2 (subst_ids _))) | rewrite ids_lookup
  | match goal with
    | |- context [sub_extend (@ids ?k ?n) (var ?n)] => change (sub_extend (@ids k n) (var n)) with (@ids k (S n))
    | |- context [sub_lookup (sub_extend ?s ?t) ?i] => first [rewrite (sub_last s t i) by num | rewrite (sub_before s t i) by num]
    | |- context [subst_tm (Contract.refl_ _ ?A ?a) ?s] => mv A a s
    | |- context [subst_ty (subst_ty ?A ?r) ?s] => rewrite (proj1 assoc A r s) by scope
    | |- context [subst_tm (subst_tm ?A ?r) ?s] => rewrite (proj1 (proj2 assoc) A r s) by scope
    | |- context [compose (compose ?A ?r) ?s] => rewrite (proj2 (proj2 assoc) A r s) by scope
    | |- context [compose (ids ?n) (sub_extend ?s ?t)] => rewrite (ids_past n s t) by num
    | |- context [compose (ids ?n) ?s] => rewrite (ids_through n s) by num
    | |- context [subst_ty ?A (sub_extend ?s ?t)] => rewrite (proj1 unused A s t) by scope
    | |- context [subst_tm ?A (sub_extend ?s ?t)] => rewrite (proj1 (proj2 unused) A s t) by scope
    | |- context [compose ?A (sub_extend ?s ?t)] => rewrite (proj2 (proj2 unused) A s t) by scope end ].

Ltac fit_by mv H := eapply cast_tm; [exact H|subst_nf mv; try reflexivity|subst_nf mv; try reflexivity].
Ltac give_by mv H := eexists; eapply cast_tm; [exact H|reflexivity|subst_nf mv; try reflexivity].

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

Lemma tm_at Q t A G s : ok_ctx Q -> ok_tm Q t A -> ok_sub G s Q -> ok_tm G (subst_tm t s) (subst_ty A s).
Proof. intros w d a. exact (tm_subst K T _ _ _ a (ctx_scope K T _ w) _ _ d). Qed.
Lemma ty_at Q A G s : ok_ctx Q -> ok_ty Q A -> ok_sub G s Q -> ok_ty G (subst_ty A s).
Proof. intros w d a. exact (ty_subst K T _ _ _ a (ctx_scope K T _ w) _ d). Qed.
Lemma snoc G s Q t A : ok_sub G s Q -> ok_tm G t (subst_ty A s) -> ok_sub G (sub_extend s t) (extend Q A).
Proof. now constructor. Qed.
Lemma ids_sub Q : ok_ctx Q -> ok_sub Q (ids (len Q)) Q. Proof. now apply ids_into. Qed.

Ltac isfine := rewrite ?fine_eqv, ?fine_subst, ?fine_eqv; assumption.
Ltac mv A a s := let h := fresh in eassert (h : ok_ty _ A) by eassumption; rewrite (refl_move _ A a s h) by isfine; clear h.
Ltac nf := subst_nf mv. Ltac fit H := fit_by mv H. Ltac give H := give_by mv H.

(* (con) with its comparison: from p at the point, a term over the pair *)
Lemma elim d Q W u C p : ok_ctx Q -> ok_ty Q W -> fine W = true -> ok_tm Q u W -> is_star C = false -> ok_ty (pair_ctx d Q W u) C -> ok_tm Q p (subst_ty C (start Q W u)) ->
  { t & (ok_tm (pair_ctx d Q W u) t C * { b & ok_tm Q b (eqv (subst_ty C (start Q W u)) (subst_tm t (start Q W u)) p) })%type }.
Proof.
  intros w dW fW du sC dC dp. assert (r := refl_fine Q W u w dW fW du). assert (wp := pair_ok T d Q W u w dW du). set (n := len Q). set (C0 := subst_ty C (start Q W u)) in *.
  assert (dC0 : ok_ty Q C0) by exact (point_ty_ok cell T d Q W u w dW du r C dC). assert (st := point_sub cell T d Q W u w dW du r).
  assert (dpp : ok_tm (pair_ctx d Q W u) p C0) by (unfold pair_ctx in *; inversion wp; subst; apply wk_tm; [assumption|]; now apply wk_tm).
  exists (con cell false (pair_ctx d Q W u) C (sub_extend (ids (S (S n))) p)). split.
  - replace C with (subst_ty C (sub_extend (ids (S (S n))) p)) at 2 by (rewrite (proj1 unused) by (rewrite ids_len; exact (scope_ty T _ C _ dC (le_n _))); apply subst_ids).
    apply (con_ok cell T rows name_refl); auto. apply snoc; [exact (ids_sub _ wp)|]. change (point_ty cell Q W u C) with C0. now ids_off.
  - exists (con cell true (pair_ctx d Q W u) C (sub_extend (ids n) p)).
    assert (a : ok_sub Q (sub_extend (ids n) p) (extend Q C0)) by (apply snoc; [exact (ids_sub _ w)|now ids_off]).
    pose proof (con_beta_ok cell T rows name_refl d Q W u w dW du r C sC dC Q _ a) as k. change (point_ty cell Q W u C) with C0 in k.
    match type of k with Typing.ok_tm _ _ _ _ ?X => match goal with |- Typing.ok_tm _ _ _ _ ?Y => replace Y with X; [exact k|] end end.
    unfold con. cbn [subst_ty subst_tm]. unfold Contract.start in *. f_equal; unfold n; nf; reflexivity.
Qed.
(* [H] up to moving substitutions *)
Lemma pair_facts d Q W u : ok_ctx Q -> ok_ty Q W -> ok_tm Q u W -> let D := pair_ctx d Q W u in
  ok_ctx D * ok_sub D (ids (len Q)) Q * ok_tm D (var (len Q)) W * ok_tm D (var (S (len Q))) (if d then eqv W u (var (len Q)) else eqv W (var (len Q)) u) * ok_ty D W * ok_tm D u W.
Proof.
  intros w dW du D. assert (wD : ok_ctx D) by now apply pair_ok. assert (w1 : ok_ctx (extend Q W)) by now constructor.
  assert (m : forall t A, ok_tm (extend Q W) t A -> ok_tm D t A) by (intros; unfold D, pair_ctx; now apply wk_tm).
  repeat split; auto.
  - unfold D, pair_ctx. apply wk_sub_any; auto. now apply wk_sub.
  - apply m, last_ok.
  - unfold D, pair_ctx, towards. destruct d; exact (last_ok T (extend Q W) _).
  - unfold D, pair_ctx. apply wk_ty; auto. now apply wk_ty.
  - apply m. now apply wk_tm.
Qed.
Lemma ext_facts Q Z : ok_ctx Q -> ok_ty Q Z -> let D := extend Q Z in ok_ctx D * ok_sub D (ids (len Q)) Q * ok_tm D (var (len Q)) Z * ok_ty D Z.
Proof. intros w dZ D. repeat split; [now constructor|now apply wk_sub|apply last_ok|now apply wk_ty]. Qed.
Lemma eqv_sym Q W x y : ok_ctx Q -> ok_ty Q W -> fine W = true -> ok_tm Q x W -> ok_tm Q y W -> { e & ok_tm Q e (eqv W x y) } -> { e & ok_tm Q e (eqv W y x) }.
Proof.
  intros w dW fW dx dy [e de]. destruct (pair_facts true Q W x w dW dx) as [[[[[wD i] v] c] dW'] dx'].
  destruct (elim true Q W x (eqv W (var (len Q)) x) (refl_ W x) w dW fW dx eq_refl) as [t [dt _]].
  - now apply eqv_ok.
  - fit (refl_fine Q W x w dW fW dx).
  - give (tm_at _ _ _ Q (sub_extend (sub_extend (ids (len Q)) y) e) wD dt (pair_sub T true Q Q W x _ y e dW dx (ids_sub Q w) ltac:(now ids_off) ltac:(now ids_off))).
Qed.
Lemma eqv_trans Q W x y z : ok_ctx Q -> ok_ty Q W -> fine W = true -> ok_tm Q x W -> ok_tm Q y W -> ok_tm Q z W -> { e & ok_tm Q e (eqv W x y) } -> { e & ok_tm Q e (eqv W y z) } -> { e & ok_tm Q e (eqv W x z) }.
Proof.
  intros w dW fW dx dy dz [e1 d1] [e2 d2]. destruct (pair_facts true Q W y w dW dy) as [[[[[wD i] v] c] dW'] dy'].
  destruct (elim true Q W y (eqv W x (var (len Q))) e1 w dW fW dy eq_refl) as [t [dt _]].
  - apply eqv_ok; auto. fit (tm_at _ _ _ _ _ w dx i).
  - fit d1.
  - give (tm_at _ _ _ Q (sub_extend (sub_extend (ids (len Q)) z) e2) wD dt (pair_sub T true Q Q W y _ z e2 dW dy (ids_sub Q w) ltac:(now ids_off) ltac:(now ids_off))).
Qed.
(* An operation takes joined arguments to joined values *)
Lemma cong Q Z1 Z2 f : ok_ctx Q -> ok_ty Q Z1 -> fine Z1 = true -> ok_ty Q Z2 -> fine Z2 = true -> ok_tm (extend Q Z1) f Z2 ->
  forall G s u u', ok_ctx G -> ok_sub G s Q -> ok_tm G u (subst_ty Z1 s) -> ok_tm G u' (subst_ty Z1 s) -> { e & ok_tm G e (eqv (subst_ty Z1 s) u u') } ->
  { k & ok_tm G k (eqv (subst_ty Z2 s) (subst_tm f (sub_extend s u)) (subst_tm f (sub_extend s u'))) }.
Proof.
  intros w d1 f1 d2 f2 df G s u u' wG ds du du' [e de]. assert (wZ : ok_ctx (extend Q Z1)) by now constructor.
  assert (e1 : ok_ty G (subst_ty Z1 s)) by exact (ty_at _ _ _ _ w d1 ds). assert (e2 : ok_ty G (subst_ty Z2 s)) by exact (ty_at _ _ _ _ w d2 ds).
  assert (g1 : fine (subst_ty Z1 s) = true) by now rewrite fine_subst.
  destruct (pair_facts true G (subst_ty Z1 s) u wG e1 du) as [[[[[wD i] v] c] dW'] du0].
  assert (ds' : ok_sub (pair_ctx true G (subst_ty Z1 s) u) s Q) by (pose proof (sub_subst K T _ _ _ i (ctx_scope K T _ wG) _ _ ds (ctx_scope K T _ w)) as k; now rewrite (proj2 (proj2 (subst_ids _))) in k).
  assert (at_ : forall D x, ok_sub D s Q -> ok_tm D x (subst_ty Z1 s) -> ok_tm D (subst_tm f (sub_extend s x)) (subst_ty Z2 s)).
  { intros D x a dx. fit (tm_at _ _ _ _ _ wZ df (snoc _ _ _ _ _ a dx)). }
  destruct (elim true G (subst_ty Z1 s) u (eqv (subst_ty Z2 s) (subst_tm f (sub_extend s u)) (subst_tm f (sub_extend s (var (len G))))) (refl_ (subst_ty Z2 s) (subst_tm f (sub_extend s u))) wG e1 g1 du eq_refl) as [t [dt _]].
  - apply eqv_ok; auto.
  - fit (refl_fine G _ _ wG e2 ltac:(now rewrite fine_subst) (at_ G u ds du)).
  - give (tm_at _ _ _ G (sub_extend (sub_extend (ids (len G)) u') e) wD dt (pair_sub T true G G _ u _ u' e e1 du (ids_sub G wG) ltac:(now ids_off) ltac:(now ids_off))).
Qed.
Lemma cong_here Q Z1 Z2 f D u u' : ok_ctx Q -> ok_ty Q Z1 -> fine Z1 = true -> ok_ty Q Z2 -> fine Z2 = true -> ok_tm (extend Q Z1) f Z2 ->
  ok_ctx D -> ok_sub D (ids (len Q)) Q -> ok_tm D u Z1 -> ok_tm D u' Z1 -> { e & ok_tm D e (eqv Z1 u u') } ->
  { k & ok_tm D k (eqv Z2 (subst_tm f (sub_extend (ids (len Q)) u)) (subst_tm f (sub_extend (ids (len Q)) u'))) }.
Proof. intros w d1 f1 d2 f2 df wD i. pose proof (cong Q Z1 Z2 f w d1 f1 d2 f2 df D (ids (len Q)) u u' wD i) as k. rewrite !(proj1 (subst_ids _)) in k. exact k. Qed.

(* f : Z1 → Z2 over Q has an operation back, b, with b(f(z)) ≡ z: Z1 is a retract of Z2 *)
Definition undone (Q : Ctx K) (Z1 Z2 : Ty K) (f : Tm K) : Type := { b : Tm K & { h : Tm K &
  (ok_tm (extend Q Z1) f Z2 * ok_tm (extend Q Z2) b Z1 * ok_tm (extend Q Z1) h (eqv Z1 (subst_tm b (sub_extend (ids (len Q)) f)) (var (len Q))))%type }}.
Definition retr (Q : Ctx K) (Z1 Z2 : Ty K) : Type := { f : Tm K & undone Q Z1 Z2 f }.
Lemma undone_at Q Z1 Z2 f G s : ok_ctx Q -> ok_ty Q Z1 -> ok_ty Q Z2 -> ok_ctx G -> ok_sub G s Q -> undone Q Z1 Z2 f -> undone G (subst_ty Z1 s) (subst_ty Z2 s) (subst_tm f (sub_extend s (var (len G)))).
Proof.
  intros w d1 d2 wG ds (b & h & (df & db) & dh).
  assert (e1 : ok_ty G (subst_ty Z1 s)) by exact (ty_at _ _ _ _ w d1 ds). assert (e2 : ok_ty G (subst_ty Z2 s)) by exact (ty_at _ _ _ _ w d2 ds).
  destruct (ext_facts _ _ w d1) as [[[w1 _] _] _]. destruct (ext_facts _ _ w d2) as [[[w2 _] _] _].
  destruct (ext_facts _ _ wG e1) as [[[v1 _] l1] _]. destruct (ext_facts _ _ wG e2) as [[[v2 _] l2] _].
  assert (i1 : ok_sub (extend G (subst_ty Z1 s)) (sub_extend s (var (len G))) (extend Q Z1)) by (apply snoc; [now apply wk_sub_any|exact l1]).
  assert (i2 : ok_sub (extend G (subst_ty Z2 s)) (sub_extend s (var (len G))) (extend Q Z2)) by (apply snoc; [now apply wk_sub_any|exact l2]).
  pose proof (tm_at _ _ _ _ _ w1 df i1) as df'. pose proof (tm_at _ _ _ _ _ w2 db i2) as db'. pose proof (tm_at _ _ _ _ _ w1 dh i1) as dh'.
  exists (subst_tm b (sub_extend s (var (len G)))), (subst_tm h (sub_extend s (var (len G)))). repeat split.
  - fit df'.
  - fit db'.
  - fit dh'.
Qed.
Lemma undone_trans Q Z1 Z2 Z3 f g : ok_ctx Q -> ok_ty Q Z1 -> fine Z1 = true -> ok_ty Q Z2 -> fine Z2 = true -> ok_ty Q Z3 -> undone Q Z1 Z2 f -> undone Q Z2 Z3 g ->
  undone Q Z1 Z3 (subst_tm g (sub_extend (ids (len Q)) f)).
Proof.
  intros w d1 f1 d2 f2 d3 (b & h & (df & db) & dh) (c & k & (dg & dc) & dk).
  destruct (ext_facts _ _ w d1) as [[[w1 i1] l1] t1]. destruct (ext_facts _ _ w d2) as [[[w2 i2] l2] t2]. destruct (ext_facts _ _ w d3) as [[[w3 i3] l3] t3].
  set (n := len Q) in *.
  assert (a1 : ok_sub (extend Q Z1) (sub_extend (ids n) f) (extend Q Z2)) by (apply snoc; [exact i1|now ids_off]).
  assert (dg' : ok_tm (extend Q Z1) (subst_tm g (sub_extend (ids n) f)) Z3) by (unfold n in *; fit (tm_at _ _ _ _ _ w2 dg a1)).
  assert (a3 : ok_sub (extend Q Z3) (sub_extend (ids n) c) (extend Q Z2)) by (apply snoc; [exact i3|now ids_off]).
  assert (db' : ok_tm (extend Q Z3) (subst_tm b (sub_extend (ids n) c)) Z1) by (unfold n in *; fit (tm_at _ _ _ _ _ w2 db a3)).
  assert (a4 : ok_sub (extend Q Z1) (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f))) (extend Q Z3)) by (apply snoc; [exact i1|now ids_off]).
  assert (dc' : ok_tm (extend Q Z1) (subst_tm c (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f)))) Z2) by (unfold n in *; fit (tm_at _ _ _ _ _ w3 dc a4)).
  exists (subst_tm b (sub_extend (ids n) c)).
  assert (step : { e & ok_tm (extend Q Z1) e (eqv Z2 (subst_tm c (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f)))) f) }) by (unfold n in *; give (tm_at _ _ _ _ _ w2 dk a1)).
  assert (moved : { e & ok_tm (extend Q Z1) e (eqv Z1 (subst_tm b (sub_extend (ids n) (subst_tm c (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f)))))) (subst_tm b (sub_extend (ids n) f))) }).
  { unfold n in *. now apply (cong_here Q Z2 Z1). }
  assert (db1 : ok_tm (extend Q Z1) (subst_tm b (sub_extend (ids n) f)) Z1) by (unfold n in *; fit (tm_at _ _ _ _ _ w2 db a1)).
  assert (a5 : ok_sub (extend Q Z1) (sub_extend (ids n) (subst_tm c (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f))))) (extend Q Z2)) by (apply snoc; [exact i1|now ids_off]).
  assert (db2 : ok_tm (extend Q Z1) (subst_tm b (sub_extend (ids n) (subst_tm c (sub_extend (ids n) (subst_tm g (sub_extend (ids n) f)))))) Z1) by (unfold n in *; fit (tm_at _ _ _ _ _ w2 db a5)).
  destruct (eqv_trans _ _ _ _ _ w1 t1 f1 db2 db1 l1 moved (existT _ _ dh)) as [e de].
  exists e. repeat split; auto. unfold n in *. fit de.
Qed.

Lemma retr_at Q Z1 Z2 G s : ok_ctx Q -> ok_ty Q Z1 -> ok_ty Q Z2 -> ok_ctx G -> ok_sub G s Q -> retr Q Z1 Z2 -> retr G (subst_ty Z1 s) (subst_ty Z2 s).
Proof. intros w d1 d2 wG ds [f u]. exact (existT _ _ (undone_at _ _ _ _ _ _ w d1 d2 wG ds u)). Qed.
Lemma retr_trans Q Z1 Z2 Z3 : ok_ctx Q -> ok_ty Q Z1 -> fine Z1 = true -> ok_ty Q Z2 -> fine Z2 = true -> ok_ty Q Z3 -> retr Q Z1 Z2 -> retr Q Z2 Z3 -> retr Q Z1 Z3.
Proof. intros w d1 f1 d2 f2 d3 [f u] [g v]. exact (existT _ _ (undone_trans _ _ _ _ _ _ w d1 f1 d2 f2 d3 u v)). Qed.

(* Along c : u ≡ y the types C(u) and C(y) are retracts of each other; [d] is the direction of c *)
Lemma retr_path d Q W u C : ok_ctx Q -> ok_ty Q W -> fine W = true -> ok_tm Q u W -> is_star C = false -> ok_ty (extend Q W) C -> fine C = true ->
  retr (pair_ctx d Q W u) (subst_ty C (sub_extend (ids (len Q)) u)) C.
Proof.
  intros w dW fW du sC dC fC. set (C0 := subst_ty C (sub_extend (ids (len Q)) u)).
  destruct (ext_facts _ _ w dW) as [[[w1 i1] l1] t1]. destruct (pair_facts d Q W u w dW du) as [[[[[wD iD] vD] cD] tD] uD].
  assert (into : forall G s x, ok_sub G s Q -> ok_tm G x (subst_ty W s) -> ok_sub G (sub_extend s x) (extend Q W)) by (intros; now apply snoc).
  assert (d0 : ok_ty Q C0) by (apply (ty_at _ _ _ _ w1 dC); apply into; [exact (ids_sub Q w)|now ids_off]).
  assert (f0 : fine C0 = true) by (unfold C0; now rewrite fine_subst). assert (s0 : is_star C0 = false) by (unfold C0; now destruct C).
  (* forward *)
  destruct (ext_facts _ _ w d0) as [[[wz iz] lz] tz].
  assert (dWz : ok_ty (extend Q C0) W) by now apply wk_ty. assert (duz : ok_tm (extend Q C0) u W) by now apply wk_tm.
  destruct (pair_facts d (extend Q C0) W u wz dWz duz) as [[[[[wDz iDz] vDz] cDz] tDz] uDz]. cbn [len] in iDz, vDz, cDz.
  assert (iQ : ok_sub (pair_ctx d (extend Q C0) W u) (ids (len Q)) Q) by (inversion iDz; assumption).
  assert (lDz : ok_tm (pair_ctx d (extend Q C0) W u) (var (len Q)) C0) by (inversion iDz as [|? ? ? ? ? _ k]; subst; now rewrite (proj1 (subst_ids _)) in k).
  assert (dCf : ok_ty (pair_ctx d (extend Q C0) W u) (subst_ty C (sub_extend (ids (len Q)) (var (S (len Q)))))) by (apply (ty_at _ _ _ _ w1 dC); apply into; [exact iQ|now ids_off]).
  destruct (elim d (extend Q C0) W u (subst_ty C (sub_extend (ids (len Q)) (var (S (len Q))))) (var (len Q)) wz dWz fW duz ltac:(now destruct C) dCf) as [f1 [df1 bf1]].
  { fit lz. }
  (* backward *)
  destruct (ext_facts _ _ w1 dC) as [[[wy iy] ly] ty]. cbn [len] in iy, ly.
  assert (dWy : ok_ty (extend (extend Q W) C) W) by now apply wk_ty. assert (dyy : ok_tm (extend (extend Q W) C) (var (len Q)) W) by now apply wk_tm.
  destruct (pair_facts (negb d) (extend (extend Q W) C) W (var (len Q)) wy dWy dyy) as [[[[[wDy iDy] vDy] cDy] tDy] uDy]. cbn [len] in iDy, vDy, cDy.
  assert (iQy : ok_sub (pair_ctx (negb d) (extend (extend Q W) C) W (var (len Q))) (ids (len Q)) Q) by (inversion iDy as [|? ? ? ? ? k _]; subst; inversion k; assumption).
  assert (dCb : ok_ty (pair_ctx (negb d) (extend (extend Q W) C) W (var (len Q))) (subst_ty C (sub_extend (ids (len Q)) (var (S (S (len Q))))))) by (apply (ty_at _ _ _ _ w1 dC); apply into; [exact iQy|now ids_off]).
  destruct (elim (negb d) (extend (extend Q W) C) W (var (len Q)) (subst_ty C (sub_extend (ids (len Q)) (var (S (S (len Q)))))) (var (S (len Q))) wy dWy fW dyy ltac:(now destruct C) dCb) as [b1 [db1 bb1]].
  { fit ly. }
  (* the operation back at any arguments *)
  assert (back : forall G s y z v c, ok_sub G s Q -> ok_tm G y (subst_ty W s) -> ok_tm G z (subst_ty C (sub_extend s y)) -> ok_tm G v (subst_ty W s) ->
    ok_tm G c (if d then eqv (subst_ty W s) v y else eqv (subst_ty W s) y v) -> ok_tm G (subst_tm b1 (sub_extend (sub_extend (sub_extend (sub_extend s y) z) v) c)) (subst_ty C (sub_extend s v))).
  { intros G s y z v c ds dy dz dv dc. assert (a : ok_sub G (sub_extend (sub_extend s y) z) (extend (extend Q W) C)) by (apply snoc; [now apply into|exact dz]).
    fit (tm_at _ _ _ _ _ wDy db1 (pair_sub T (negb d) G _ W _ _ v c dWy dyy a ltac:(lens; now rewrite !(proj1 unused) by scope) ltac:(lens; rewrite !(proj1 unused) by scope; cbn [subst_tm]; rewrite sub_before, sub_last by num; now destruct d))). }
  assert (fwd : forall G s z y c, ok_sub G s Q -> ok_tm G z (subst_ty C0 s) -> ok_tm G y (subst_ty W s) ->
    ok_tm G c (if d then eqv (subst_ty W s) (subst_tm u s) y else eqv (subst_ty W s) y (subst_tm u s)) -> ok_tm G (subst_tm f1 (sub_extend (sub_extend (sub_extend s z) y) c)) (subst_ty C (sub_extend s y))).
  { intros G s z y c ds dz dy dc. assert (a : ok_sub G (sub_extend s z) (extend Q C0)) by (now apply snoc).
    fit (tm_at _ _ _ _ _ wDz df1 (pair_sub T d G _ W _ _ y c dWz duz a ltac:(lens; now rewrite !(proj1 unused) by scope) ltac:(lens; rewrite !(proj1 unused), !(proj1 (proj2 unused)) by scope; exact dc))). }
  assert (refu : ok_tm Q (refl_ W u) (eqv W u u)) by now apply refl_fine.
  assert (eC : subst_ty C (sub_extend (ids (len Q)) (var (len Q))) = C) by (nf; reflexivity).
  assert (r1 : ok_sub (extend Q C0) (sub_extend (sub_extend (ids (len Q)) u) (var (len Q))) (extend (extend Q W) C)) by (apply snoc; [apply into; [exact iz|now ids_off]|exact lz]).
  (* back after forward, at the point *)
  set (g := subst_tm b1 (sub_extend (sub_extend (sub_extend (sub_extend (ids (len Q)) u) (var (len Q))) u) (refl_ W u))).
  assert (dg : ok_tm (extend Q C0) g C0).
  { apply (back (extend Q C0) (ids (len Q))); try exact iz; ids_off; auto. destruct d; now apply wk_tm. }
  assert (bz : ok_tm (extend Q C0) (subst_tm f1 (start (extend Q C0) W u)) C0).
  { fit (tm_at _ _ _ _ _ wDz df1 (point_sub cell T d (extend Q C0) W u wz dWz duz ltac:(now apply refl_fine))). }
  assert (sA : { e & ok_tm (extend Q C0) e (eqv C0 (subst_tm g (sub_extend (ids (len Q)) (subst_tm f1 (start (extend Q C0) W u)))) (subst_tm g (sub_extend (ids (len Q)) (var (len Q))))) }).
  { apply (cong_here Q C0 C0); auto. destruct bf1 as [e de]. exists e. fit de. }
  assert (sB : { e & ok_tm (extend Q C0) e (eqv C0 (subst_tm g (sub_extend (ids (len Q)) (var (len Q)))) (var (len Q))) }).
  { destruct bb1 as [e de]. give (tm_at _ _ _ _ _ wy de r1). }
  assert (d1 : ok_tm (extend Q C0) (subst_tm g (sub_extend (ids (len Q)) (subst_tm f1 (start (extend Q C0) W u)))) C0) by (fit (tm_at _ _ _ _ _ wz dg (snoc _ _ _ _ _ iz (eq_rect_r (fun X => ok_tm _ _ X) bz (proj1 (subst_ids _) C0))))).
  assert (d2 : ok_tm (extend Q C0) (subst_tm g (sub_extend (ids (len Q)) (var (len Q)))) C0) by (fit dg).
  pose proof (eqv_trans _ _ _ _ _ wz tz f0 d1 d2 lz sA sB) as [h0 dh0].
  (* back after forward *)
  assert (df : ok_tm (extend (pair_ctx d Q W u) C0) (subst_tm f1 (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (S (S (len Q))))) (var (len Q))) (var (S (len Q))))) C).
  { destruct (ext_facts _ _ wD (ty_at _ _ _ _ w d0 iD)) as [[[wE iE] lE] _]. rewrite (proj1 (subst_ids _)) in wE, iE, lE. cbn [len pair_ctx] in iE, lE.
    rewrite <- eC. apply (fwd _ (ids (len Q))); ids_off; [now apply wk_sub_any|exact lE|now apply wk_tm|]. destruct d; now apply wk_tm. }
  destruct (ext_facts _ _ wD tD) as [_ _]. assert (tC : ok_ty (pair_ctx d Q W u) C) by (unfold pair_ctx in *; inversion wD; subst; now apply wk_ty).
  destruct (ext_facts _ _ wD tC) as [[[wF iF] lF] _]. cbn [len pair_ctx] in iF, lF.
  assert (db : ok_tm (extend (pair_ctx d Q W u) C) (subst_tm b1 (sub_extend (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (len Q))) (var (S (S (len Q))))) u) (var (S (len Q))))) C0).
  { apply (back _ (ids (len Q))); ids_off; [now apply wk_sub_any|now apply wk_tm|now rewrite eC|now apply wk_tm|]. destruct d; now apply wk_tm. }
  set (Hty := eqv C0 (subst_tm b1 (sub_extend (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (S (len Q)))) f1) u) (var (S (S (len Q)))))) (var (len Q))).
  assert (tH : ok_ty (pair_ctx d (extend Q C0) W u) Hty).
  { apply eqv_ok; [exact wDz| |exact lDz]. apply (back _ (ids (len Q))); ids_off; auto. }
  destruct (elim d (extend Q C0) W u Hty h0 wz dWz fW duz eq_refl tH) as [h1 [dh1 _]].
  { unfold Hty. unfold g in dh0. fit dh0. }
  exists (subst_tm f1 (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (S (S (len Q))))) (var (len Q))) (var (S (len Q))))),
    (subst_tm b1 (sub_extend (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (len Q))) (var (S (S (len Q))))) u) (var (S (len Q))))),
    (subst_tm h1 (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (S (S (len Q))))) (var (len Q))) (var (S (len Q))))).
  split; [split; [exact df|exact db]|].
  destruct (ext_facts _ _ wD (ty_at _ _ _ _ w d0 iD)) as [[[wE iE] lE] _]. rewrite (proj1 (subst_ids _)) in wE, iE, lE. cbn [len pair_ctx] in iE, lE.
  assert (a : ok_sub (extend (pair_ctx d Q W u) C0) (sub_extend (sub_extend (sub_extend (ids (len Q)) (var (S (S (len Q))))) (var (len Q))) (var (S (len Q)))) (pair_ctx d (extend Q C0) W u)).
  { apply pair_sub; auto; [apply snoc; [now apply wk_sub_any|now ids_off]|..].
    - rewrite (proj1 unused) by scope. ids_off. now apply wk_tm.
    - rewrite !(proj1 unused), !(proj1 (proj2 unused)) by scope. ids_off. destruct d; now apply wk_tm. }
  unfold Hty in dh1. fit (tm_at _ _ _ _ _ wDz dh1 a).
Qed.
End Paths.
