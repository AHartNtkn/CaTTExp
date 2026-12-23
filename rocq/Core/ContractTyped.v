(* The contraction is typed: every state of an elimination (Core/ContractSteps.v)
   is a substitution to Δ, over the variables that are left, with their types
   moved along it ([elim_typed]). So a contraction κ is a substitution from Γ₀ to
   Δ as soon as Γ₀ lists what is left ([kappa_typed]). After
   notes/reviews/contraction-without-display-check-2026-12-23.md §1.

   While contracting, a state s has the context [now s], which has the entry
   x : Δ(x)[s] for every variable x of Δ. Its entries are not in the order of
   dependency. In place of an order there is a rank on the variables, which goes
   up from the variables of a type to the variable that has it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.InductionEvery.
Import ListNotations.

Section Moved.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T). Local Notation ok_all := (ok_all K T).
(* s is typed at the variables xs of G. *)
Definition typed_at (G H : Ctx K) (s : Sub K) (xs : list nat) := forall x A, In x xs -> lookup G x = Some A -> ok_tm H (sub_lookup s x) (subst_ty A s).
Lemma typed_less G H s xs ys : typed_at G H s xs -> incl ys xs -> typed_at G H s ys. Proof. intros h i x A hx. apply h. now apply i. Qed.
(* Substitution needs s typed only at the variables that occur. *)
Fixpoint ty_move G H s A (d : ok_ty G A) {struct d} : typed_at G H s (ty_vars A) -> ok_ty H (subst_ty A s)
with tm_move G H s t A (d : ok_tm G t A) {struct d} : typed_at G H s (tm_vars t) -> ok_tm H (subst_tm t s) (subst_ty A s)
with sub_move G H s r E (d : ok_sub G r E) {struct d} : ctx_in E = true -> typed_at G H s (sub_vars r) -> ok_sub H (compose r s) E.
Proof.
  - destruct d; cbn [subst_ty ty_vars]; intros h.
    + constructor.
    + constructor; [now rewrite has_arrows_subst|apply (ty_move G)|apply (tm_move G)|apply (tm_move G)]; auto; eapply typed_less; try exact h; intros x; rewrite !in_app_iff; tauto.
    + constructor; [now rewrite of_cells_subst|apply (ty_move G)|apply (tm_move G)|apply (tm_move G)]; auto; eapply typed_less; try exact h; intros x; rewrite !in_app_iff; tauto.
    + econstructor; [eassumption|assumption|]. apply (sub_move G); auto. now apply (ctx_scope K T), (type_row_scope K T).
  - destruct d; cbn [subst_tm tm_vars]; intros h.
    + apply h; [now left|assumption].
    + pose proof (proj2 (sub_scope K T _ _ _ o1)) as length. rewrite (proj1 assoc) by (rewrite length; exact (ty_scope K T _ _ o0)).
      constructor; auto. apply (sub_move G); auto. now apply (ctx_scope K T).
    + pose proof (proj2 (sub_scope K T _ _ _ o0)) as length. destruct (row_scope K T r o) as [wf typed].
      rewrite (proj1 assoc) by (rewrite length; exact (ty_scope K T _ _ typed)). econstructor; [eassumption|assumption|]. apply (sub_move G); auto. now apply (ctx_scope K T).
  - destruct d; cbn [compose sub_vars]; intros inside h; [constructor|]. cbn [ctx_in] in inside. apply andb_true_iff in inside as [closed last_in].
    pose proof (proj2 (sub_scope K T _ _ _ d)) as length. constructor; [apply (sub_move G); auto; eapply typed_less; try exact h; intros x; rewrite in_app_iff; tauto|].
    rewrite <- (proj1 assoc) by now rewrite length. apply (tm_move G); auto. eapply typed_less; try exact h. intros x; rewrite in_app_iff; tauto.
Qed.

(* A term that is not a variable has all the variables of its type, *)
Lemma vars_of_image A (r : Sub K) z : ty_in (sub_len r) A = true -> In z (ty_vars (subst_ty A r)) -> In z (sub_vars r).
Proof.
  intros sc h. apply (proj1 vars_through) in h as [i [h1 h2]]. apply (lookup_vars r i); [|exact h2]. pose proof (proj1 (proj1 vars_below _ _) sc) as f. rewrite Forall_forall in f. now apply f.
Qed.
Lemma type_inside G t A : ok_tm G t A -> is_var t = false -> incl (ty_vars A) (tm_vars t).
Proof.
  intros d. destruct d as [| ? ? ? ? ? s ? ? ? ? wd ty args|? ? ? r s ? all args]; [discriminate|..]; intros _ z h; cbn [tm_vars].
  - refine (vars_of_image _ s z _ h). rewrite (proj2 (sub_scope K T _ _ _ args)). exact (ty_scope K T _ _ ty).
  - refine (vars_of_image _ s z _ h). rewrite (proj2 (sub_scope K T _ _ _ args)). exact (ty_scope K T _ _ (snd (row_scope K T r all))).
Qed.
(* and with a variable all the variables of the variable's type. *)
Definition closed (G : Ctx K) (xs : list nat) := forall x B, In x xs -> lookup G x = Some B -> incl (ty_vars B) xs.
Lemma closed_app G xs ys : closed G xs -> closed G ys -> closed G (xs ++ ys).
Proof. intros h k x B hx at_ z hz. apply in_app_iff in hx as [hx|hx]; apply in_app_iff; [left; now apply (h x B hx at_)|right; now apply (k x B hx at_)]. Qed.
(* A term together with its type is closed. *)
Lemma closed_term G t A : ok_tm G t A -> closed G (ty_vars A) -> (is_var t = false -> closed G (tm_vars t)) -> closed G (ty_vars A ++ tm_vars t).
Proof.
  intros d cA ct. destruct (is_var t) eqn:v; [|now apply closed_app; [|apply ct]]. destruct t as [x| |]; try discriminate. inversion d; subst.
  intros y B hy at_ z hz. apply in_app_iff. left. apply in_app_iff in hy as [hy|[<-|[]]]; [exact (cA y B hy at_ z hz)|]. congruence.
Qed.
Fixpoint ty_closed G A (d : ok_ty G A) {struct d} : closed G (ty_vars A)
with tm_closed G t A (d : ok_tm G t A) {struct d} : is_var t = false -> closed G (tm_vars t)
with sub_closed G r E (d : ok_sub G r E) {struct d} : ctx_in E = true -> closed G (sub_vars r).
Proof.
  - destruct d as [G|G A t u hh d1 d2 d3|G A t u hh d1 d2 d3|G k ix r s hh al sb]; cbn [ty_vars].
    + intros x B [].
    + pose proof (closed_term G t A d2 (ty_closed G A d1) (tm_closed G t A d2)) as h1. pose proof (closed_term G u A d3 (ty_closed G A d1) (tm_closed G u A d3)) as h2.
      intros x B hx at_ z hz. pose proof (h1 x B) as h1'. pose proof (h2 x B) as h2'. specialize (closed_app G _ _ h1 h2 x B). rewrite !in_app_iff in *. intros f. specialize (f ltac:(tauto) at_ z hz). rewrite !in_app_iff in f. tauto.
    + pose proof (closed_term G t A d2 (ty_closed G A d1) (tm_closed G t A d2)) as h1. pose proof (closed_term G u A d3 (ty_closed G A d1) (tm_closed G u A d3)) as h2.
      intros x B hx at_ z hz. pose proof (h1 x B) as h1'. pose proof (h2 x B) as h2'. specialize (closed_app G _ _ h1 h2 x B). rewrite !in_app_iff in *. intros f. specialize (f ltac:(tauto) at_ z hz). rewrite !in_app_iff in f. tauto.
    + apply (sub_closed G s _ sb). now apply (ctx_scope K T), (type_row_scope K T).
  - destruct d as [G i A h|G E A t u s h1 h2 h3 h4 wE tE sb|G k ix r s hh al sb]; cbn [tm_vars]; intros v; [discriminate|..].
    + apply (sub_closed G s E sb). now apply (ctx_scope K T).
    + apply (sub_closed G s _ sb). now apply (ctx_scope K T), (row_scope K T r).
  - destruct d as [G|G s D t A d o]; cbn [sub_vars]; intros inside; [intros x B []|]. cbn [ctx_in] in inside. apply andb_true_iff in inside as [cl last_in].
    pose proof (sub_closed G s D d cl) as h. pose proof (proj2 (sub_scope K T _ _ _ d)) as length. destruct (is_var t) eqn:v; [|now apply closed_app; [|apply (tm_closed G t _ o)]].
    destruct t as [y| |]; try discriminate. inversion o; subst. intros x B hx at_ z hz. apply in_app_iff. left. apply in_app_iff in hx as [hx|[<-|[]]]; [exact (h x B hx at_ z hz)|].
    apply (vars_of_image A s z); [now rewrite length|congruence].
Qed.
End Moved.

Section States.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Context (D : Ctx K) (wD : ok_ctx D).
Local Notation n := (len D).
Local Notation iD := (ctx_scope K T D wD).
Local Notation eliminates := (eliminates cell D).
Local Notation step_ := (step refl_ n).
Implicit Types (s : Sub K) (x y z c : nat).
Definition now_ s : Ctx K := context (map (fun x => subst_ty (entry D x) s) (seq 0 n)).
Lemma context_lookup (As : list (Ty K)) x : lookup (context As) x = nth_error As x.
Proof.
  induction As as [|A As IH] using rev_ind; [now destruct x|]. rewrite context_snoc. cbn [lookup]. rewrite context_len. destruct (Nat.eqb_spec x (length As)) as [->|ne].
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite IH. destruct (Nat.lt_ge_cases x (length As)); [now rewrite nth_error_app1|]. rewrite !(proj2 (nth_error_None _ _)); [reflexivity|rewrite length_app; cbn; lia|lia].
Qed.
Lemma now_at s x : x < n -> lookup (now_ s) x = Some (subst_ty (entry D x) s).
Proof. intros lx. unfold now_. rewrite context_lookup, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec x n); [reflexivity|lia]. Qed.
Lemma now_some s x A : lookup (now_ s) x = Some A -> x < n /\ A = subst_ty (entry D x) s.
Proof.
  intros h. assert (lx : x < n) by (apply lookup_below in h; unfold now_ in h; now rewrite context_len, length_map, length_seq in h). split; [exact lx|]. rewrite now_at in h by exact lx. congruence.
Qed.
Lemma entry_at x : x < n -> lookup D x = Some (entry D x).
Proof.
  unfold entry. generalize D. intros G. induction G as [|G IH A]; cbn [len lookup]; [lia|]. intros lx. destruct (Nat.eqb_spec x (len G)); [reflexivity|]. apply IH. lia.
Qed.
Lemma entry_scope x : x < n -> forall z, In z (ty_vars (entry D x)) -> z < x.
Proof. intros lx. apply Forall_forall, (proj1 vars_below), (lookup_in D x _ iD (entry_at x lx)). Qed.
Definition ranked s := { r : nat -> nat | forall x z, x < n -> In z (ty_vars (subst_ty (entry D x) s)) -> r z < r x }.
Definition typed s := (ok_sub (now_ s) s D * ranked s)%type.

Lemma typed_start : typed (ids n).
Proof.
  split.
  - apply ids_into; [|exact wD]. intros i A h. pose proof (lookup_below _ _ _ h) as li. rewrite now_at by exact li. rewrite (proj1 (subst_ids n)). unfold entry. now rewrite h.
  - exists (fun x => x). intros x z lx. rewrite (proj1 (subst_ids n)). now apply entry_scope.
Qed.
Lemma refl_here G A a : of_cells A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a).
Proof. intros cells d da. exact (refl_typed_at cell T G A a cells (refl_any cell T rows name_refl G A cells d) d da). Qed.
Lemma typed_step s hs c B a b p q y : eliminates s hs -> typed s -> lookup D c = Some (eqv B a b) -> { p = a /\ q = b } + { p = b /\ q = a } -> sub_lookup s c = var c -> subst_tm p s = var y -> y <> c ->
  ~ In y (tm_vars (subst_tm q s)) -> ~ In c (tm_vars (subst_tm q s)) -> ~ In c (ty_vars (subst_ty B s)) -> typed (compose s (step_ y c (subst_ty B s) (subst_tm q s))).
Proof.
  intros e [ds [r up]] at_ ends kc py yc yu cu cB. set (u := subst_tm q s) in *. set (B' := subst_ty B s) in *. set (f := step_ y c B' u). set (G := now_ s) in *.
  destruct (elim_scope cell D iD s hs e) as [L [sv _]]. pose proof (lookup_below _ _ _ at_) as lc.
  assert (dc : ok_ty D (eqv B a b)) by (apply (typed_type K T D (var c)); [exact wD|now constructor]). inversion dc as [| |? ? ? ? cells dB da db|]; subst.
  assert (dp : ok_tm D p B * ok_tm D q B) by (destruct ends as [[-> ->]|[-> ->]]; now split). destruct dp as [dp dq].
  assert (dB' : ok_ty G B') by exact (ty_subst K T _ _ _ ds iD _ dB). assert (du : ok_tm G u B') by exact (tm_subst K T _ _ _ ds iD _ _ dq).
  assert (dy : ok_tm G (var y) B') by (rewrite <- py; exact (tm_subst K T _ _ _ ds iD _ _ dp)). assert (aty : lookup G y = Some B') by now inversion dy.
  destruct (now_some _ _ _ aty) as [ly ey]. assert (yB : ~ In y (ty_vars B')) by (intros h; rewrite ey in h; specialize (up y y ly h); lia).
  assert (atc : lookup G c = Some (eqv B' (subst_tm a s) (subst_tm b s))) by (unfold G; rewrite now_at by exact lc; unfold entry; now rewrite at_).
  (* the variables of u and of its type, which do not have y or c *)
  set (V := ty_vars B' ++ tm_vars u). assert (cV : closed G V) by (apply (closed_term T G u B' du); [exact (ty_closed T G B' dB')|exact (tm_closed T G u B' du)]).
  assert (nV : ~ In y V /\ ~ In c V) by (unfold V; rewrite !in_app_iff; tauto). destruct nV as [yV cV'].
  assert (f_at : forall i, i < n -> sub_lookup f i = if Nat.eqb i c then refl_ (subst_ty B' (set_var n y u)) u else if Nat.eqb i y then u else var i) by (intros i li; unfold f; now rewrite step_at).
  assert (fB : subst_ty B' f = B') by (apply (proj1 fixes); intros i hi; pose proof (ty_scope K T _ _ dB') as sc; rewrite f_at; [destruct (Nat.eqb_spec i c) as [->|]; [contradiction|]; destruct (Nat.eqb_spec i y) as [->|]; [contradiction|reflexivity]|]; unfold G, now_ in sc; rewrite context_len, length_map, length_seq in sc; pose proof (proj1 (proj1 vars_below _ _) sc) as g; rewrite Forall_forall in g; now apply g).
  assert (lu : forall i, In i (tm_vars u) -> i < n) by (pose proof (tm_scope K T _ _ _ du) as sc; unfold G, now_ in sc; rewrite context_len, length_map, length_seq in sc; pose proof (proj1 (proj1 (proj2 vars_below) _ _) sc) as g; now rewrite Forall_forall in g).
  assert (fu : subst_tm u f = u) by (apply (proj1 (proj2 fixes)); intros i hi; rewrite f_at by exact (lu i hi); destruct (Nat.eqb_spec i c) as [->|]; [contradiction|]; destruct (Nat.eqb_spec i y) as [->|]; [contradiction|reflexivity]).
  assert (next_at : forall x, x < n -> lookup (now_ (compose s f)) x = Some (subst_ty (subst_ty (entry D x) s) f)).
  { intros x lx. rewrite now_at by exact lx. rewrite (proj1 assoc); [reflexivity|]. rewrite L. exact (lookup_scope D x _ iD (entry_at x lx)). }
  assert (old : forall x A, x <> y -> x <> c -> lookup G x = Some A -> ok_tm (now_ (compose s f)) (sub_lookup f x) (subst_ty A f)).
  { intros x A n1 n2 h. apply now_some in h as [lx ->]. rewrite f_at by exact lx. destruct (Nat.eqb_spec x c); [contradiction|]. destruct (Nat.eqb_spec x y); [contradiction|]. constructor. now apply next_at. }
  assert (du' : ok_tm (now_ (compose s f)) u B') by (rewrite <- fu, <- fB; apply (tm_move T G _ f u B' du); intros x A hx; apply old; intros ->; [apply yu|apply cu]; exact hx).
  assert (dB'' : ok_ty (now_ (compose s f)) B') by (rewrite <- fB; apply (ty_move T G _ f B' dB'); intros x A hx; apply old; intros ->; [apply yB|apply cB]; exact hx).
  split.
  - apply (sub_move T G _ f s D ds iD). intros x A hx h. destruct (Nat.eq_dec x y) as [->|n1]; [|destruct (Nat.eq_dec x c) as [->|n2]; [|now apply old]].
    + rewrite aty in h. injection h as <-. rewrite fB. rewrite f_at by exact ly. destruct (Nat.eqb_spec y c); [contradiction|]. now rewrite Nat.eqb_refl.
    + rewrite atc in h. injection h as <-. cbn [subst_ty]. rewrite fB. rewrite f_at by exact lc. rewrite Nat.eqb_refl.
      assert (eB : subst_ty B' (set_var n y u) = B') by (transitivity (subst_ty B' f); [|exact fB]; symmetry; apply (step_ty cell D); [exact ly|pose proof (ty_scope K T _ _ dB') as sc; unfold G, now_ in sc; now rewrite context_len, length_map, length_seq in sc|exact cB]). rewrite eB.
      assert (ends' : subst_tm (subst_tm a s) f = u /\ subst_tm (subst_tm b s) f = u).
      { assert (fy : subst_tm (var y) f = u) by (cbn [subst_tm]; rewrite f_at by exact ly; destruct (Nat.eqb_spec y c); [contradiction|]; now rewrite Nat.eqb_refl). destruct ends as [[-> ->]|[-> ->]]; [rewrite py|rewrite py]; split; first [exact fy|exact fu]. }
      destruct ends' as [-> ->]. apply refl_here; [unfold B'; now rewrite of_cells_subst|exact dB''|exact du'].
  - set (M := S (list_max (map r V))). assert (below : forall z, In z V -> r z < M) by (intros z hz; unfold M; apply Nat.lt_succ_r; pose proof (proj1 (list_max_le (map r V) (list_max (map r V))) (le_n _)) as g; rewrite Forall_forall in g; apply g; now apply in_map).
    exists (fun x => if is_in x V then r x else M + r x). intros x z lx hz. rewrite <- (proj1 assoc) in hz by (rewrite L; exact (lookup_scope D x _ iD (entry_at x lx))).
    apply (proj1 vars_through) in hz as [w [hw hz]]. pose proof (up x w lx hw) as less.
    assert (lw : w < n) by (apply (proj1 vars_through) in hw as [i [h1 h2]]; apply (sv i w); [pose proof (entry_scope x lx i h1); lia|exact h2]).
    assert (inV : forall v, is_in v V = true <-> In v V) by (intros v; apply is_in_ok).
    assert (stay : In x V -> In w V) by (intros hx; exact (cV x _ hx (now_at s x lx) w hw)).
    rewrite f_at in hz by exact lw. destruct (Nat.eqb_spec w c) as [->|n1]; [|destruct (Nat.eqb_spec w y) as [->|n2]].
    + assert (zV : In z V) by (unfold V; apply refl_vars in hz; rewrite in_app_iff in hz |- *; destruct hz as [hz|hz]; [left|now right]; rewrite <- (step_ty cell D y c B' u) in hz; [now rewrite <- fB|exact ly|pose proof (ty_scope K T _ _ dB') as sc; unfold G, now_ in sc; now rewrite context_len, length_map, length_seq in sc|exact cB]).
      assert (xV : is_in x V = false) by (destruct (is_in x V) eqn:i; [apply inV, stay in i; contradiction|reflexivity]). rewrite xV, (proj2 (inV z) zV). pose proof (below z zV). lia.
    + assert (zV : In z V) by (unfold V; apply in_app_iff; now right).
      assert (xV : is_in x V = false) by (destruct (is_in x V) eqn:i; [apply inV, stay in i; contradiction|reflexivity]). rewrite xV, (proj2 (inV z) zV). pose proof (below z zV). lia.
    + destruct hz as [<-|[]]. destruct (is_in x V) eqn:i; [apply inV, stay, inV in i; now rewrite i|]. destruct (is_in w V) eqn:j; [apply inV, below in j; lia|lia].
Qed.
(* The computation, with its derivation *)
Lemma take_typed chosen s hs c s' : eliminates s hs -> typed s -> to_go chosen D s c = true -> take refl_ chosen D s c = Some s' -> typed s'.
Proof.
  intros e d g t. apply to_go_ok in g as (_ & k & _). unfold take in t. destruct (subst_ty (entry D c) s) as [|B a b|B a b|] eqn:h; try discriminate. destruct (gone_end chosen a b) as [[y u]|] eqn:ge; [|discriminate].
  destruct (_ || _) eqn:o; [discriminate|]. apply orb_false_iff in o as [o1 o2]. injection t as <-.
  unfold entry in h. destruct (lookup D c) as [[|B0 a0 b0|B0 a0 b0|]|] eqn:at_; try discriminate. cbn [subst_ty] in h. injection h as <- <- <-.
  assert (no : forall z l, is_in z l = false -> ~ In z l) by (intros z l f i; apply is_in_ok in i; congruence).
  apply no in o1, o2. cbn [ty_vars] in o2. rewrite !in_app_iff in o2.
  assert (ends : { subst_tm a0 s = var y /\ subst_tm b0 s = u } + { subst_tm b0 s = var y /\ subst_tm a0 s = u }).
  { revert ge. destruct (subst_tm a0 s) as [i| |], (subst_tm b0 s) as [j| |]; cbn [gone_end]; try discriminate; try (intros [= <- <-]; auto). destruct (if Bool.eqb _ _ then _ else _); intros [= <- <-]; auto. }
  destruct ends as [[e1 <-]|[e1 <-]].
  - apply (typed_step s hs c B0 a0 b0 a0 b0 y); auto. intros ->. apply o2. rewrite e1. right. left. now left.
  - apply (typed_step s hs c B0 a0 b0 b0 a0 y); auto. intros ->. apply o2. rewrite e1. right. right. now left.
Qed.
Lemma reduce_typed chosen fuel : forall s hs s', eliminates s hs -> typed s -> reduce refl_ chosen fuel D s = Some s' -> typed s'.
Proof.
  induction fuel as [|fuel IH]; intros s hs s' e d; cbn [reduce]; pose proof (next_ok chosen D s) as nx; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-]; exact d).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. destruct nx as [_ [g _]]. apply (IH s1 (c :: hs)); [|exact (take_typed chosen s hs c s1 e d g t)].
  eapply take_step; [exact e| |exact t]. apply to_go_ok in g as (_ & k & _). now apply is_left_ok.
Qed.
(* Every elimination, in any order *)
Theorem elim_typed s hs : eliminates s hs -> inhabited (typed s).
Proof.
  intros e. induction e as [|s hs c B a b p q y e [IH] at_ ends kc py yc yu cu cB]; [constructor; exact typed_start|].
  destruct ends as [h|h]; constructor; apply (typed_step s hs c B a b p q y); auto.
Qed.

(* κ, for the variables that are left listed as xs *)
Theorem left_typed s xs : (exists hs, eliminates s hs) -> typed s -> (forall x, In x xs <-> x < n /\ is_left s x = true) -> NoDup xs ->
  let k := compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 n))) in ok_sub (context (map (fun x => subst_ty (entry D x) k) xs)) k D.
Proof.
  intros e [ds _] all nd k. assert (sc : sub_len s = n /\ forall i x, i < n -> In x (tm_vars (sub_lookup s i)) -> x < n /\ kept_by s x) by (destruct e as [hs e]; destruct (elim_scope cell D iD s hs e) as [L [sv _]]; now split). destruct sc as [L sv]. apply (sub_move T (now_ s) _ _ s D ds iD). intros x A hx h. apply now_some in h as [lx ->].
  assert (hx' : In x xs).
  { apply all. split; [exact lx|]. apply is_left_ok. assert (some : exists i, i < n /\ In x (tm_vars (sub_lookup s i))); [|destruct some as [i [li hi]]; exact (proj2 (sv i x li hi))].
    clear -hx L. rewrite <- L. clear L. induction s as [|s' IH t]; [destruct hx|]. cbn [sub_vars sub_len] in *. apply in_app_iff in hx as [hx|hx].
    - destruct (IH hx) as [i [li hi]]. exists i. split; [lia|]. now rewrite snoc_old.
    - exists (sub_len s'). split; [lia|]. now rewrite snoc_last. }
  rewrite lookup_list by exact lx. constructor. rewrite context_lookup, nth_error_map. destruct (In_nth _ _ 0 hx') as [m [lm em]]. rewrite <- em, index_nth by assumption.
  rewrite (nth_error_nth' _ 0 lm). cbn [option_map]. f_equal. unfold k. rewrite (proj1 assoc); [reflexivity|]. rewrite L. rewrite em. exact (lookup_scope D x _ iD (entry_at x lx)).
Qed.
Theorem kappa_typed chosen G k l : contraction cell chosen D = Some (G, k, l) -> ok_sub G k D.
Proof.
  unfold contraction, contract. destruct (reduce refl_ chosen n D (ids n)) as [s|] eqn:r; [|discriminate]. intros [= <- <- _].
  assert (e : exists hs, eliminates s hs) by (destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r) as (hs & e & _); now exists hs).
  pose proof (reduce_typed chosen n _ _ _ (starts cell D) typed_start r) as d.
  assert (all : forall x, In x (left_over D s) <-> x < n /\ is_left s x = true) by (intros x; unfold left_over; rewrite filter_In, in_seq; split; intros [h1 h2]; (split; [lia|exact h2])).
  assert (nd : NoDup (left_over D s)) by apply NoDup_filter, seq_NoDup.
  exact (left_typed s (left_over D s) e d all nd).
Qed.
End States.
