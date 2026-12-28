(* The order of a pasting context, computed from its entries in any order.

   PasteRigid.v shows that the entries of a pasting context determine their
   order. This file computes it: [pasting_order G] lists the variables of G in
   the order of the pasting context that G is a reordering of, if there is one
   (`pasting_order_found`). It is the parser read as a search. Start at the
   entry that is neither an arrow nor a target. From a cell x, take the arrow
   f : x → y that is not a target itself, and go on from f. If there is none, go
   to the target of x. For entries that no order makes a pasting context the
   list means nothing, and whoever uses it checks the reordered context. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting PastingCheck PasteRigid.
Import ListNotations.

Section Order.
Context {K : Type}.
Implicit Types (F G H : Ctx K) (A B : Ty K).

Definition edge G p : option (nat * nat) := match lookup G p with Some (arr _ (var s) (var t)) => Some (s, t) | _ => None end.
Definition is_target G t : bool := existsb (fun p => match edge G p with Some (_, t') => Nat.eqb t t' | None => false end) (seq 0 (len G)).
Definition step G x f : bool := match edge G f with Some (s, _) => Nat.eqb s x && negb (is_target G f) | None => false end.
Definition next G x : option nat := find (step G x) (seq 0 (len G)).
Fixpoint walk G (m x : nat) : list nat := match m with 0 => [] | S m => match next G x with
  | Some f => match edge G f with Some (_, y) => y :: f :: walk G m f | None => [] end
  | None => match edge G x with Some (_, y) => walk G m y | None => [] end end end.
Definition starts G p : bool := match edge G p with None => negb (is_target G p) | Some _ => false end.
Definition pasting_order G : list nat := match find (starts G) (seq 0 (len G)) with Some x => x :: walk G (len G) x | None => [] end.

Lemma edge_ends G p s t : edge G p = Some (s, t) <-> ends G p s t.
Proof.
  unfold edge, ends. split.
  - destruct (lookup G p) as [[|B a b]|]; try discriminate. destruct a, b; try discriminate. intros [= <- <-]. eauto.
  - intros [B ->]. reflexivity.
Qed.
Lemma is_target_spec G t : is_target G t = true <-> exists p s, edge G p = Some (s, t).
Proof.
  unfold is_target. rewrite existsb_exists. split.
  - intros [p [_ h]]. destruct (edge G p) as [[s t']|] eqn:e; [|discriminate]. apply Nat.eqb_eq in h as <-. eauto.
  - intros [p [s e]]. exists p. rewrite e, Nat.eqb_refl. split; [|reflexivity]. apply in_seq. apply edge_ends in e as [B e]. apply lookup_below in e. lia.
Qed.
Lemma step_spec G x f : step G x f = true <-> (exists y, edge G f = Some (x, y)) /\ is_target G f = false.
Proof.
  unfold step. destruct (edge G f) as [[s y]|]; [|split; [discriminate|intros [[? [=]] _]]].
  rewrite andb_true_iff, Nat.eqb_eq, negb_true_iff. split; [intros [-> h]; eauto|intros [[y' [= -> _]] h]; auto].
Qed.
Lemma find_only {T} (P : T -> bool) l a : In a l -> P a = true -> (forall b, In b l -> P b = true -> b = a) -> find P l = Some a.
Proof.
  intros i p only. destruct (find P l) as [b|] eqn:e; [apply find_some in e as [ib pb]; f_equal; auto|]. eapply find_none in e; [|exact i]. congruence.
Qed.
Lemma find_nothing {T} (P : T -> bool) l : (forall b, In b l -> P b = true -> False) -> find P l = None.
Proof. intros no. destruct (find P l) as [b|] eqn:e; [|reflexivity]. apply find_some in e as [ib pb]. destruct (no b ib pb). Qed.

(* H lists the entries of the pasting context F: position p of F is at f p. *)
Section Reordered.
Context (F H : Ctx K) (f : nat -> nat).
Hypotheses (pF : builds (extend empty star) 0 star F) (same_len : len F = len H).
Hypothesis inj : forall p q, p < len F -> q < len F -> f p = f q -> p = q.
Hypothesis into : forall p, p < len F -> f p < len H.
Hypothesis onto : forall q, q < len H -> exists p, p < len F /\ f p = q.
Hypothesis there : forall p, p < len F -> edge H (f p) = option_map (fun e => (f (fst e), f (snd e))) (edge F p).

Lemma start_held : held (extend empty star) 0 (star (K := K)).
Proof. intros z B r. inversion r. reflexivity. Qed.
Lemma edge_below p s t : edge F p = Some (s, t) -> p < len F.
Proof. intros e. apply edge_ends in e as [B e]. now apply lookup_below in e. Qed.
Definition scoped G := forall p C s t, lookup G p = Some (arr C (var s) t) -> s < p /\ (forall t', t = var t' -> t' < p).
Lemma scoped_attached G z B : scoped G -> lookup G z = Some B -> scoped (attached G z B).
Proof.
  intros sc ez p C s t e. pose proof (lookup_below _ _ _ e) as lp. cbn in lp. pose proof (lookup_below _ _ _ ez) as lz.
  destruct (Nat.eq_dec p (S (len G))) as [->|]; [rewrite attached_f in e; injection e as _ <- <-; split; [lia|intros t' [= <-]; lia]|].
  destruct (Nat.eq_dec p (len G)) as [->|]; [rewrite attached_y in e; injection e as ->; apply sc in ez as [l1 l2]; split; [lia|intros t' et; apply l2 in et; lia]|].
  rewrite attached_old in e by lia. now apply sc in e.
Qed.
Lemma scoped_start : scoped (extend empty (star (K := K))).
Proof. intros p C s t e. cbn in e. destruct (Nat.eqb p 0); discriminate. Qed.
Lemma scoped_builds G x A F' : builds G x A F' -> held G x A -> scoped G -> scoped F'.
Proof. induction 1 as [|G x A z B F' r b IH]; intros h sc; [exact sc|]. apply IH; [now apply (held_attached _ x A)|]. apply scoped_attached; [exact sc|exact (h _ _ r)]. Qed.
Lemma targets_odd p s t : edge F p = Some (s, t) -> Nat.odd t = true.
Proof.
  intros e. apply edge_ends in e as [B e]. refine (builds_odd _ _ _ _ pF start_held eq_refl _ _ _ _ _ e).
  intros q C s' t' h. cbn in h. destruct (Nat.eqb q 0); discriminate.
Qed.
Lemma odd_len : Nat.odd (len F) = true.
Proof. destruct (builds_len _ _ _ _ pF) as [k ->]. cbn [len]. replace (1 + (k + k)) with (1 + 2 * k) by lia. now rewrite Nat.odd_add_mul_2. Qed.
Lemma odd_target p : p < len F -> Nat.odd p = true -> is_target F p = true.
Proof.
  intros lt o. pose proof odd_len as oF. apply Nat.odd_spec in o as [a ea], oF as [c ec].
  destruct (later_source _ _ _ _ pF start_held a) as [s [B [e _]]]; [cbn; lia|]. cbn [len] in e.
  apply is_target_spec. exists (1 + S (a + a)), s. apply edge_ends. exists B. rewrite e. do 3 f_equal. lia.
Qed.
Lemma edge_cells p s t : edge F p = Some (s, t) -> s < len F /\ t < len F.
Proof.
  intros e. pose proof (edge_below _ _ _ e) as lp. apply edge_ends in e as [B e]. destruct (scoped_builds _ _ _ _ pF start_held scoped_start _ _ _ _ e) as [l1 l2]. specialize (l2 t eq_refl). lia.
Qed.
Lemma edge_source p s t : edge F p = Some (s, t) -> s < len F. Proof. intros e. now apply edge_cells in e. Qed.
Lemma edge_target p s t : edge F p = Some (s, t) -> t < len F. Proof. intros e. now apply edge_cells in e. Qed.
Lemma target_there p : p < len F -> is_target H (f p) = is_target F p.
Proof.
  intros lt. apply eq_true_iff_eq. rewrite !is_target_spec. split.
  - intros [q [s e]]. assert (lq : q < len H) by (apply edge_ends in e as [B e]; now apply lookup_below in e).
    destruct (onto q lq) as [q' [lq' <-]]. rewrite there in e by exact lq'. destruct (edge F q') as [[s' t']|] eqn:e'; [|discriminate]. injection e as _ e.
    exists q', s'. rewrite e'. do 2 f_equal. apply inj; auto. now apply edge_target in e'.
  - intros [q [s e]]. exists (f q), (f s). now rewrite there, e by (now apply edge_below in e).
Qed.
Lemma step_there x p : x < len F -> p < len F -> step H (f x) (f p) = step F x p.
Proof.
  intros lx lp. unfold step. rewrite there, target_there by assumption. destruct (edge F p) as [[s t]|] eqn:e; [|reflexivity]. cbn [option_map fst snd]. f_equal.
  apply eq_true_iff_eq. rewrite !Nat.eqb_eq. split; [|now intros ->]. apply inj; [|exact lx]. now apply edge_source in e.
Qed.
Lemma next_some x p : x < len F -> p < len F -> step F x p = true -> (forall q, q < len F -> step F x q = true -> q = p) -> next H (f x) = Some (f p).
Proof.
  intros lx lp h only. assert (lf : f p < len H) by (now apply into). apply find_only; [apply in_seq; lia|now rewrite step_there|].
  intros q iq. apply in_seq in iq. destruct (onto q ltac:(lia)) as [q' [lq <-]]. rewrite step_there by assumption. intros s. f_equal. auto.
Qed.
Lemma next_none x : x < len F -> (forall q, q < len F -> step F x q = true -> False) -> next H (f x) = None.
Proof.
  intros lx no. apply find_nothing. intros q iq. apply in_seq in iq. destruct (onto q ltac:(lia)) as [q' [lq <-]]. rewrite step_there by assumption. eauto.
Qed.

(* At a state of the parser no arrow of the second kind starts from a cell of the state yet. *)
Definition fresh G x A := forall z B p C t, reaches x A z B -> lookup G p = Some (arr C (var z) t) -> Nat.odd p = true.
Lemma fresh_attached G x A z B : scoped G -> held G x A -> reaches x A z B -> Nat.odd (len G) = true -> fresh G x A -> fresh (attached G z B) (S (len G)) (arr B (var z) (var (len G))).
Proof.
  intros sc h r o fr w C p D t r' e. pose proof (lookup_below _ _ _ e) as lp. cbn in lp. pose proof (h _ _ r) as ez. pose proof (lookup_below _ _ _ ez) as lz.
  assert (cases : p = S (len G) /\ w = z \/ p = len G \/ p < len G /\ lookup G p = Some (arr D (var w) t)).
  { destruct (Nat.eq_dec p (S (len G))) as [->|]; [rewrite attached_f in e; injection e as _ e _; auto|]. destruct (Nat.eq_dec p (len G)); [auto|].
    right. right. rewrite attached_old in e by lia. split; [lia|exact e]. }
  destruct cases as [[_ ->]|[->|[lt e']]]; [|exact o|].
  - destruct (new_state _ _ _ _ _ r') as [[-> _]|[[-> _]|[r'' d]]]; [lia..|].
    assert (e' : lookup G z = Some C) by (apply h; eapply reaches_trans; eassumption). rewrite ez in e'. injection e' as ->. lia.
  - destruct (new_state _ _ _ _ _ r') as [[-> _]|[[-> _]|[r'' d]]]; [apply sc in e'; lia..|]. eapply fr; [eapply reaches_trans; eassumption|exact e'].
Qed.

(* Where the parser attaches at z, the arrow S (len G) is the only one to take from z, and the cells above z have none. *)
Section Step.
Context (G : Ctx K) (x : nat) (A : Ty K) (z : nat) (B : Ty K).
Hypotheses (r : reaches x A z B) (h : held G x A) (o : Nat.odd (len G) = true) (fr : fresh G x A)
  (b : builds (attached G z B) (S (len G)) (arr B (var z) (var (len G))) F).
Lemma taken x' A' q : reaches x A x' A' -> dim K B <= dim K A' -> step F x' q = true -> q < len F -> q = S (len G) /\ x' = z.
Proof.
  intros r' d s lq. apply step_spec in s as [[y e] no]. pose proof (h _ _ r') as ex. pose proof (lookup_below _ _ _ ex) as lx.
  assert (ev : Nat.odd q = false) by (destruct (Nat.odd q) eqn:oq; [rewrite odd_target in no by assumption; discriminate|reflexivity]).
  apply edge_ends in e as [C e]. destruct (Nat.lt_ge_cases q (len G)) as [lt|ge].
  - rewrite (builds_keeps _ _ _ _ b), attached_old in e by (cbn; lia). rewrite (fr _ _ _ _ _ r' e) in ev. discriminate.
  - destruct (Nat.eq_dec q (S (len G))) as [->|]; [|exfalso].
    + rewrite (builds_keeps _ _ _ _ b), attached_f in e by (cbn; lia). now injection e as _ <- _.
    + assert (exists k, q = len G + S (S k + S k)) as [k ->].
      { apply Nat.odd_spec in o as [a ea]. rewrite <- Nat.negb_even in ev. apply negb_false_iff, Nat.even_spec in ev as [c ec]. exists (c - a - 2). lia. }
      destruct (after _ _ _ _ _ _ r h b k x' C _ lq e lx) as [d' e']. rewrite ex in e'. injection e' as ->. lia.
Qed.
End Step.

Lemma walk_down G x A z B : reaches x A z B -> (forall w C, reaches x A w C -> lookup F w = Some C) ->
  (forall w C q, reaches x A w C -> dim K B < dim K C -> step F w q = true -> q < len F -> False) ->
  exists d, dim K A = dim K B + d /\ forall m, walk H (d + m) (f x) = walk H m (f z).
Proof.
  induction 1 as [x A|x A s y z B r IH]; intros at_ no; [exists 0; auto|].
  destruct IH as [d [e go]]; [intros; apply at_; now constructor|intros w C q r' ? ? ?; eapply (no w C q); eauto; now constructor|].
  exists (S d). cbn [dim]. split; [lia|]. intros m. cbn [plus walk]. pose proof (at_ x _ (stays _ _)) as ex. pose proof (lookup_below _ _ _ ex) as lx.
  rewrite next_none; [|exact lx|intros q lq st; apply (no x _ q (stays _ _)); auto; cbn; lia].
  rewrite there by exact lx. rewrite (proj2 (edge_ends F x s y)) by (eexists; exact ex). exact (go m).
Qed.
Lemma walk_end m : forall x A, (forall w C, reaches x A w C -> lookup F w = Some C) -> (forall w C q, reaches x A w C -> step F w q = true -> q < len F -> False) -> walk H m (f x) = [].
Proof.
  induction m as [|m IH]; intros x A at_ no; [reflexivity|]. cbn [walk]. pose proof (at_ x _ (stays _ _)) as ex. pose proof (lookup_below _ _ _ ex) as lx.
  rewrite next_none; [|exact lx|intros q lq st; exact (no x _ q (stays _ _) st lq)]. rewrite there by exact lx. destruct (edge F x) as [[s t]|] eqn:e; [|reflexivity]. cbn [option_map snd].
  apply edge_ends in e as [B e]. rewrite ex in e. injection e as ->. apply (IH t B); [intros w C r; apply at_|intros w C q r; apply (no w C q)]; now apply drops.
Qed.
Lemma walk_from G x A F' : builds G x A F' -> F' = F -> scoped G -> held G x A -> Nat.odd (len G) = true -> fresh G x A ->
  forall m, dim K A + (len F - len G) <= m -> walk H m (f x) = map f (seq (len G) (len F - len G)).
Proof.
  induction 1 as [G x A|G x A z B F' r b IH]; intros eF sc h o fr m lm; subst.
  - rewrite Nat.sub_diag. apply (walk_end m x A h). intros w C q r s lq. apply step_spec in s as [[y e] no]. apply edge_ends in e as [D e].
    rewrite (odd_target q lq (fr _ _ _ _ _ r e)) in no. discriminate.
  - specialize (IH eq_refl (scoped_attached _ _ _ sc (h _ _ r)) (held_attached _ _ _ _ _ h r)).
    assert (keep_ : forall i, i < S (S (len G)) -> lookup F i = lookup (attached G z B) i) by (intros i lt; now apply (builds_keeps _ _ _ _ b)).
    assert (lF : S (S (len G)) <= len F) by (destruct (builds_len _ _ _ _ b) as [k ->]; cbn; lia).
    assert (inF : forall w C, reaches x A w C -> lookup F w = Some C).
    { intros w C r'. pose proof (h _ _ r') as e. pose proof (lookup_below _ _ _ e). now rewrite keep_, attached_old by lia. }
    destruct (walk_down G x A z B r inF) as [d [ed go]].
    { intros w C q r' d s lq. destruct (taken G x A z B r h o fr b w C q r' ltac:(lia) s lq) as [_ ->]. pose proof (h _ _ r) as e1. rewrite (h _ _ r') in e1. injection e1 as ->. lia. }
    replace m with (d + S (m - d - 1)) by lia. rewrite go. cbn [walk]. pose proof (h _ _ r) as ez. pose proof (lookup_below _ _ _ ez) as lz.
    assert (ef : edge F (S (len G)) = Some (z, len G)) by (apply edge_ends; exists B; now rewrite keep_, attached_f by lia).
    rewrite (next_some z (S (len G))); [|lia|lia| |].
    + rewrite there, ef by lia. cbn [option_map snd]. replace (len F - len G) with (S (S (len F - S (S (len G))))) by lia. cbn [seq map]. do 2 f_equal.
      apply IH; [cbn; now rewrite Nat.odd_succ, Nat.even_succ|now apply (fresh_attached G x A)|]. cbn. pose proof (reaches_dim _ _ _ _ r). lia.
    + apply step_spec. split; [eauto|]. destruct (is_target F (S (len G))) eqn:t; [|reflexivity]. apply is_target_spec in t as [p [s t]]. apply targets_odd in t. rewrite Nat.odd_succ, <- Nat.negb_odd, o in t. discriminate.
    + intros q lq s. now apply (taken G x A z B r h o fr b z B q r (Nat.le_refl _) s lq).
Qed.
(* The order that is found is that of F. *)
Theorem order_found : pasting_order H = map f (seq 0 (len F)).
Proof.
  pose proof odd_len as oF. assert (l0 : 0 < len F) by (destruct (len F); [discriminate|lia]).
  assert (e0 : edge F 0 = None) by (unfold edge; now rewrite (builds_keeps _ _ _ _ pF) by (cbn; lia)).
  unfold pasting_order. rewrite (find_only (starts H) _ (f 0)).
  - rewrite (walk_from _ _ _ _ pF eq_refl scoped_start start_held eq_refl); [|intros w B p C t _ e; cbn in e; destruct (Nat.eqb p 0); discriminate|cbn; lia]. cbn [len].
    destruct (len F) as [|n]; [lia|]. cbn [seq map]. do 3 f_equal. lia.
  - apply in_seq. pose proof (into 0 l0). lia.
  - unfold starts. rewrite there, target_there, e0 by exact l0. cbn [option_map]. destruct (is_target F 0) eqn:t; [|reflexivity]. apply is_target_spec in t as [p [s t]]. now apply targets_odd in t.
  - intros q iq. apply in_seq in iq. destruct (onto q ltac:(lia)) as [p [lp <-]]. unfold starts. rewrite there, target_there by exact lp. destruct (edge F p) as [[s t]|] eqn:e; [discriminate|]. cbn [option_map].
    destruct (Nat.odd p) eqn:op; [now rewrite odd_target|]. intros _. f_equal. rewrite <- Nat.negb_even in op. apply negb_false_iff, Nat.even_spec in op as [a ->]. destruct a as [|a]; [reflexivity|exfalso].
    destruct (later_source _ _ _ _ pF start_held a) as [s [B [e' _]]]; [cbn; lia|]. cbn [len] in e'. rewrite (proj2 (edge_ends F (2 * S a) s (1 + (a + a)))) in e; [discriminate|]. exists B. rewrite <- e'. f_equal. lia.
Qed.
End Reordered.

(* The same with the check of PastingCheck.v *)
Theorem pasting_order_found (eqb : K -> K -> bool) F H f : (forall k l, eqb k l = true -> k = l) -> check_pasting eqb F = true -> len F = len H ->
  (forall p q, p < len F -> q < len F -> f p = f q -> p = q) -> (forall p, p < len F -> f p < len H) -> (forall q, q < len H -> exists p, p < len F /\ f p = q) ->
  (forall p, p < len F -> edge H (f p) = option_map (fun e => (f (fst e), f (snd e))) (edge F p)) -> pasting_order H = map f (seq 0 (len F)).
Proof. intros sound c. apply order_found. exact (pasting_builds eqb sound F c). Qed.
End Order.

(* The entries of D in the order xs *)
Section Sort.
Context {K : Type} (eqb : K -> K -> bool).
Implicit Types (D : Ctx K) (xs : list nat).
Fixpoint index_in (y : nat) (l : list nat) : nat := match l with [] => 0 | x :: l => if Nat.eqb x y then 0 else S (index_in y l) end.
Definition names (l : list nat) : Sub K := fold_left sub_extend (map var l) sub_empty.
Definition listed (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition entry_in D xs y : Ty K := match lookup D y with Some A => subst_ty A (names (map (fun i => index_in i xs) (seq 0 (len D)))) | None => star end.
Definition sorted_ctx D xs : Ctx K := listed (map (entry_in D xs) xs).
Definition lists_all (n : nat) xs : bool := Nat.eqb (length xs) n && forallb (fun y => existsb (Nat.eqb y) xs) (seq 0 n).
(* The order in which D is a pasting context, if it is one in some order and not in its own *)
Definition sorted_order D : option (list nat) := if check_pasting eqb D then None else
  let xs := pasting_order D in if lists_all (len D) xs && check_pasting eqb (sorted_ctx D xs) then Some xs else None.
Definition canonical D : list nat := match sorted_order D with Some xs => xs | None => seq 0 (len D) end.

Hypothesis eqb_sound : forall k l, eqb k l = true -> k = l.
Lemma sub_len_names l : sub_len K (names l) = length l.
Proof. unfold names. induction l as [|x l IH] using rev_ind; [reflexivity|]. rewrite map_app, fold_left_app, length_app. cbn. rewrite IH. lia. Qed.
Lemma names_at l i : i < length l -> sub_lookup K (names l) i = var (nth i l 0).
Proof.
  induction l as [|x l IH] using rev_ind; cbn [length]; [lia|]. rewrite length_app. cbn [length]. intros lt. unfold names. rewrite map_app, fold_left_app. cbn [map fold_left sub_lookup].
  fold (names l). rewrite sub_len_names. destruct (Nat.eqb_spec i (length l)) as [->|]; [now rewrite app_nth2, Nat.sub_diag by lia|]. rewrite app_nth1 by lia. apply IH. lia.
Qed.
Lemma listed_len As : len (listed As) = length As.
Proof. unfold listed. induction As as [|A As IH] using rev_ind; [reflexivity|]. rewrite fold_left_app, length_app. cbn. rewrite IH. lia. Qed.
Lemma listed_at As i : i < length As -> lookup (listed As) i = Some (nth i As star).
Proof.
  induction As as [|A As IH] using rev_ind; cbn [length]; [lia|]. rewrite length_app. cbn [length]. intros lt. unfold listed. rewrite fold_left_app. cbn [fold_left lookup].
  fold (listed As). rewrite listed_len. destruct (Nat.eqb_spec i (length As)) as [->|]; [now rewrite app_nth2, Nat.sub_diag by lia|]. rewrite app_nth1 by lia. apply IH. lia.
Qed.
Lemma index_spec y l : In y l -> index_in y l < length l /\ nth (index_in y l) l 0 = y.
Proof. induction l as [|x l IH]; [intros []|]. intros h. cbn. destruct (Nat.eqb_spec x y) as [->|ne]; [split; [lia|reflexivity]|]. destruct h as [->|h]; [congruence|]. destruct (IH h). split; [lia|assumption]. Qed.
Lemma lists_all_spec n xs : lists_all n xs = true -> length xs = n /\ NoDup xs /\ forall y, In y xs <-> y < n.
Proof.
  unfold lists_all. rewrite andb_true_iff, Nat.eqb_eq, forallb_forall. intros [l h].
  assert (i : incl (seq 0 n) xs) by (intros y iy; specialize (h y iy); apply existsb_exists in h as [x [ix e]]; apply Nat.eqb_eq in e as ->; exact ix).
  assert (nd : NoDup xs) by (apply (NoDup_incl_NoDup (seq_NoDup n 0)); [rewrite length_seq; lia|exact i]). split; [exact l|]. split; [exact nd|]. intros y. split.
  - intros iy. assert (b : incl xs (seq 0 n)) by (apply NoDup_length_incl; [apply seq_NoDup|rewrite length_seq; lia|exact i]). apply b, in_seq in iy. lia.
  - intros lt. apply i, in_seq. lia.
Qed.

(* Whatever order makes D a pasting context is the one that is computed. *)
Theorem order_unique D xs : (forall p s t, edge D p = Some (s, t) -> s < len D /\ t < len D) ->
  lists_all (len D) xs = true -> check_pasting eqb (sorted_ctx D xs) = true -> pasting_order D = xs.
Proof.
  intros sc all pas. apply lists_all_spec in all as [l [nd inx]]. assert (lF : len (sorted_ctx D xs) = len D) by (unfold sorted_ctx; now rewrite listed_len, length_map).
  assert (back_ : forall i, i < len D -> index_in (nth i xs 0) xs = i).
  { intros i lt. assert (h : In (nth i xs 0) xs) by (apply nth_In; lia). apply index_spec in h as [h1 h2]. apply (proj1 (NoDup_nth xs 0) nd); [lia|lia|exact h2]. }
  rewrite (pasting_order_found eqb (sorted_ctx D xs) D (fun i => nth i xs 0) eqb_sound pas lF).
  - rewrite lF, <- l. clear. induction xs as [|x xs IH] using rev_ind; [reflexivity|]. rewrite length_app, Nat.add_1_r, seq_S, map_app. cbn. rewrite app_nth2, Nat.sub_diag by lia. f_equal.
    rewrite <- IH at 2. apply map_ext_in. intros i ii. apply in_seq in ii. now rewrite app_nth1 by lia.
  - rewrite lF. intros p q lp lq e. rewrite <- (back_ p lp), e. now apply back_.
  - rewrite lF. intros p lt. apply inx, nth_In. lia.
  - rewrite lF. intros q lt. apply inx in lt. apply index_spec in lt as [h1 h2]. exists (index_in q xs). split; [lia|exact h2].
  - rewrite lF. intros p lt. assert (ly : nth p xs 0 < len D) by (apply inx, nth_In; lia). set (y := nth p xs 0) in *.
    assert (at_ : lookup (sorted_ctx D xs) p = Some (entry_in D xs y)).
    { unfold sorted_ctx. rewrite listed_at by (rewrite length_map; lia). f_equal. rewrite (nth_indep _ star (entry_in D xs 0)) by (rewrite length_map; lia). now rewrite map_nth. }
    assert (var_ : forall i, i < len D -> sub_lookup K (names (map (fun i => index_in i xs) (seq 0 (len D)))) i = var (index_in i xs)).
    { intros i li. rewrite names_at by (now rewrite length_map, length_seq). f_equal. rewrite (nth_indep _ 0 (index_in 0 xs)) by (now rewrite length_map, length_seq). rewrite (map_nth (fun i => index_in i xs)). now rewrite seq_nth. }
    unfold edge at 2. rewrite at_. unfold entry_in. specialize (sc y). unfold edge in sc |- *. destruct (lookup D y) as [[|B a b]|]; [reflexivity| |reflexivity]. cbn [subst_ty].
    assert (novar : forall t, match t with var _ => True | _ => match subst_tm K t (names (map (fun i => index_in i xs) (seq 0 (len D)))) with var _ => False | _ => True end end) by (intros [| | |]; cbn; exact I).
    pose proof (novar a) as na. pose proof (novar b) as nb. destruct a as [s| | |]; [destruct b as [t| | |]|..]; try (destruct (subst_tm K _ _); [destruct na|..]; reflexivity).
    + destruct (sc s t eq_refl) as [ls lt']. cbn [subst_tm]. rewrite !var_ by assumption. cbn [option_map fst snd]. apply inx in ls, lt'. now rewrite (proj2 (index_spec _ _ ls)), (proj2 (index_spec _ _ lt')).
    + cbn [subst_tm]. destruct (sub_lookup K _ s); reflexivity.
    + cbn [subst_tm]. destruct (sub_lookup K _ s); reflexivity.
    + cbn [subst_tm]. destruct (sub_lookup K _ s); reflexivity.
Qed.
Lemma canonical_lists D : lists_all (len D) (canonical D) = true.
Proof.
  unfold canonical. destruct (sorted_order D) as [xs|] eqn:e.
  - unfold sorted_order in e. destruct (check_pasting eqb D); [discriminate|]. destruct (lists_all _ _) eqn:l; [|discriminate]. destruct (check_pasting eqb _); [|discriminate]. injection e as <-. exact l.
  - unfold lists_all. rewrite length_seq, Nat.eqb_refl. apply forallb_forall. intros y iy. apply existsb_exists. exists y. split; [exact iy|apply Nat.eqb_refl].
Qed.
Lemma canonical_pasting D : check_pasting eqb D = true -> canonical D = seq 0 (len D).
Proof. intros h. unfold canonical, sorted_order. now rewrite h. Qed.
Theorem canonical_found D xs : (forall p s t, edge D p = Some (s, t) -> s < len D /\ t < len D) ->
  lists_all (len D) xs = true -> check_pasting eqb (sorted_ctx D xs) = true -> canonical D = xs.
Proof.
  intros sc all pas. pose proof (order_unique D xs sc all pas) as e. unfold canonical, sorted_order. destruct (check_pasting eqb D) eqn:p; [|now rewrite e, all, pas].
  rewrite <- e. rewrite (pasting_order_found eqb D D (fun i => i) eqb_sound p eq_refl); [now rewrite map_id|auto|auto|eauto|]. intros q _. destruct (edge D q) as [[s t]|]; reflexivity.
Qed.
End Sort.
