(* A pasting context is determined, with its order, by its entries: a bijection
   of the variables of two pasting contexts of the same length that keeps the
   ends of every arrow is the identity, and the contexts are equal.

   The parser attaches pairs (y, f : x → y). No arrow has such an f as target,
   and y is the target of f, so the two kinds of variable are visible in the
   entries. An attachment at x removes every higher cell from the list of
   possible sources. So the next source is the highest cell of the list from
   which an arrow of the second kind still starts. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting PastingCheck.

Section Rigid.
Context {K : Type} (eqb : K -> K -> bool).
Hypothesis eqb_sound : forall k l, eqb k l = true -> k = l.
Local Abbreviation Ctx := (Ctx K). Local Notation Ty := (Ty K).
Local Abbreviation dim := (dim K).
Implicit Types (F G H : Ctx) (A B C : Ty).

Definition attached (G : Ctx) (z : nat) (B : Ty) : Ctx := extend (extend G B) (arr B (var z) (var (len G))).
Inductive builds : Ctx -> nat -> Ty -> Ctx -> Prop :=
| built G x A : builds G x A G
| attaches G x A z B F : reaches x A z B -> builds (attached G z B) (S (len G)) (arr B (var z) (var (len G))) F -> builds G x A F.

Lemma descend_reaches_back n x (A : Ty) y (B : Ty) : descend n x A = Some (y, B) -> reaches x A y B.
Proof.
  revert x y B. induction A as [|A IH t u]; intros x y B; cbn [descend].
  - destruct (Nat.eqb _ n); [|discriminate]. intros [= <- <-]. constructor.
  - destruct (Nat.eqb _ n); [intros [= <- <-]; constructor|]. destruct t, u; try discriminate. intros h. constructor. eauto.
Qed.
(* The same, with the last state *)
Inductive builds_to : Ctx -> nat -> Ty -> Ctx -> nat -> Ty -> Prop :=
| built_to G x A : builds_to G x A G x A
| attaches_to G x A z B F y C : reaches x A z B -> builds_to (attached G z B) (S (len G)) (arr B (var z) (var (len G))) F y C -> builds_to G x A F y C.
Lemma builds_snoc G x A F y C z B : builds_to G x A F y C -> reaches y C z B -> builds_to G x A (attached F z B) (S (len F)) (arr B (var z) (var (len F))).
Proof. intros h. induction h; intros r; econstructor; eauto. constructor. Qed.
Lemma builds_of G x A F y C : builds_to G x A F y C -> builds G x A F.
Proof. induction 1; econstructor; eauto. Qed.
Fixpoint pairs (P : Ctx -> Prop) (nil : P empty) (one : forall A, P (extend empty A)) (pair : forall G A B, P G -> P (extend (extend G A) B)) (G : Ctx) : P G :=
  match G with empty => nil | extend empty A => one A | extend (extend G' A) B => pair G' A B (pairs P nil one pair G') end.
Lemma run_builds F : forall y C, run eqb F = Some (y, C) -> builds_to (extend empty star) 0 star F y C.
Proof.
  induction F as [|B|G C B IH] using pairs; intros y D h; [discriminate|..].
  - destruct B; inversion h. constructor.
  - cbn [run] in h. destruct (run eqb G) as [[z T]|]; [|discriminate]. unfold attach in h. cbn [fst snd] in h.
    destruct (descend (dim C) z T) as [[w U]|] eqn:down; [|discriminate].
    destruct (eqb_ty K eqb U C) eqn:e1; [|discriminate]. destruct (eqb_ty K eqb _ B) eqn:e2; [|discriminate].
    pose proof (proj1 (syntax_eqb_sound K eqb eqb_sound)) as sound. apply sound in e1, e2. injection h as <- <-. subst.
    eapply builds_snoc; [apply IH; reflexivity|]. eapply descend_reaches_back; exact down.
Qed.
Lemma pasting_builds F : check_pasting eqb F = true -> builds (extend empty star) 0 star F.
Proof. unfold check_pasting. destruct (run eqb F) as [[y C]|] eqn:h; [|discriminate]. intros _. eapply builds_of, run_builds, h. Qed.

(* Every cell of the state is an entry with its type. *)
Definition held (G : Ctx) x A := forall z B, reaches x A z B -> lookup G z = Some B.
Lemma lookup_old (G : Ctx) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros h. cbn [Syntax.lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.
Lemma lookup_last (G : Ctx) A : lookup (extend G A) (len G) = Some A.
Proof. cbn [Syntax.lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma lookup_below (G : Ctx) i A : lookup G i = Some A -> i < len G.
Proof. induction G as [|G IH B]; cbn [Syntax.lookup Syntax.len]; [discriminate|]. destruct (Nat.eqb_spec i (len G)); [lia|]. intros h. apply IH in h. lia. Qed.
Lemma attached_old G z B i : i < len G -> lookup (attached G z B) i = lookup G i.
Proof. intros h. unfold attached. rewrite !lookup_old; cbn [Syntax.len]; auto. Qed.
Lemma attached_y G z B : lookup (attached G z B) (len G) = Some B.
Proof. unfold attached. rewrite lookup_old by (cbn; lia). apply lookup_last. Qed.
Lemma attached_f G z B : lookup (attached G z B) (S (len G)) = Some (arr B (var z) (var (len G))).
Proof. unfold attached. exact (lookup_last (extend G B) _). Qed.
Lemma reaches_trans x (A : Ty) y (B : Ty) z (C : Ty) : reaches x A y B -> reaches y B z C -> reaches x A z C.
Proof. induction 1; auto. intros. constructor. auto. Qed.
(* From the new state: the new arrow, its target, or lower cells than z *)
Lemma new_state G z B w C : reaches (S (len G)) (arr B (var z) (var (len G))) w C ->
  (w = S (len G) /\ C = arr B (var z) (var (len G))) \/ (w = len G /\ C = B) \/ (reaches z B w C /\ dim C < dim B).
Proof.
  intros h. inversion h as [|? ? ? ? ? ? r]; subst; auto. right. inversion r as [|? A' u v ? ? r']; subst; auto. right.
  split; [now constructor|]. apply reaches_dim in r'. cbn. lia.
Qed.
Lemma held_attached G x A z B : held G x A -> reaches x A z B -> held (attached G z B) (S (len G)) (arr B (var z) (var (len G))).
Proof.
  intros h r w C r'. destruct (new_state _ _ _ _ _ r') as [[-> ->]|[[-> ->]|[r'' _]]]; [apply attached_f|apply attached_y|].
  assert (e : lookup G w = Some C) by (apply h; eapply reaches_trans; eassumption). rewrite attached_old; [exact e|]. now apply lookup_below in e.
Qed.

Lemma builds_keeps G x A F : builds G x A F -> forall i, i < len G -> lookup F i = lookup G i.
Proof. induction 1 as [|G x A z B F r b IH]; [reflexivity|]. intros i lt. rewrite IH by (cbn; lia). now apply attached_old. Qed.
Lemma builds_len G x A F : builds G x A F -> exists k, len F = len G + (k + k).
Proof. induction 1 as [|G x A z B F r b [k e]]; [exists 0; lia|]. exists (S k). rewrite e. cbn. lia. Qed.

(* An arrow of the second kind: its target is the entry before it, and its source,
   if it was there at some state, was in that state. *)
Lemma later_source G x A F : builds G x A F -> held G x A -> forall k, len G + S (k + k) < len F ->
  exists s B, lookup F (len G + S (k + k)) = Some (arr B (var s) (var (len G + (k + k)))) /\ (s < len G -> reaches x A s B).
Proof.
  induction 1 as [|G x A z B F r b IH]; intros h k lt; [lia|]. specialize (IH (held_attached _ _ _ _ _ h r)). destruct k as [|k].
  - exists z, B. replace (len G + S (0 + 0)) with (S (len G)) by lia. replace (len G + (0 + 0)) with (len G) by lia. split; [|auto]. rewrite (builds_keeps _ _ _ _ b) by (cbn; lia). apply attached_f.
  - destruct (IH k) as [s [C [e src]]]; [cbn; lia|]. exists s, C. cbn [Syntax.len attached] in e, src.
    replace (len G + S (S k + S k)) with (S (S (len G)) + S (k + k)) by lia. replace (len G + (S k + S k)) with (S (S (len G)) + (k + k)) by lia.
    split; [exact e|]. intros s_old. destruct (new_state _ _ _ _ _ (src ltac:(lia))) as [[-> _]|[[-> _]|[r' _]]]; [lia..|]. eapply reaches_trans; eassumption.
Qed.
(* After an attachment at z, only cells lower than z are sources again. *)
Lemma after G x A z B F : reaches x A z B -> held G x A -> builds (attached G z B) (S (len G)) (arr B (var z) (var (len G))) F ->
  forall k s C t, len G + S (S k + S k) < len F -> lookup F (len G + S (S k + S k)) = Some (arr C (var s) t) -> s < len G -> dim C < dim B /\ lookup G s = Some C.
Proof.
  intros r h b k s C t lt e s_old. destruct (later_source _ _ _ _ b (held_attached _ _ _ _ _ h r) k) as [s' [C' [e' src]]]; [cbn; lia|]. cbn [Syntax.len attached] in e', src.
  replace (S (S (len G)) + S (k + k)) with (len G + S (S k + S k)) in e' by lia. rewrite e in e'. injection e' as <- <- _.
  destruct (new_state _ _ _ _ _ (src ltac:(lia))) as [[-> _]|[[-> _]|[r' d]]]; [lia..|]. split; [exact d|]. apply h. eapply reaches_trans; eassumption.
Qed.

(* Targets are at odd positions. *)
Definition odd_targets (G : Ctx) := forall p C s t, lookup G p = Some (arr C s (var t)) -> Nat.odd t = true.
Lemma builds_odd G x A F : builds G x A F -> held G x A -> Nat.odd (len G) = true -> odd_targets G -> odd_targets F.
Proof.
  induction 1 as [|G x A z B F r b IH]; [auto|]. intros h o all. apply IH; [now apply (held_attached _ x A)|cbn; now rewrite Nat.odd_succ, Nat.even_succ|].
  intros p C s t e. destruct (Nat.lt_trichotomy p (len G)) as [lt|[->|gt]].
  - rewrite attached_old in e by exact lt. eauto.
  - rewrite attached_y in e. injection e as ->. apply (all z C s t). now apply h.
  - pose proof (lookup_below _ _ _ e) as lt. cbn in lt. replace p with (S (len G)) in e by lia. rewrite attached_f in e. now injection e as <- <- <-.
Qed.

(* The arrow at p goes from s to t. *)
Definition ends (G : Ctx) p s t := exists B, lookup G p = Some (arr B (var s) (var t)).
Record renaming (F H : Ctx) (f g : nat -> nat) : Prop := {
  same_len : len F = len H;
  into : forall p, p < len F -> f p < len H;
  back : forall p, p < len F -> g (f p) = p;
  keeps : forall p s t, ends F p s t -> ends H (f p) (f s) (f t) }.

(* One side of the step: an arrow of H at S n comes from S n in F, or from later and then its source is lower *)
Lemma step_from (G F H : Ctx) x A z B z' B' f g : renaming F H f g -> renaming H F g f -> (forall i, i < len G -> f i = i /\ g i = i) ->
  odd_targets F -> odd_targets H -> held G x A -> Nat.odd (len G) = true ->
  reaches x A z B -> builds (attached G z B) (S (len G)) (arr B (var z) (var (len G))) F ->
  reaches x A z' B' -> builds (attached G z' B') (S (len G)) (arr B' (var z') (var (len G))) H ->
  g (S (len G)) = S (len G) \/ dim B' < dim B.
Proof.
  intros there here fixed_ oF oH h o r b r' b'. set (n := len G) in *.
  assert (lF : S n < len F) by (destruct (builds_len _ _ _ _ b) as [k e]; cbn in e; fold n in e; lia).
  assert (lH : S n < len H) by (rewrite <- (same_len _ _ _ _ there); exact lF).
  assert (z_old : z' < n) by (apply h in r'; now apply lookup_below in r').
  assert (eH : ends H (S n) z' n) by (exists B'; rewrite (builds_keeps _ _ _ _ b') by (cbn; fold n; lia); apply attached_f).
  pose proof (keeps _ _ _ _ here _ _ _ eH) as eF. rewrite (proj2 (fixed_ z' z_old)) in eF. set (p := g (S n)) in *.
  assert (lp : p < len F) by (apply (into _ _ _ _ here); lia). assert (fp : f p = S n) by (apply (back _ _ _ _ here); lia).
  assert (np : n <= p) by (destruct (Nat.le_gt_cases n p) as [|lt]; [assumption|]; rewrite (proj1 (fixed_ p lt)) in fp; lia).
  assert (oddF : Nat.odd (len F) = true) by (destruct (builds_len _ _ _ _ b) as [k e]; rewrite e; cbn [Syntax.len attached]; fold n; replace (S (S n) + (k + k)) with (n + 2 * S k) by lia; now rewrite Nat.odd_add_mul_2).
  assert (evenp : Nat.odd p = false).
  { destruct (Nat.odd p) eqn:op; [|reflexivity]. exfalso. assert (exists j, p = n + (j + j)) as [j ej].
    { apply Nat.odd_spec in o as [a ea], op as [c ec]. exists (c - a). lia. }
    assert (lt : S p < len F). { apply Nat.odd_spec in oddF as [a ea], op as [c ec]. lia. }
    assert (ends F (S p) (match lookup F (S p) with Some (arr _ (var s) _) => s | _ => 0 end) p) as target.
    { destruct (later_source G x A F (attaches _ _ _ _ _ _ r b) h j) as [s [C [e _]]]; [fold n; lia|]. fold n in e. replace (n + S (j + j)) with (S p) in e by lia. rewrite <- ej in e. rewrite e. exists C. exact e. }
    apply (keeps _ _ _ _ there) in target as [C e]. rewrite fp in e. apply oH in e. rewrite Nat.odd_succ, <- Nat.negb_odd, o in e. discriminate. }
  assert (exists j, p = n + S (j + j)) as [j ej].
  { apply Nat.odd_spec in o as [a ea]. rewrite <- Nat.negb_even in evenp. apply Bool.negb_false_iff, Nat.even_spec in evenp as [c ec]. exists (c - S a). lia. }
  destruct j as [|j]; [left; lia|right]. destruct eF as [C e]. rewrite ej in e. destruct (after G x A z B F r h b j z' C _ ltac:(fold n; lia) e z_old) as [d same]. apply h in r'. rewrite r' in same. now injection same as ->.
Qed.

Lemma rigid_from G x A F : builds G x A F -> forall H, builds G x A H -> forall f g, renaming F H f g -> renaming H F g f -> (forall i, i < len G -> f i = i /\ g i = i) ->
  odd_targets F -> odd_targets H -> held G x A -> Nat.odd (len G) = true -> F = H /\ forall i, i < len F -> f i = i.
Proof.
  induction 1 as [G x A|G x A z B F r b IH]; intros H b' f g there here fixed_ oF oH h o.
  - destruct b' as [|G x A z B F r b]; [split; [reflexivity|]; intros i lt; now apply fixed_|]. pose proof (same_len _ _ _ _ there) as e. destruct (builds_len _ _ _ _ b) as [k e']. cbn in e'. lia.
  - assert (lF : S (S (len G)) <= len F) by (destruct (builds_len _ _ _ _ b) as [k e]; cbn in e; lia).
    destruct b' as [G x A|G x A z' B' H r' b']; [rewrite (same_len _ _ _ _ there) in lF; lia|]. set (n := len G) in *.
    assert (lH : S (S n) <= len H) by (rewrite <- (same_len _ _ _ _ there); exact lF).
    assert (sym : forall i, i < len G -> g i = i /\ f i = i) by (intros i lt; destruct (fixed_ i lt); auto).
    assert (fn : f (S n) = S n /\ g (S n) = S n).
    { destruct (step_from G F H x A z B z' B' f g there here fixed_ oF oH h o r b r' b') as [e|d1].
      - fold n in e. split; [|exact e]. rewrite <- e at 1. apply (back _ _ _ _ here). lia.
      - destruct (step_from G H F x A z' B' z B g f here there sym oH oF h o r' b' r b) as [e|d2]; [|lia]. fold n in e. split; [exact e|]. rewrite <- e at 1. apply (back _ _ _ _ there). lia. }
    destruct fn as [fn gn].
    assert (eF : ends F (S n) z n) by (exists B; rewrite (builds_keeps _ _ _ _ b) by (cbn; fold n; lia); apply attached_f).
    apply (keeps _ _ _ _ there) in eF as [C e]. rewrite fn, (builds_keeps _ _ _ _ b') in e by (cbn; fold n; lia). unfold n in e. rewrite attached_f in e. fold n in e. injection e as e1 e2 e3.
    pose proof (h _ _ r) as lz. assert (zn : z < n) by now apply lookup_below in lz. rewrite (proj1 (fixed_ z zn)) in e2. subst z'. pose proof (h _ _ r') as lz'. rewrite lz in lz'. injection lz' as <-.
    apply (IH H b' f g there here); [|exact oF|exact oH|now apply (held_attached _ x A)|cbn; now rewrite Nat.odd_succ, Nat.even_succ].
    cbn [Syntax.len attached]. fold n. intros i lt. destruct (Nat.eq_dec i (S n)) as [->|]; [auto|]. destruct (Nat.eq_dec i n) as [->|]; [|apply fixed_; fold n; lia].
    split; [now symmetry|]. rewrite e3 at 1. apply (back _ _ _ _ there). lia.
Qed.

(* The first entry is the one entry that is neither an arrow nor a target. *)
Lemma first_fixed F H f g : builds (extend empty star) 0 star F -> builds (extend empty star) 0 star H -> renaming F H f g -> renaming H F g f -> odd_targets F -> f 0 = 0.
Proof.
  intros bF bH there here oF. assert (start_held : held (extend empty star) 0 star) by (intros z B r; inversion r; reflexivity).
  destruct (builds_len _ _ _ _ bF) as [kF eF], (builds_len _ _ _ _ bH) as [kH eH]. cbn in eF, eH.
  pose proof (into _ _ _ _ there 0 ltac:(lia)) as lp. pose proof (back _ _ _ _ there 0 ltac:(lia)) as bp. set (p := f 0) in *.
  destruct (Nat.eq_dec p 0) as [|no]; [assumption|exfalso]. destruct (Nat.Even_or_Odd p) as [[a ea]|[a ea]].
  - destruct (later_source _ _ _ _ bH start_held (a - 1)) as [s [B [e _]]]; [cbn; lia|]. cbn [Syntax.len] in e. replace (1 + S (a - 1 + (a - 1))) with p in e by lia.
    destruct (keeps _ _ _ _ here p _ _ (ex_intro _ B e)) as [C e']. rewrite bp, (builds_keeps _ _ _ _ bF) in e' by (cbn; lia). discriminate.
  - destruct (later_source _ _ _ _ bH start_held a) as [s [B [e _]]]; [cbn; lia|]. cbn [Syntax.len] in e. replace (1 + (a + a)) with p in e by lia.
    destruct (keeps _ _ _ _ here _ _ _ (ex_intro _ B e)) as [C e']. rewrite bp in e'. apply oF in e'. discriminate.
Qed.
Theorem pasting_rigid F H f g : check_pasting eqb F = true -> check_pasting eqb H = true -> renaming F H f g -> renaming H F g f -> F = H /\ forall i, i < len F -> f i = i.
Proof.
  intros pF pH there here. apply pasting_builds in pF, pH.
  assert (start_held : held (extend empty star) 0 star) by (intros z B r; inversion r; reflexivity).
  assert (start_odd : odd_targets (extend empty star)) by (intros p C s t e; cbn in e; destruct (Nat.eqb p 0); discriminate).
  assert (oF : odd_targets F) by (eapply builds_odd; eauto). assert (oH : odd_targets H) by (eapply builds_odd; eauto).
  apply (rigid_from _ _ _ _ pF H pH f g there here); auto.
  intros i lt. cbn in lt. assert (i = 0) as -> by lia. split; [exact (first_fixed F H f g pF pH there here oF)|exact (first_fixed H F g f pH pF here there oH)].
Qed.
End Rigid.
