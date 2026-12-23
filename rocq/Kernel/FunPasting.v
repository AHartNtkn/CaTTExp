From Stdlib Require Import Arith.Compare_dec Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Suspension Kernel.Brep Kernel.BrepDerived.
Import ListNotations.

(* Functorialisation preserves pasting contexts.

   fun_at (BrepDerived.v) inserts, after a variable i of type T, a copy i' : T
   and a cell i ⇒ i', and shifts every later entry by 2. This file proves that
   when the context is a pasting context and i is locally maximal (no later
   entry mentions i), the result is again a pasting context. It is the first
   step towards typing the coherences Q k j and Lw j that the generic model's
   constructors (cell_ctor_any) use, at every k and j.

   The proof follows Finster–Mimram's derivation: the step that introduced i
   (as the cell of a `pse`) is followed in the new context by one more `pse`
   (the cell i ⇒ i') and one `psd` (back to i' : T); every other step is the
   same step, renamed. *)

Section FunPasting.
Context {K : Type}.
Implicit Types (G D : Ctx K) (A B C T : Ty K).

Definition ctx_of (l : list (Ty K)) : Ctx K := fold_left (@extend K) l empty.

Lemma ctx_of_snoc l B : ctx_of (l ++ [B]) = extend (ctx_of l) B.
Proof. unfold ctx_of. now rewrite fold_left_app. Qed.

Lemma ctx_of_list G : ctx_of (ctx_list G) = G.
Proof. induction G as [|G IH B]; cbn [ctx_list]; [reflexivity|]. now rewrite ctx_of_snoc, IH. Qed.

Lemma len_ctx_of l : len (ctx_of l) = length l.
Proof.
  induction l as [|B l IH] using rev_ind; [reflexivity|].
  rewrite ctx_of_snoc, length_app; cbn. lia.
Qed.

Lemma length_ctx_list G : length (ctx_list G) = len G.
Proof. induction G as [|G IH B]; cbn [ctx_list len]; [reflexivity|]. rewrite length_app; cbn [length]. lia. Qed.

(* Substitutions built by subs, read back *)
Lemma sub_len_fold (l : list (Tm K)) s : sub_len K (fold_left (@sub_extend K) l s) = sub_len K s + length l.
Proof. revert s. induction l as [|t l IH]; intros s; cbn; [lia|]. rewrite IH; cbn. lia. Qed.

Lemma sub_lookup_fold (l : list (Tm K)) s j :
  sub_len K s <= j -> j < sub_len K s + length l ->
  sub_lookup K (fold_left (@sub_extend K) l s) j = nth (j - sub_len K s) l (var 0).
Proof.
  revert s. induction l as [|t l IH]; intros s lo hi; cbn in *; [lia|].
  destruct (Nat.eq_dec j (sub_len K s)) as [->|ne].
  - rewrite Nat.sub_diag.
    destruct l as [|t' l'] eqn:E.
    + cbn. now rewrite Nat.eqb_refl.
    + assert (keep : forall l0 s0, sub_len K s0 > sub_len K s -> sub_lookup K (fold_left (@sub_extend K) l0 s0) (sub_len K s) = sub_lookup K s0 (sub_len K s)).
      { induction l0 as [|u l0 IH0]; intros s0 gt; cbn; [reflexivity|].
        rewrite IH0 by (cbn; lia). cbn.
        assert (Nat.eqb (sub_len K s) (sub_len K s0) = false) as -> by (apply Nat.eqb_neq; lia). reflexivity. }
      rewrite keep by (cbn; lia). cbn. now rewrite Nat.eqb_refl.
  - rewrite IH by (cbn; lia). cbn.
    replace (j - sub_len K s) with (S (j - S (sub_len K s))) by lia. reflexivity.
Qed.

(* The renaming that ins_sub i m false performs, and the state map *)
Definition rn (i j : nat) : nat := if Nat.ltb j i then j else if Nat.eqb j i then i else j + 2.
Definition st (i x : nat) : nat := if Nat.eqb x i then S i else rn i x.

Lemma nth_map_seq {X} (f : nat -> X) m j d : j < m -> nth j (map f (seq 0 m)) d = f j.
Proof.
  intros lt. rewrite nth_indep with (d' := f 0) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Lemma ins_sub_lookup i m j : j < m -> sub_lookup K (ins_sub i m false) j = var (rn i j).
Proof.
  intros lt. unfold ins_sub, subs.
  rewrite sub_lookup_fold by (cbn [sub_len]; rewrite ?length_map, ?length_seq; lia). cbn [sub_len].
  rewrite Nat.sub_0_r, nth_map_seq by lia. unfold rn.
  destruct (Nat.ltb j i); [reflexivity|]. destruct (Nat.eqb j i); reflexivity.
Qed.

(* Pure types: built from star and arrows between variables. Pasting contexts
   have only these. *)
Fixpoint pure (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B (var u) (var w) => pure B
  | _ => False
  end.

Fixpoint below (n : nat) (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B (var u) (var w) => u < n /\ w < n /\ below n B
  | _ => False
  end.

Fixpoint mentions (i : nat) (A : Ty K) : Prop :=
  match A with
  | star => False
  | arr B (var u) (var w) => u = i \/ w = i \/ mentions i B
  | _ => False
  end.

Fixpoint ren (i : nat) (A : Ty K) : Ty K :=
  match A with
  | star => star
  | arr B (var u) (var w) => arr (ren i B) (var (rn i u)) (var (rn i w))
  | _ => A
  end.

Lemma subst_ins i m A : below m A -> subst_ty A (ins_sub i m false) = ren i A.
Proof.
  induction A as [|B IH t u]; cbn; [reflexivity|].
  destruct t as [a| | |]; try contradiction. destruct u as [b| | |]; try contradiction.
  intros (la & lb & bB). cbn. rewrite !ins_sub_lookup by assumption. now rewrite IH.
Qed.

Lemma ren_below i A : below i A -> ren i A = A.
Proof.
  induction A as [|B IH t u]; cbn; [reflexivity|].
  destruct t as [a| | |]; try contradiction. destruct u as [b| | |]; try contradiction.
  intros (la & lb & bB). unfold rn.
  rewrite (proj2 (Nat.ltb_lt a i) la), (proj2 (Nat.ltb_lt b i) lb). now rewrite IH.
Qed.

Lemma below_mono n n' A : n <= n' -> below n A -> below n' A.
Proof.
  induction A as [|B IH t u]; cbn; [auto|].
  destruct t as [a| | |]; try contradiction. destruct u as [b| | |]; try contradiction.
  intros le (la & lb & bB). repeat split; try lia. now apply IH.
Qed.

(* The invariants of a pasting derivation *)
Fixpoint tgt_ok (G : Ctx K) (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B (var u) (var w) => lookup G w = Some B /\ tgt_ok G B
  | _ => False
  end.

Definition scoped (G : Ctx K) : Prop := forall j B, lookup G j = Some B -> below j B.

Lemma lookup_lt G j B : lookup G j = Some B -> j < len G.
Proof.
  induction G as [|G IH C]; cbn; [discriminate|].
  destruct (Nat.eqb_spec j (len G)) as [->|ne]; [lia|]. intros h. specialize (IH h). lia.
Qed.

Lemma lookup_extend G C j : j < len G -> lookup (extend G C) j = lookup G j.
Proof. intros lt. cbn. now rewrite (proj2 (Nat.eqb_neq j (len G))) by lia. Qed.

Lemma tgt_ok_extend G C A : (forall j B, lookup G j = Some B -> j < len G) -> tgt_ok G A -> tgt_ok (extend G C) A.
Proof.
  intros lts. induction A as [|B IH t u]; cbn; [auto|].
  destruct t as [a| | |]; try contradiction. destruct u as [b| | |]; try contradiction.
  intros (lw & ok). split; [|now apply IH].
  rewrite (proj2 (Nat.eqb_neq b (len G))); [exact lw|]. pose proof (lts _ _ lw). lia.
Qed.

Lemma dangling_inv G x A :
  dangling G x A -> lookup G x = Some A /\ tgt_ok G A /\ scoped G /\ pure A /\ below x A.
Proof.
  intros d. induction d as [|G x A d IH|G f A x y d IH].
  - cbn. repeat split; auto. intros j B h. cbn in h. destruct (Nat.eqb_spec j 0); [subst; injection h as <-; exact I|discriminate].
  - destruct IH as (lx & tx & sc & pA & bA).
    pose proof (lookup_lt _ _ _ lx) as xlt.
    assert (lts : forall j B, lookup G j = Some B -> j < len G) by (intros j B; apply lookup_lt).
    cbn [len]. split; [cbn; now rewrite Nat.eqb_refl|].
    split; [cbn; split; [rewrite (proj2 (Nat.eqb_neq (len G) (S (len G)))) by lia; now rewrite Nat.eqb_refl|]
           |].
    { apply tgt_ok_extend; [intros j B h; cbn in h; destruct (Nat.eqb_spec j (len G)); [subst; cbn; lia|]; pose proof (lts _ _ h); cbn; lia|].
      apply tgt_ok_extend; assumption. }
    split.
    + intros j B h. cbn in h.
      destruct (Nat.eqb_spec j (S (len G))) as [->|n1].
      * injection h as <-. cbn. repeat split; try lia. apply (below_mono x); [lia|exact bA].
      * destruct (Nat.eqb_spec j (len G)) as [->|n2].
        -- injection h as <-. apply (below_mono x); [lia|exact bA].
        -- now apply sc.
    + cbn. repeat split; try lia; [exact pA|]. apply (below_mono x); [lia|exact bA].
  - destruct IH as (lf & tf & sc & pA & bA). cbn in tf, pA, bA.
    destruct tf as (ly & ty). destruct bA as (_ & _ & bB).
    repeat split; eauto.
Qed.

(* The new context, from a list of entries *)
Definition Fl (i m : nat) (l : list (Ty K)) : list (Ty K) :=
  firstn (S i) l ++ [nth i l star; arr (nth i l star) (var i) (var (S i))] ++
  map (fun B => subst_ty B (ins_sub i m false)) (skipn (S i) l).
Definition Fc i m G := ctx_of (Fl i m (ctx_list G)).

Definition LM (i : nat) (G : Ctx K) : Prop := forall j B, lookup G j = Some B -> i < j -> ~ mentions i B.

Lemma LM_extend i G C : LM i (extend G C) -> LM i G.
Proof.
  intros h j B l lt. apply (h j B); [|exact lt].
  rewrite lookup_extend by (eapply lookup_lt; exact l). exact l.
Qed.

Lemma nth_ctx_list G j B : lookup G j = Some B -> nth j (ctx_list G) star = B.
Proof.
  induction G as [|G IH C]; cbn; [discriminate|].
  destruct (Nat.eqb_spec j (len G)) as [->|ne].
  - intros [= <-]. rewrite app_nth2 by (rewrite length_ctx_list; lia). now rewrite length_ctx_list, Nat.sub_diag.
  - intros h. pose proof (lookup_lt _ _ _ h). rewrite app_nth1 by (rewrite length_ctx_list; lia). now apply IH.
Qed.

Lemma Fc_extend_after i m G C : i < len G ->
  Fc i m (extend G C) = extend (Fc i m G) (subst_ty C (ins_sub i m false)).
Proof.
  intros lt. unfold Fc, Fl. cbn [ctx_list].
  rewrite firstn_app, skipn_app, length_ctx_list.
  replace (S i - len G) with 0 by lia. cbn [firstn skipn]. rewrite app_nil_r.
  rewrite app_nth1 by (rewrite length_ctx_list; lia).
  rewrite map_app. cbn [map]. rewrite !app_assoc. rewrite ctx_of_snoc. now rewrite <- !app_assoc.
Qed.

Lemma Fc_at i m G C : len G = i ->
  Fc i m (extend G C) = extend (extend (extend G C) C) (arr C (var i) (var (S i))).
Proof.
  intros e. unfold Fc, Fl. cbn [ctx_list].
  rewrite firstn_all2 by (rewrite length_app, length_ctx_list; cbn; lia).
  rewrite skipn_all2 by (rewrite length_app, length_ctx_list; cbn; lia).
  rewrite app_nth2 by (rewrite length_ctx_list; lia). rewrite length_ctx_list, e, Nat.sub_diag. cbn [nth map].
  rewrite app_nil_r. replace (ctx_list G ++ [C]) with (ctx_list (extend G C)) by reflexivity.
  change ([C; arr C (var i) (var (S i))]) with ([C] ++ [arr C (var i) (var (S i))]).
  rewrite app_assoc, !ctx_of_snoc, ctx_of_list. reflexivity.
Qed.

Lemma len_Fc i m G : i < len G -> len (Fc i m G) = len G + 2.
Proof.
  intros lt. unfold Fc, Fl. rewrite len_ctx_of, !length_app, length_map, length_firstn, length_skipn, length_ctx_list.
  cbn [length]. lia.
Qed.

Theorem fun_dangling i m G x A :
  dangling G x A -> i < len G -> len G <= m -> LM i G ->
  dangling (Fc i m G) (st i x) (ren i A).
Proof.
  intros d. induction d as [|G x A d IH|G f A x y d IH]; intros lt le lm.
  - cbn in lt. assert (i = 0) as -> by lia.
    rewrite (Fc_at 0 m empty star) by reflexivity. cbn.
    exact (psd _ 2 star 0 1 (pse (extend empty star) 0 star pss)).
  - destruct (dangling_inv _ _ _ d) as (lx & tx & sc & pA & bA).
    pose proof (lookup_lt _ _ _ lx) as xlt.
    set (G2 := extend (extend G A) (arr A (var x) (var (len G)))).
    cbn [len] in lt, le.
    destruct (Compare_dec.lt_eq_lt_dec i (len G)) as [[l1|e1]|g1].
    + (* i is in G: rename the step *)
      assert (nm : ~ mentions i (arr A (var x) (var (len G))))
        by (apply (lm (S (len G))); [cbn; now rewrite Nat.eqb_refl|lia]).
      assert (xi : x <> i) by (intros ->; apply nm; cbn; now left).
      assert (lmG : LM i G) by (do 2 apply LM_extend in lm; exact lm).
      specialize (IH l1 ltac:(lia) lmG).
      unfold G2. rewrite (Fc_extend_after i m (extend G A)) by (cbn; lia).
      rewrite (Fc_extend_after i m G) by lia.
      assert (bAm : below (len G) A) by (apply (below_mono x); [lia|exact bA]).
      rewrite !(subst_ins i m) by (cbn; repeat split; try lia; apply (below_mono (len G)); [lia|exact bAm]).
      cbn [ren]. unfold st in IH |- *.
      rewrite (proj2 (Nat.eqb_neq x i) xi) in IH.
      rewrite (proj2 (Nat.eqb_neq (S (len G)) i)) by lia.
      replace (rn i (len G)) with (len (Fc i m G)) by (rewrite len_Fc by lia; unfold rn;
        rewrite (proj2 (Nat.ltb_ge (len G) i)) by lia; rewrite (proj2 (Nat.eqb_neq (len G) i)) by lia; lia).
      replace (rn i (S (len G))) with (S (len (Fc i m G))) by (rewrite len_Fc by lia; unfold rn;
        rewrite (proj2 (Nat.ltb_ge (S (len G)) i)) by lia; rewrite (proj2 (Nat.eqb_neq (S (len G)) i)) by lia; lia).
      now apply pse.
    + (* i is the new object: the new cell mentions it *)
      exfalso. apply (lm (S (len G)) (arr A (var x) (var (len G)))); [cbn; now rewrite Nat.eqb_refl|lia|].
      cbn. right; left; congruence.
    + (* i is the new cell *)
      assert (i = S (len G)) as -> by lia.
      unfold G2. rewrite (Fc_at (S (len G)) m (extend G A)) by reflexivity.
      unfold st. rewrite Nat.eqb_refl.
      assert (bT : below (S (len G)) (arr A (var x) (var (len G)))).
      { cbn. repeat split; try lia. apply (below_mono x); [lia|exact bA]. }
      rewrite (ren_below _ _ bT).
      set (T := arr A (var x) (var (len G))).
      pose proof (pse G x A d) as d1. fold T in d1.
      pose proof (pse _ _ _ d1) as d2. cbn [len] in d2.
      exact (psd _ _ T _ _ d2).
  - destruct (dangling_inv _ _ _ d) as (lf & tf & sc & pA & bA).
    cbn in tf, bA. destruct tf as (ly & ty). destruct bA as (xf & yf & bB).
    specialize (IH lt le lm).
    assert (yi : y <> i).
    { intros ->. destruct (Nat.eq_dec f i) as [->|nf]; [lia|].
      destruct (Nat.lt_ge_cases i f) as [l1|g1]; [|lia].
      apply (lm f (arr A (var x) (var i)) lf l1). cbn. right; left; reflexivity. }
    unfold st in IH |- *. rewrite (proj2 (Nat.eqb_neq y i) yi).
    destruct (Nat.eqb_spec f i) as [->|nf].
    + (* the state at i: its type is below i *)
      assert (bT : below i (arr A (var x) (var y))) by (cbn; repeat split; try lia; exact bB).
      rewrite (ren_below _ _ bT) in IH.
      assert (bB' : below i A) by (cbn in bT; tauto).
      replace (rn i y) with y by (unfold rn; now rewrite (proj2 (Nat.ltb_lt y i)) by lia).
      rewrite (ren_below _ _ bB').
      exact (psd _ _ _ _ _ IH).
    + cbn [ren] in IH. exact (psd _ _ _ _ _ IH).
Qed.

Theorem fun_pasting i m G : pasting G -> i < len G -> len G <= m -> LM i G -> pasting (Fc i m G).
Proof.
  intros [G' x d] lt le lm. exact (ps _ _ (fun_dangling i m G' x star d lt le lm)).
Qed.

(* fun_at's context is Fc at the full length *)
Lemma fun_at_ctx (D : Ctx K) A i : fst (fun_at (D, A) i) = Fc i (len D) D.
Proof. reflexivity. Qed.

(* The next variable to functorialise is again locally maximal *)
Lemma lookup_ctx_of l j : lookup (ctx_of l) j = nth_error l j.
Proof.
  induction l as [|B l IH] using rev_ind; [now destruct j|].
  rewrite ctx_of_snoc. cbn [lookup]. rewrite len_ctx_of.
  destruct (Nat.eqb_spec j (length l)) as [->|ne].
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite IH. destruct (Nat.lt_ge_cases j (length l)).
    + now rewrite nth_error_app1.
    + rewrite nth_error_app2 by lia. rewrite (proj2 (nth_error_None l j)) by lia.
      destruct (j - length l) as [|[|]] eqn:E; cbn; try reflexivity; lia.
Qed.

Lemma lookup_list G j : lookup G j = nth_error (ctx_list G) j.
Proof. rewrite <- lookup_ctx_of. now rewrite ctx_of_list. Qed.

Lemma ren_not_mentions i A : ~ mentions (i + 2) (ren i A).
Proof.
  induction A as [|B IH t u]; cbn; [auto|].
  destruct t as [a| | |]; try (cbn; tauto). destruct u as [b| | |]; try (cbn; tauto).
  cbn. intros [h|[h|h]]; [| |exact (IH h)]; revert h; unfold rn.
  - destruct (Nat.ltb_spec a i), (Nat.eqb_spec a i); lia.
  - destruct (Nat.ltb_spec b i), (Nat.eqb_spec b i); lia.
Qed.

Lemma LM_next i m G : scoped G -> i < len G -> len G <= m -> LM (i + 2) (Fc i m G).
Proof.
  intros sc lt le j B h gt. unfold Fc in h. rewrite lookup_ctx_of in h. unfold Fl in h.
  pose proof (length_ctx_list G) as LG.
  rewrite nth_error_app2 in h by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le in h by lia.
  rewrite nth_error_app2 in h by (cbn; lia). cbn [length] in h.
  rewrite nth_error_map, nth_error_skipn in h.
  destruct (nth_error (ctx_list G) (S i + (j - S i - 2))) as [B'|] eqn:E; [|discriminate].
  cbn in h. injection h as <-.
  rewrite <- lookup_list in E. pose proof (sc _ _ E) as bB'.
  pose proof (lookup_lt _ _ _ E).
  rewrite subst_ins by (apply (below_mono (S i + (j - S i - 2))); [lia|exact bB']).
  apply ren_not_mentions.
Qed.

Lemma scoped_of_pasting G : pasting G -> scoped G.
Proof. intros [G' x d]. now destruct (dangling_inv _ _ _ d) as (_ & _ & sc & _). Qed.

Theorem fun_iter_pasting j : forall D A i, pasting D -> i < len D -> LM i D ->
  pasting (fst (fun_iter (D, A) i j)).
Proof.
  induction j as [|j IH]; intros D A i p lt lm; [exact p|].
  cbn [fun_iter]. destruct (fun_at (D, A) i) as [D' A'] eqn:E.
  assert (D' = Fc i (len D) D) as ->.
  { change D' with (fst (D', A')). rewrite <- E. apply fun_at_ctx. }
  apply IH.
  - apply fun_pasting; auto.
  - rewrite len_Fc by exact lt. lia.
  - apply LM_next; auto. now apply scoped_of_pasting.
Qed.

(* Suspension keeps the variable locally maximal, two places up *)
Lemma suspend_lookup_inv G j B : lookup (suspend_ctx G) j = Some B ->
  (j < 2 /\ B = star) \/ exists j' B', j = S (S j') /\ lookup G j' = Some B' /\ B = suspend_ty B'.
Proof.
  induction G as [|G IH C]; cbn [suspend_ctx].
  - cbn. destruct (Nat.eqb_spec j 1) as [->|n1]; [intros [= <-]; left; split; [lia|reflexivity]|].
    destruct (Nat.eqb_spec j 0) as [->|n0]; [intros [= <-]; left; split; [lia|reflexivity]|discriminate].
  - cbn [lookup]. rewrite suspend_len.
    destruct (Nat.eqb_spec j (S (S (len G)))) as [->|ne].
    + intros [= <-]. right. exists (len G), C. cbn. now rewrite Nat.eqb_refl.
    + intros h. destruct (IH h) as [l|(j' & B' & -> & l & ->)]; [now left|right].
      exists j', B'. split; [reflexivity|split; [|reflexivity]]. cbn.
      rewrite (proj2 (Nat.eqb_neq j' (len G))) by lia. exact l.
Qed.

Lemma suspend_mentions i B : mentions (S (S i)) (suspend_ty B) -> mentions i B.
Proof.
  induction B as [|B IH t u]; cbn; [lia|].
  destruct t as [a| | |]; cbn; try tauto. destruct u as [b| | |]; cbn; try tauto.
  intros [h|[h|h]]; [left; lia|right; left; lia|right; right; now apply IH].
Qed.

Lemma LM_suspend i G : LM i G -> LM (S (S i)) (suspend_ctx G).
Proof.
  intros lm j B h gt. destruct (suspend_lookup_inv _ _ _ h) as [(l & ->)|(j' & B' & -> & l & ->)]; [lia|].
  intros m. apply (lm j' B' l); [lia|]. now apply suspend_mentions.
Qed.

Lemma fst_susp_iter (D : Ctx K) A k : fst (susp_iter (D, A) k) = Nat.iter k suspend_ctx D.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [susp_iter]; rewrite Nat.iter_succ.
  destruct (susp_iter (D, A) k) as [D' A']. cbn in *. now rewrite IH.
Qed.

(* The two base contexts *)
Local Tactic Notation "pse_at" uconstr(x) uconstr(A) :=
  match goal with |- dangling (extend (extend ?G _) _) _ _ => apply (pse G x A) end.

Lemma conj_ctx_pasting : pasting (@conj_ctx K).
Proof.
  apply (ps _ 1). unfold conj_ctx. cbn [fold_left].
  apply (psd _ 9 star 0 1).
  apply (psd _ 10 (arr star (var 0) (var 1)) 5 9).
  pse_at 5 ((arr star (var 0) (var 1))).
  apply (psd _ 7 (arr star (var 0) (var 1)) 3 5).
  apply (psd _ 8 (arr (arr star (var 0) (var 1)) (var 3) (var 5)) 6 7).
  pse_at 6 ((arr (arr star (var 0) (var 1)) (var 3) (var 5))).
  pse_at 3 ((arr star (var 0) (var 1))).
  apply (psd _ 4 (arr star (var 0) (var 1)) 2 3).
  pse_at 2 ((arr star (var 0) (var 1))).
  pse_at 0 star; exact pss.
Qed.

Lemma lwhisker_ctx_pasting : pasting (@lwhisker_ctx K).
Proof.
  apply (ps _ 3). unfold lwhisker_ctx.
  apply (psd _ 5 star 1 3).
  apply (psd _ 6 (arr star (var 1) (var 3)) 4 5).
  pse_at 4 ((arr star (var 1) (var 3))).
  pse_at 1 (star).
  apply (psd _ 2 star 0 1).
  pse_at 0 star; exact pss.
Qed.

Lemma LM_conj : LM 8 (@conj_ctx K).
Proof.
  intros j B h gt. pose proof (lookup_lt _ _ _ h) as lt. unfold conj_ctx in lt, h. cbn in lt.
  do 11 (destruct j as [|j]; [try lia; cbn in h; injection h as <-; cbn; lia|]). lia.
Qed.

Lemma LM_lwhisker : LM 6 (@lwhisker_ctx K).
Proof. intros j B h gt. pose proof (lookup_lt _ _ _ h) as lt. unfold lwhisker_ctx in lt. cbn in lt. lia. Qed.

(* The contexts of the functorialised conjugation and whiskering coherences,
   at every suspension depth k and every number j of functorialisations, are
   pasting contexts. *)
Theorem Q_pasting k j : pasting (fst (@Q K k j)).
Proof.
  unfold Q. destruct (susp_iter (conj_ctx, conj_ty) k) as [D A] eqn:E.
  assert (eD : D = Nat.iter k suspend_ctx conj_ctx)
    by (change D with (fst (D, A)); rewrite <- E; apply fst_susp_iter).
  assert (len D = k + k + 11).
  { subst D. clear E. induction k as [|k IH]; [reflexivity|]. rewrite Nat.iter_succ. rewrite suspend_len, IH. lia. }
  assert (pD : pasting D).
  { subst D. clear. induction k as [|k IH]; [exact conj_ctx_pasting|]. rewrite Nat.iter_succ. now apply suspend_pasting. }
  assert (lD : LM (k + k + 8) D).
  { subst D. clear. induction k as [|k IH]; [exact LM_conj|]. rewrite Nat.iter_succ.
    replace (S k + S k + 8) with (S (S (k + k + 8))) by lia. now apply LM_suspend. }
  apply fun_iter_pasting; auto. lia.
Qed.

Theorem Lw_pasting j : pasting (fst (@Lw K j)).
Proof. apply fun_iter_pasting; [exact lwhisker_ctx_pasting|cbn; lia|exact LM_lwhisker]. Qed.

End FunPasting.
