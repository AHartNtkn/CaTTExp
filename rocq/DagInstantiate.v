From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable DagIndexed.
Import ListNotations.

Fixpoint forall_pairs {A B} (test : A -> B -> bool) (xs : list A) (ys : list B) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => test x y && forall_pairs test xs' ys'
  | _, _ => false
  end.

Section Arguments.
Context {K : Type} (index : @indexed K).
Local Notation entries := (decoded index).

Lemma eval_args_len args s :
  eval_args entries args = Some s -> sub_len K s = length args.
Proof.
  revert s. induction args as [|id args IH]; intros s parsed; cbn [eval_args] in parsed.
  - now injection parsed as <-.
  - destruct (term_at entries id), (eval_args entries args) as [r|] eqn:prefix;
      try discriminate.
    injection parsed as <-. cbn [sub_len length]. now rewrite (IH r eq_refl).
Qed.

Lemma eval_args_lookup args s i id :
  eval_args entries args = Some s -> nth_error (rev args) i = Some id ->
  term_at entries id = Some (sub_lookup K s i).
Proof.
  revert s i id. induction args as [|a args IH]; intros s i id evaluated found.
  - now destruct i.
  - cbn [eval_args] in evaluated. cbn [rev] in found.
    destruct (term_at entries a) as [t|] eqn:term; try discriminate.
    destruct (eval_args entries args) as [r|] eqn:prefix; try discriminate.
    injection evaluated as <-. cbn [sub_lookup].
    pose proof (eval_args_len args r prefix) as size.
    destruct (Nat.eqb i (sub_len K r)) eqn:test.
    + apply Nat.eqb_eq in test. subst i.
      rewrite nth_error_app2 in found by (rewrite length_rev; lia).
      rewrite length_rev in found.
      replace (sub_len K r - length args) with 0 in found by lia.
      injection found as <-. exact term.
    + apply Nat.eqb_neq in test.
      assert (i < length args).
      { pose proof (proj1 (nth_error_Some (rev args ++ [a]) i)
          ltac:(rewrite found; discriminate)) as index_ok.
        rewrite length_app, length_rev in index_ok. cbn [length] in index_ok. lia. }
      rewrite nth_error_app1 in found by (rewrite length_rev; assumption).
      exact (IH r i id eq_refl found).
Qed.

End Arguments.

(* The substitution is fixed across a comparison. Remember checked pairs so
   diamond-shaped terms do not repeat work for each occurrence of a node. *)
Definition inst_cache := PositiveMap.t (PositiveMap.t unit).

Definition inst_known (cache : inst_cache) x y :=
  match PositiveMap.find x cache with
  | Some matches => PositiveMap.find y matches
  | None => None
  end.

Definition inst_remember (cache : inst_cache) x y :=
  let matches := match PositiveMap.find x cache with
                 | Some old => old
                 | None => PositiveMap.empty unit
                 end in
  PositiveMap.add x (PositiveMap.add y tt matches) cache.

Fixpoint inst_args (run : inst_cache -> reference -> reference -> option inst_cache)
    (cache : inst_cache) (xs ys : list reference) : option inst_cache :=
  match xs, ys with
  | [], [] => Some cache
  | x :: xs', y :: ys' =>
      match run cache x y with
      | Some next => inst_args run next xs' ys'
      | None => None
      end
  | _, _ => None
  end.

Section Memo.
Context {K : Type} (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Definition inst_var levels i y :=
  match nth_error levels i with
  | Some target => Pos.eqb target y
  | None => false
  end.

Lemma inst_var_sound levels i y :
  inst_var levels i y = true -> nth_error levels i = Some y.
Proof.
  unfold inst_var. destruct (nth_error levels i) as [target|]; try discriminate.
  intros equal. apply Pos.eqb_eq in equal. now subst target.
Qed.

Fixpoint inst_memo fuel levels cache x y : option inst_cache :=
  match fuel with
  | 0 => None
  | S rest =>
      match inst_known cache x y with
      | Some _ => Some cache
      | None =>
          match PositiveMap.find x raw with
          | Some (item_var i) => if inst_var levels i y then Some cache else None
          | Some (item_coh h xs) =>
              match PositiveMap.find y raw with
              | Some (item_coh h' ys) =>
                  if Pos.eqb h h' then
                    option_map (fun next => inst_remember next x y)
                      (inst_args (inst_memo rest levels) cache xs ys)
                  else None
              | _ => None
              end
          | _ => None
          end
      end
  end.

Definition inst_cache_valid s cache :=
  forall x y t u, inst_known cache x y = Some tt ->
    term_at entries x = Some t -> term_at entries y = Some u -> subst_tm K t s = u.

Lemma inst_remember_valid s cache x y :
  inst_cache_valid s cache ->
  (forall t u, term_at entries x = Some t -> term_at entries y = Some u ->
    subst_tm K t s = u) ->
  inst_cache_valid s (inst_remember cache x y).
Proof.
  intros valid pair a b t u. unfold inst_remember, inst_known at 1.
  destruct (Pos.eq_dec x a) as [<-|different].
  - rewrite PositiveMap.gss.
    destruct (Pos.eq_dec y b) as [<-|different].
    + rewrite PositiveMap.gss. intros _. apply pair.
    + rewrite PositiveMap.gso by congruence.
      destruct (PositiveMap.find x cache) eqn:old.
      * intros previous. apply (valid x b t u).
        unfold inst_known. now rewrite old.
      * rewrite PositiveMap.gempty. discriminate.
  - rewrite PositiveMap.gso by congruence. exact (valid a b t u).
Qed.

Lemma inst_args_valid s run :
  (forall cache x y next, inst_cache_valid s cache -> run cache x y = Some next ->
    inst_cache_valid s next /\
    (forall t u, term_at entries x = Some t -> term_at entries y = Some u ->
      subst_tm K t s = u)) ->
  forall xs ys cache next a b, inst_cache_valid s cache ->
    inst_args run cache xs ys = Some next ->
    eval_args entries xs = Some a -> eval_args entries ys = Some b ->
    inst_cache_valid s next /\ compose K a s = b.
Proof.
  intros sound xs.
  induction xs as [|x xs IH]; intros [|y ys] cache next a b valid ran left right;
    cbn [inst_args eval_args] in *; try discriminate.
  - injection ran as <-. injection left as <-. injection right as <-. auto.
  - destruct (run cache x y) as [mid|] eqn:step; [|discriminate].
    pose proof (sound cache x y mid valid step) as [mid_valid equality].
    destruct (term_at entries x) as [t|] eqn:src; [|discriminate].
    destruct (term_at entries y) as [u|] eqn:tgt; [|discriminate].
    destruct (eval_args entries xs) as [xs'|] eqn:src_args; [|discriminate].
    destruct (eval_args entries ys) as [ys'|] eqn:tgt_args; [|discriminate].
    injection left as <-. injection right as <-.
    destruct (IH ys mid next xs' ys' mid_valid ran eq_refl tgt_args) as [next_valid args].
    split; [exact next_valid|]. cbn [compose].
    now rewrite args, (equality t u eq_refl eq_refl).
Qed.

Hypothesis indexed_ok : indexed_sound index.

Lemma inst_memo_valid fuel args s :
  eval_args entries args = Some s ->
  forall cache x y next, inst_cache_valid s cache ->
    inst_memo fuel (rev args) cache x y = Some next ->
    inst_cache_valid s next /\
    (forall t u, term_at entries x = Some t -> term_at entries y = Some u ->
      subst_tm K t s = u).
Proof.
  intros sub.
  induction fuel as [|fuel IH]; intros cache x y next valid ran;
    cbn [inst_memo] in ran; try discriminate.
  destruct (inst_known cache x y) as [[]|] eqn:prior.
  - injection ran as <-. split; [exact valid|]. intros. eapply valid; eauto.
  - destruct (PositiveMap.find x raw) as [[i|h xs| |d A|d A]|] eqn:left; try discriminate.
    + destruct (inst_var (rev args) i y) eqn:mapped; try discriminate.
      injection ran as <-.
      apply inst_var_sound in mapped.
      split; [exact valid|]. intros t u tm_x tm_y.
      destruct (indexed_ok x (item_var i) left) as (value & found & evaluated).
      cbn [eval_item] in evaluated. injection evaluated as <-.
      unfold term_at in tm_x. rewrite found in tm_x. injection tm_x as <-.
      cbn [subst_tm].
      pose proof (eval_args_lookup index args s i y sub mapped). congruence.
    + destruct (PositiveMap.find y raw) as [[i|h' ys| |d A|d A]|] eqn:right; try discriminate.
      destruct (Pos.eqb h h') eqn:same; try discriminate.
      apply Pos.eqb_eq in same. subst h'.
      destruct (inst_args (inst_memo fuel (rev args)) cache xs ys) as [mid|] eqn:args_ok;
        try discriminate.
      injection ran as <-.
      destruct (indexed_ok x (item_coh h xs) left) as (vx & ex & evx).
      destruct (indexed_ok y (item_coh h ys) right) as (vy & ey & evy).
      cbn [eval_item] in evx, evy.
      destruct (PositiveMap.find h entries) as [[]|]; try discriminate.
      destruct (eval_args entries xs) as [a|] eqn:src; try discriminate.
      destruct (eval_args entries ys) as [b|] eqn:tgt; try discriminate.
      injection evx as <-. injection evy as <-.
      destruct (inst_args_valid s _ IH xs ys cache mid a b valid args_ok src tgt)
        as [mid_valid equals].
      assert (pair : forall t u, term_at entries x = Some t -> term_at entries y = Some u ->
        subst_tm K t s = u).
      { unfold term_at. rewrite ex, ey. intros lhs rhs l r.
        injection l as <-. injection r as <-. cbn [subst_tm]. now rewrite equals. }
      split; [now apply inst_remember_valid|exact pair].
Qed.

Definition inst_shared fuel levels x y :=
  match inst_memo fuel levels (PositiveMap.empty _) x y with
  | Some _ => true
  | None => false
  end.

Lemma inst_shared_sound fuel args s x y t u :
  eval_args entries args = Some s -> term_at entries x = Some t -> term_at entries y = Some u ->
  inst_shared fuel (rev args) x y = true -> subst_tm K t s = u.
Proof.
  intros sub left right. unfold inst_shared.
  destruct (inst_memo fuel (rev args) (PositiveMap.empty _) x y) as [next|] eqn:ran;
    try discriminate.
  assert (empty_valid : inst_cache_valid s (PositiveMap.empty _)).
  { unfold inst_cache_valid, inst_known. intros. rewrite PositiveMap.gempty in H. discriminate. }
  intros _. destruct (inst_memo_valid fuel args s sub _ _ _ next empty_valid ran) as [_ sound].
  exact (sound t u left right).
Qed.

Fixpoint inst_type fuel levels A B : bool :=
  match A, B with
  | rstar, rstar => true
  | rarr A' x y, rarr B' x' y' =>
      inst_type fuel levels A' B' &&
      (inst_shared fuel levels x x' && inst_shared fuel levels y y')
  | _, _ => false
  end.

Theorem inst_type_sound fuel args s A B A' B' :
  eval_args entries args = Some s ->
  eval_rty entries A = Some A' -> eval_rty entries B = Some B' ->
  inst_type fuel (rev args) A B = true -> subst_ty A' s = B'.
Proof.
  intros sub. revert B A' B'.
  induction A as [|A IH x y]; intros [|B x' y'] A' B' left right ok; try discriminate.
  - cbn [eval_rty] in left, right. injection left as <-. now injection right as <-.
  - cbn [eval_rty] in left, right. cbn [inst_type] in ok.
    apply andb_true_iff in ok as [base pair]. apply andb_true_iff in pair as [ends_l ends_r].
    destruct (eval_rty entries A) as [C|] eqn:ty_l; try discriminate.
    destruct (eval_rty entries B) as [D|] eqn:ty_r; try discriminate.
    destruct (term_at entries x) as [t|] eqn:src_l; try discriminate.
    destruct (term_at entries y) as [u|] eqn:tgt_l; try discriminate.
    destruct (term_at entries x') as [t'|] eqn:src_r; try discriminate.
    destruct (term_at entries y') as [u'|] eqn:tgt_r; try discriminate.
    injection left as <-. injection right as <-. cbn [subst_ty].
    rewrite (IH B C D eq_refl ty_r base).
    rewrite (inst_shared_sound fuel args s x x' t t' sub src_l src_r ends_l).
    now rewrite (inst_shared_sound fuel args s y y' u u' sub tgt_l tgt_r ends_r).
Qed.

End Memo.
