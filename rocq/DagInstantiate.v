From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable DagIndexed.
Import ListNotations.

Fixpoint forall_pairs {A B} (test : A -> B -> bool) (xs : list A) (ys : list B) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => test x y && forall_pairs test xs' ys'
  | _, _ => false
  end.

(* Instantiation on IDs, with numeric equality for closed head references.
   Failure on a distinct ID is conservative even if a producer duplicated
   a structurally identical entry. The exporter interns entries by value. *)
Section Compare.
Context {K : Type}.
Context (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Fixpoint inst_term (fuel : nat) (args_by_level : list reference) (x y : reference) : bool :=
  match fuel with
  | 0 => false
  | S f =>
      match PositiveMap.find x raw with
      | Some (item_var i) =>
          match nth_error args_by_level i with
          | Some mapped => Pos.eqb mapped y
          | None => false
          end
      | Some (item_coh h us) =>
          match PositiveMap.find y raw with
          | Some (item_coh h' vs) =>
              Pos.eqb h h' && forall_pairs (inst_term f args_by_level) us vs
          | _ => false
          end
      | _ => false
      end
  end.

Fixpoint inst_type fuel args_by_level A B : bool :=
  match A, B with
  | rstar, rstar => true
  | rarr A' x y, rarr B' x' y' =>
      inst_type fuel args_by_level A' B' &&
      (inst_term fuel args_by_level x x' && inst_term fuel args_by_level y y')
  | _, _ => false
  end.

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

Lemma eval_pairs_subst test (s : Sub K) :
  (forall x y t u, term_at entries x = Some t -> term_at entries y = Some u ->
       test x y = true -> subst_tm K t s = u) ->
  forall xs ys r r', eval_args entries xs = Some r -> eval_args entries ys = Some r' ->
    forall_pairs test xs ys = true -> compose K r s = r'.
Proof.
  intros sound xs. induction xs as [|x xs IH]; intros [|y ys] r r' eval_l eval_r checked;
    cbn [forall_pairs eval_args] in *; try discriminate.
  - now injection eval_l as <-; injection eval_r as <-.
  - apply andb_true_iff in checked as [first rest].
    destruct (term_at entries x) as [t|] eqn:left_term; try discriminate.
    destruct (term_at entries y) as [u|] eqn:right_term; try discriminate.
    destruct (eval_args entries xs) as [a|] eqn:left_args; try discriminate.
    destruct (eval_args entries ys) as [b|] eqn:right_args; try discriminate.
    injection eval_l as <-. injection eval_r as <-. cbn [compose].
    now rewrite (IH ys a b eq_refl right_args rest), (sound x y t u left_term right_term first).
Qed.

Hypothesis consistent : indexed_sound index.

Theorem inst_term_sound fuel args s :
  eval_args entries args = Some s ->
  forall x y t u, term_at entries x = Some t -> term_at entries y = Some u ->
  inst_term fuel (rev args) x y = true -> subst_tm K t s = u.
Proof.
  intros sub. induction fuel as [|fuel IH]; intros x y t u left right ok; [discriminate|].
  cbn [inst_term] in ok.
  destruct (PositiveMap.find x raw) as [it|] eqn:left_item; [|discriminate].
  destruct it as [i|h us| |c A|c A]; try discriminate.
  - destruct (nth_error (rev args) i) as [mapped|] eqn:arg; [|discriminate].
    apply Pos.eqb_eq in ok. subst mapped.
    destruct (consistent x (item_var i) left_item) as (value & entry & evaluated).
    cbn [eval_item] in evaluated. injection evaluated as <-.
    unfold term_at in left. rewrite entry in left. injection left as <-.
    cbn [subst_tm].
    pose proof (eval_args_lookup args s i y sub arg) as found. congruence.
  - destruct (PositiveMap.find y raw) as [it|] eqn:right_item; [|discriminate].
    destruct it as [i|h' vs| |c A|c A]; try discriminate.
    apply andb_true_iff in ok as [head args_ok].
    apply Pos.eqb_eq in head. subst h'.
    destruct (consistent x (item_coh h us) left_item) as (vx & ex & evx).
    destruct (consistent y (item_coh h vs) right_item) as (vy & ey & evy).
    cbn [eval_item] in evx, evy.
    destruct (PositiveMap.find h entries) as [[]|]; try discriminate.
    destruct (eval_args entries us) as [r|] eqn:left_args; try discriminate.
    destruct (eval_args entries vs) as [r'|] eqn:right_args; try discriminate.
    injection evx as <-. injection evy as <-.
    unfold term_at in left, right. rewrite ex in left. rewrite ey in right.
    injection left as <-. injection right as <-. cbn [subst_tm].
    f_equal. eapply eval_pairs_subst; eauto.
Qed.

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
    rewrite (inst_term_sound fuel args s sub x x' t t' src_l src_r ends_l).
    now rewrite (inst_term_sound fuel args s sub y y' u u' tgt_l tgt_r ends_r).
Qed.

End Compare.
