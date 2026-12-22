From Stdlib Require Import PArith.BinPos Lists.List FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable.
Import ListNotations.

Section Index.
Context {K : Type}.

Record indexed := {
  raw_items : PositiveMap.t item;
  decoded : @table K
}.

Definition extends (old new : @table K) :=
  forall id value, PositiveMap.find id old = Some value ->
                   PositiveMap.find id new = Some value.

Lemma term_at_stable old new (more : extends old new) id t :
  term_at old id = Some t -> term_at new id = Some t.
Proof.
  unfold term_at. destruct (PositiveMap.find id old) as [[]|] eqn:found; try discriminate.
  now rewrite (more id _ found).
Qed.

Lemma ctx_at_stable old new (more : extends old new) id G :
  ctx_at old id = Some G -> ctx_at new id = Some G.
Proof.
  unfold ctx_at. destruct (PositiveMap.find id old) as [[]|] eqn:found; try discriminate.
  now rewrite (more id _ found).
Qed.

Lemma eval_rty_stable old new (more : extends old new) A B :
  eval_rty old A = Some B -> eval_rty new A = Some B.
Proof.
  revert B. induction A as [|A IH x y]; intros B ok; cbn [eval_rty] in *; [exact ok|].
  destruct (eval_rty old A) as [A'|] eqn:base; try discriminate.
  destruct (term_at old x) as [t|] eqn:source; try discriminate.
  destruct (term_at old y) as [u|] eqn:target; try discriminate.
  now rewrite (IH A' eq_refl), (term_at_stable old new more x t source),
              (term_at_stable old new more y u target).
Qed.

Lemma eval_args_stable old new (more : extends old new) args s :
  eval_args old args = Some s -> eval_args new args = Some s.
Proof.
  revert s. induction args as [|id args IH]; intros s ok; cbn [eval_args] in *; [exact ok|].
  destruct (term_at old id) as [t|] eqn:term; try discriminate.
  destruct (eval_args old args) as [s'|] eqn:rest; try discriminate.
  now rewrite (IH s' eq_refl), (term_at_stable old new more id t term).
Qed.

Lemma eval_item_stable old new (more : extends old new) raw value :
  eval_item old raw = Some value -> eval_item new raw = Some value.
Proof.
  destruct raw as [i|h args| |c A|c A]; cbn [eval_item]; intros ok; try exact ok.
  - destruct (PositiveMap.find h old) as [[]|] eqn:head; try discriminate.
    destruct (eval_args old args) as [s|] eqn:sub; try discriminate.
    now rewrite (more h _ head), (eval_args_stable old new more args s sub).
  - destruct (ctx_at old c) as [G|] eqn:ctx; try discriminate.
    destruct (eval_rty old A) as [B|] eqn:ty; try discriminate.
    now rewrite (ctx_at_stable old new more c G ctx), (eval_rty_stable old new more A B ty).
  - destruct (ctx_at old c) as [G|] eqn:ctx; try discriminate.
    destruct (eval_rty old A) as [B|] eqn:ty; try discriminate.
    now rewrite (ctx_at_stable old new more c G ctx), (eval_rty_stable old new more A B ty).
Qed.

Definition indexed_sound (index : indexed) :=
  forall id raw, PositiveMap.find id (raw_items index) = Some raw ->
    { value : entry &
      ((PositiveMap.find id (decoded index) = Some value) *
       (eval_item (decoded index) raw = Some value))%type }.

Definition empty_index : indexed :=
  {| raw_items := PositiveMap.empty item; decoded := PositiveMap.empty entry |}.

Definition extend_index (id : reference) (index : indexed) (raw : item) : option indexed :=
  match PositiveMap.find id (raw_items index), PositiveMap.find id (decoded index),
        eval_item (decoded index) raw with
  | None, None, Some value =>
      Some {| raw_items := PositiveMap.add id raw (raw_items index);
              decoded := PositiveMap.add id value (decoded index) |}
  | _, _, _ => None
  end.

Lemma extend_index_sound id index raw index' :
  indexed_sound index -> extend_index id index raw = Some index' -> indexed_sound index'.
Proof.
  intros invariant. unfold extend_index.
  destruct (PositiveMap.find id (raw_items index)); [discriminate|].
  destruct (PositiveMap.find id (decoded index)) eqn:fresh; [discriminate|].
  destruct (eval_item (decoded index) raw) as [value|] eqn:computed; [|discriminate].
  intros equal. injection equal as <-.
  assert (more : extends (decoded index) (PositiveMap.add id value (decoded index))).
  { intros n v present.
    destruct (Pos.eq_dec id n) as [<-|different]; [congruence|].
    now rewrite PositiveMap.gso by congruence. }
  intros n raw' present. cbn [raw_items decoded] in *.
  destruct (Pos.eq_dec id n) as [<-|different].
  - rewrite PositiveMap.gss in present. injection present as <-.
    exists value. split.
    + apply PositiveMap.gss.
    + exact (eval_item_stable _ _ more raw value computed).
  - rewrite PositiveMap.gso in present by congruence.
    destruct (invariant n raw' present) as (v & old & evaluated).
    exists v. split; [exact (more n v old)|exact (eval_item_stable _ _ more raw' v evaluated)].
Qed.

Fixpoint read_indexed_from (id : reference) (index : indexed) (items : list item) : option indexed :=
  match items with
  | [] => Some index
  | raw :: rest =>
      match extend_index id index raw with
      | Some index' => read_indexed_from (Pos.succ id) index' rest
      | None => None
      end
  end.

Definition read_indexed := read_indexed_from 1%positive empty_index.

Lemma read_indexed_sound items index : read_indexed items = Some index -> indexed_sound index.
Proof.
  assert (run_sound : forall items id start out, indexed_sound start ->
    read_indexed_from id start items = Some out -> indexed_sound out).
  { intros input. induction input as [|raw input IH]; intros id start out valid parsed.
    - change (Some start = Some out) in parsed. inversion parsed; subst out. exact valid.
    - cbn [read_indexed_from] in parsed.
      destruct (extend_index id start raw) as [next|] eqn:added; [|discriminate].
      eapply IH; [exact (extend_index_sound id start raw next valid added)|exact parsed]. }
  apply (run_sound items 1%positive empty_index index). intros id raw absent.
  cbn [empty_index raw_items] in absent.
  rewrite PositiveMap.gempty in absent. discriminate.
Qed.

End Index.
