From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable DagIndexed DagInstantiate.
Import ListNotations.

Section Query.
Context {K : Type}.
Context (Q R : @indexed K).
Local Notation q_values := (decoded Q).
Local Notation r_values := (decoded R).

(* An untrusted alignment lists pairs in dependency order. It allows
   comparison across independently numbered tables without unfolding them. *)
Definition alignment := PositiveMap.t reference.

Definition aligned (matches : alignment) q r :=
  match PositiveMap.find q matches with Some r' => Pos.eqb r r' | None => false end.

Definition alignment_sound matches :=
  forall q r, aligned matches q r = true ->
    PositiveMap.find q q_values = PositiveMap.find r r_values.

Fixpoint aligned_type matches A B :=
  match A, B with
  | rstar, rstar => true
  | rarr A' s t, rarr B' u v =>
      aligned_type matches A' B' && (aligned matches s u && aligned matches t v)
  | _, _ => false
  end.

Definition aligned_items matches a b :=
  match a, b with
  | item_var i, item_var j => Nat.eqb i j
  | item_coh h args, item_coh h' args' =>
      aligned matches h h' && forall_pairs (aligned matches) args args'
  | item_empty, item_empty => true
  | item_extend c A, item_extend d B | item_head c A, item_head d B =>
      aligned matches c d && aligned_type matches A B
  | _, _ => false
  end.

Lemma aligned_type_sound matches A B :
  alignment_sound matches -> aligned_type matches A B = true ->
  eval_rty q_values A = eval_rty r_values B.
Proof.
  intros sound. revert B. induction A as [|A IH s t]; intros [|B u v];
    cbn [aligned_type eval_rty]; try discriminate; [reflexivity|].
  rewrite !andb_true_iff. intros [base [src tgt]].
  unfold term_at. now rewrite (IH B base), (sound s u src), (sound t v tgt).
Qed.

Lemma aligned_args_sound matches xs ys :
  alignment_sound matches -> forall_pairs (aligned matches) xs ys = true ->
  eval_args q_values xs = eval_args r_values ys.
Proof.
  intros sound. revert ys. induction xs as [|x xs IH]; intros [|y ys];
    cbn [forall_pairs eval_args]; try discriminate; [reflexivity|].
  rewrite andb_true_iff. intros [first rest].
  unfold term_at. now rewrite (sound x y first), (IH ys rest).
Qed.

Lemma aligned_items_sound matches a b :
  alignment_sound matches -> aligned_items matches a b = true ->
  eval_item q_values a = eval_item r_values b.
Proof.
  intros sound. destruct a as [i|h args| |c A|c A], b as [j|h' args'| |d B|d B];
    cbn [aligned_items eval_item]; try discriminate.
  - now rewrite Nat.eqb_eq; intros ->.
  - rewrite andb_true_iff. intros [head args_eq].
    now rewrite (sound h h' head), (aligned_args_sound matches args args' sound args_eq).
  - reflexivity.
  - rewrite andb_true_iff. intros [prefix ty]. unfold ctx_at.
    now rewrite (sound c d prefix), (aligned_type_sound matches A B sound ty).
  - rewrite andb_true_iff. intros [prefix ty]. unfold ctx_at.
    now rewrite (sound c d prefix), (aligned_type_sound matches A B sound ty).
Qed.

Definition check_pair matches q r :=
  match PositiveMap.find q (raw_items Q), PositiveMap.find r (raw_items R) with
  | Some a, Some b => aligned_items matches a b
  | _, _ => false
  end.

Hypotheses (Q_ok : indexed_sound Q) (R_ok : indexed_sound R).

Lemma check_pair_sound matches q r :
  alignment_sound matches -> check_pair matches q r = true ->
  PositiveMap.find q q_values = PositiveMap.find r r_values.
Proof.
  intros sound. unfold check_pair.
  destruct (PositiveMap.find q (raw_items Q)) as [a|] eqn:left; try discriminate.
  destruct (PositiveMap.find r (raw_items R)) as [b|] eqn:right; try discriminate.
  intros equal. destruct (Q_ok q a left) as (v & found_q & computed_q).
  destruct (R_ok r b right) as (w & found_r & computed_r).
  rewrite found_q, found_r, <- computed_q, <- computed_r.
  exact (aligned_items_sound matches a b sound equal).
Qed.

Fixpoint check_alignment matches (pairs : list (reference * reference)) : option alignment :=
  match pairs with
  | [] => Some matches
  | (q, r) :: rest =>
      if check_pair matches q r
      then check_alignment (PositiveMap.add q r matches) rest
      else None
  end.

Lemma check_alignment_sound pairs matches result :
  alignment_sound matches -> check_alignment matches pairs = Some result ->
  alignment_sound result.
Proof.
  revert matches. induction pairs as [|[q r] pairs IH]; intros matches sound ran.
  - cbn [check_alignment] in ran. now injection ran as <-.
  - cbn [check_alignment] in ran.
    destruct (check_pair matches q r) eqn:checked; [|discriminate].
    eapply IH; [|exact ran].
    intros x y. unfold aligned.
    destruct (Pos.eq_dec x q) as [->|different].
    + rewrite PositiveMap.gss. intros test. apply Pos.eqb_eq in test. subst y.
      exact (check_pair_sound matches q r sound checked).
    + rewrite PositiveMap.gso by exact different. exact (sound x y).
Qed.

Definition check_query_eq pairs qctx rctx qTy rTy :=
  match check_alignment (PositiveMap.empty reference) pairs with
  | Some matches => aligned matches qctx rctx && aligned_type matches qTy rTy
  | None => false
  end.

Theorem check_query_eq_sound pairs qctx rctx qTy rTy :
  check_query_eq pairs qctx rctx qTy rTy = true ->
  ctx_at q_values qctx = ctx_at r_values rctx /\ eval_rty q_values qTy = eval_rty r_values rTy.
Proof.
  unfold check_query_eq.
  destruct (check_alignment (PositiveMap.empty reference) pairs) as [matches|] eqn:ran;
    [|discriminate].
  assert (empty_sound : alignment_sound (PositiveMap.empty reference)).
  { intros q r. unfold aligned. rewrite PositiveMap.gempty. discriminate. }
  pose proof (check_alignment_sound pairs _ matches empty_sound ran) as sound.
  rewrite andb_true_iff. intros [contexts types]. split.
  - unfold ctx_at. now rewrite (sound qctx rctx contexts).
  - exact (aligned_type_sound matches qTy rTy sound types).
Qed.

End Query.

From CaTTExp Require Import TypingWith DagSchedule.

Record external_query := {
  external_items : list item;
  external_ctx : reference;
  external_ty : rty;
  external_alignment : list (reference * reference)
}.

Section Certificate.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Context (make_hint : nat -> @indexed K -> reference -> rty -> bool).

Definition check_external_with items actions root expected :=
  match @read_indexed K items with
  | Some R =>
      if check_indexed_with sig side make_hint R (count_items items 0) actions root then
        match @read_indexed K (external_items expected) with
        | Some Q =>
            check_query_eq Q R (external_alignment expected) (external_ctx expected)
              (query_ctx root) (external_ty expected) (query_ty root)
        | None => false
        end
      else false
  | None => false
  end.

Hypothesis hint_sound : forall count index c A D B t u,
  indexed_sound index -> ctx_at (decoded index) c = Some D ->
  eval_rty (decoded index) A = Some (arr B t u) ->
  make_hint count index c A = true -> side D B t u = true.

Theorem check_external_with_sound items actions root expected :
  check_external_with items actions root expected = true ->
  { Q : @indexed K & { R : @indexed K & { G : Ctx K & { t : Tm K & { A : Ty K &
    ((read_indexed (external_items expected) = Some Q) *
     (read_indexed items = Some R) *
     (ctx_at (decoded Q) (external_ctx expected) = Some G) *
     (term_at (decoded R) (query_term root) = Some t) *
     (eval_rty (decoded Q) (external_ty expected) = Some A) *
     wf_tm sig side G t A)%type } } } } }.
Proof.
  unfold check_external_with.
  destruct (read_indexed items) as [R|] eqn:decoded_R; [|discriminate].
  pose proof (read_indexed_sound items R decoded_R) as consistent.
  destruct (check_indexed_with sig side make_hint R (count_items items 0) actions root)
    eqn:accepted; [|discriminate].
  destruct (check_indexed_with_sound sig side make_hint hint_sound R _ actions root consistent accepted)
    as (G & t & A & [[[ctx term] ty] proof]).
  destruct (read_indexed (external_items expected)) as [Q|] eqn:decoded_Q; [|discriminate].
  intros aligned.
  pose proof (check_query_eq_sound Q R (read_indexed_sound _ _ decoded_Q)
    (read_indexed_sound _ _ decoded_R) _ _ _ _ _ aligned) as [same_ctx same_ty].
  exists Q, R, G, t, A. repeat split; try assumption.
  - now rewrite same_ctx.
  - now rewrite same_ty.
Qed.

End Certificate.

Definition check_external sig side :=
  check_external_with sig side (fun _ _ _ _ => false).

Definition check_external_sound sig side :=
  check_external_with_sound sig side (fun _ _ _ _ => false)
    ltac:(intros; discriminate).
