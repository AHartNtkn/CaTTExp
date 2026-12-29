(* Recover operation heads preserved by the views of a type. *)
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds.

Lemma view_head_bound_reflect n A : bounded_hom n (view A) -> type_head_bound A <= n.
Proof.
  induction A as [|Xs X|k g A IH t u].
  - intros _. apply Nat.le_0_l.
  - intros [ins [out _]]. apply bounded_maps. exact (conj ins out).
  - intros [ins [out all]].
    change (Forall (bounded_face n) (faces (view A) ++ [(k,t,u)])) in all.
    apply Forall_app in all as [lower last].
    apply bounded_cell. split.
    + apply IH. exact (conj ins (conj out lower)).
    + exact (Forall_inv last).
Qed.

Lemma eqT_head_bound_reflect n A t u :
  type_head_bound (eqT A t u) <= n ->
  type_head_bound A <= n /\ term_head_bound t <= n /\ term_head_bound u <= n.
Proof.
  intros bounded. apply bounded_cell in bounded as [base ends].
  split; [|exact ends].
  apply bounded_ty_of in base. unfold last_gap in base.
  apply view_head_bound_reflect.
  destruct (faces (view A)); exact base.
Qed.

Local Lemma moved_argument_head_bound n T S_ t a u o :
  term_head_bound (moved T S_ t a u o) <= n -> term_head_bound a <= n.
Proof.
  change (Nat.max (telescope_head_bound (path_from T t))
    (Nat.max (type_head_bound (under1 S_)) (Nat.max (term_head_bound a) (args_head_bound [o;u]))) <= n ->
    term_head_bound a <= n).
  rewrite !Nat.max_lub_iff. tauto.
Qed.

Lemma eq_snd_over_heads n T S_ t u a b :
  type_head_bound (eq_snd_over (Pair T S_ t a) (Pair T S_ u b)) <= n ->
  type_head_bound S_ <= n /\ term_head_bound a <= n /\ term_head_bound b <= n.
Proof.
  unfold eq_snd_over, eq_snd, wk_pair. cbn [pT pS fst_ snd_].
  intro bounded. apply eqT_head_bound_reflect in bounded as (base & left & right).
  split.
  - apply (rename_type_head_bound S_ (wk_in 1 1) n).
    exact (substitute_type_head_bound_reflect _ (at_ [wk 1 u]) n base).
  - split.
    + apply (rename_term_head_bound a (Nat.add 1) n).
      exact (moved_argument_head_bound _ _ _ _ _ _ _ left).
    + exact (Logic.proj1 (rename_term_head_bound b (Nat.add 1) n) right).
Qed.

Lemma thenm_head_bound_reflect n X Y Z f g :
  term_head_bound (thenm X Y Z f g) <= n ->
  bounded_terms n (rev [Y; Z; X; f; g]).
Proof.
  intro bound.
  change (term_head_bound (gencoh [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1)]
    (maps [var 2] (var 1)) [Y; Z; X; f; g]) <= n) in bound.
  unfold gencoh in bound.
  apply Nat.max_lub_iff in bound as [_ body]. apply Nat.max_lub_iff in body as [_ args].
  now apply list_head_bound_iff.
Qed.
