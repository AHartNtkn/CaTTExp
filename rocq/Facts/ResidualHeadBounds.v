(* Formation of residuals and their evaluations preserves operation-head bounds. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  WhiskHeadBounds PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds RuleHeadBounds.

Local Lemma residual_signature_bound n lf X Z :
  term_head_bound X <= n -> term_head_bound Z <= n -> signature_head_bound (res_sg lf X Z) <= n.
Proof.
  intros X_bound Z_bound. unfold res_sg. apply bounded_sig.
  - constructor; [apply Nat.le_0_l|]. constructor; [|constructor].
    change (type_head_bound (maps (if lf then [var 0; var 2] else [var 2; var 0]) (var 1)) <= n).
    destruct lf; apply Nat.le_0_l.
  - now repeat constructor.
Qed.

Local Lemma residual_evaluation_bound n lf X Z Ws f :
  term_head_bound X <= n -> term_head_bound Z <= n ->
  bounded_terms n Ws -> term_head_bound f <= n ->
  term_head_bound (eval_at lf X Z Ws f) <= n.
Proof.
  intros domain codomain inputs arrow.
  pose (P := res_sg lf X Z).
  assert (P_bound : signature_head_bound P <= n)
    by exact (residual_signature_bound n lf X Z domain codomain).
  pose proof (bounded_gen n P 0 P_bound) as object.
  pose proof (bounded_gen n P 1 P_bound) as evaluation.
  unfold eval_at.
  match goal with |- term_head_bound (term (whisk ?plugs None ?cell)) <= _ =>
    refine (Logic.proj2 (bounded_whisk n plugs None cell _ I _))
  end.
  - destruct lf.
    + constructor; [exact I|]. constructor; [exact (conj inputs arrow)|constructor].
    + constructor; [exact (conj inputs arrow)|]. constructor; [exact I|constructor].
  - apply bounded_map_cel; [destruct lf; now repeat constructor|exact codomain|exact evaluation].
Qed.

Lemma residual_rule_head_bounds Σ lf X Z Ws t i :
  term_rule_head_bounds Σ (res lf X Z Ws t i).
Proof.
  intros Γ A ps row _ premises.
  cbn [rule_tm] in row. destruct (i <? 2); [|discriminate].
  injection row as <- <-.
  destruct (Forall_inv premises) as [_ type]. apply bounded_maps in type as [sources codomain].
  destruct (Forall_inv (Forall_inv_tail premises)) as [term _].
  assert (args : term_head_bound X <= symbol_count + length Σ /\ bounded_terms (symbol_count + length Σ) Ws).
  { destruct lf.
    - apply Forall_cons_iff in sources. exact sources.
    - apply Forall_app in sources as [left right]. exact (conj (Forall_inv right) left). }
  destruct args as [domain inputs]. split.
  - change (Nat.max (args_head_bound Ws) (args_head_bound [X; Z; t]) <= symbol_count + length Σ).
    apply Nat.max_lub_iff. split; [now apply list_head_bound_iff|].
    apply list_head_bound_iff.
    constructor; [exact domain|]. constructor; [exact codomain|]. constructor; [exact term|constructor].
  - unfold res_part. destruct i.
    + apply bounded_maps. split; [exact inputs|].
      unfold resid. apply bounded_gen. now apply residual_signature_bound.
    + apply bounded_eqT; [now apply bounded_maps| |exact term].
      apply residual_evaluation_bound; try assumption.
      change (Nat.max (args_head_bound Ws) (args_head_bound [X; Z; t]) <= symbol_count + length Σ).
      apply Nat.max_lub_iff. split; [now apply list_head_bound_iff|].
      apply list_head_bound_iff.
    constructor; [exact domain|]. constructor; [exact codomain|]. constructor; [exact term|constructor].
Qed.
