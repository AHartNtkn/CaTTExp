(* The identity pullback is obtained by assembling bounded cone comparisons. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismBuilderHeadBounds
  RecordedSourceMapHeadBounds StructureSourceMapHeadBounds ConeHeadBounds SelfPullHeadCombinators SelfPullPieceHeadBounds RuleHeadBounds.

Section Pull.
Context (n : nat) (E X p : tm).
Context (E_bound : term_head_bound E <= n) (X_bound : term_head_bound X <= n) (p_bound : term_head_bound p <= n).
Context (transport_bound : natural_paste_head_bounds).

Let one := id_ob X.
Let P := pull_sg E X X p one.
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let σ := [swap_one E X p; p; id_ob E; E].
Let υ := [i; q; u; B].

Local Lemma pull_signature_bound : signature_head_bound P <= n.
Proof. unfold P, one. solve_self_pull_builder_heads. Qed.

Local Lemma pull_σ_bound : bounded_terms n σ.
Proof. unfold σ. solve_self_pull_builder_heads. Qed.

Local Lemma pull_υ_bound : bounded_terms n υ.
Proof.
  pose proof pull_signature_bound as signature.
  unfold υ, i, q, u, B. solve_self_pull_builder_heads.
Qed.

Local Lemma pull_m_bound : term_head_bound (self_m E X p) <= n.
Proof. exact (bounded_lift n P σ 0 pull_signature_bound pull_σ_bound). Qed.

Local Lemma pull_one_bound : term_head_bound one <= n.
Proof. unfold one. now apply bounded_id_ob. Qed.

Local Lemma pull_B_bound : term_head_bound B <= n.
Proof. exact (bounded_gen n P 0 pull_signature_bound). Qed.

Local Lemma pull_u_bound : term_head_bound u <= n.
Proof. exact (bounded_gen n P 1 pull_signature_bound). Qed.

Local Lemma pull_q_bound : term_head_bound q <= n.
Proof. exact (bounded_gen n P 2 pull_signature_bound). Qed.

Local Lemma pull_i_generator_bound : term_head_bound i <= n.
Proof. exact (bounded_gen n P 3 pull_signature_bound). Qed.

Local Ltac finish_pull :=
  repeat first [
    progress solve_self_pull_builder_heads |
    match goal with
    | |- term_head_bound (self_m _ _ _) <= _ => exact pull_m_bound
    | |- term_head_bound (paste _ _ _ _ _) <= _ => apply bounded_paste
    | |- term_head_bound (nat_paste _ _ _ _ _) <= _ => apply transport_bound
    | |- term_head_bound ?t <= _ =>
      first [constr_eq t one; exact pull_one_bound | constr_eq t B; exact pull_B_bound |
        constr_eq t u; exact pull_u_bound | constr_eq t q; exact pull_q_bound |
        constr_eq t i; exact pull_i_generator_bound]
    end].

Local Lemma pull_a_bound : term_head_bound (self_a E X p) <= n.
Proof.
  pose proof pull_signature_bound as signature.
  pose proof pull_σ_bound as sigma. pose proof pull_υ_bound as target.
  unfold self_a. fold P σ υ B u q i one. cbv zeta. finish_pull.
Qed.

Local Lemma pull_e_bound : term_head_bound (self_e E X p) <= n.
Proof.
  pose proof pull_signature_bound as signature.
  pose proof pull_σ_bound as sigma. pose proof pull_υ_bound as target.
  unfold self_e. fold P σ υ B u q i one. cbv zeta. finish_pull.
Qed.

Local Lemma pull_x_bound : term_head_bound (self_x E X p) <= n.
Proof.
  pose proof pull_e_bound as e_bound.
  pose proof pull_signature_bound as signature.
  pose proof pull_σ_bound as sigma. pose proof pull_υ_bound as target.
  unfold self_x. fold P σ υ B u q i one. cbv zeta. finish_pull.
Qed.

Local Lemma pull_i_bound : term_head_bound (self_i E X p) <= n.
Proof.
  pose proof pull_a_bound as a_bound. pose proof pull_e_bound as e_bound. pose proof pull_x_bound as x_bound.
  pose proof pull_signature_bound as signature.
  pose proof pull_σ_bound as sigma. pose proof pull_υ_bound as target.
  unfold self_i. cbv beta zeta. fold one P σ υ B u q i.
  set (m := self_m E X p).
  assert (m_bound : term_head_bound m <= n) by exact pull_m_bound.
  set (k := thenm B E B u m).
  assert (k_bound : term_head_bound k <= n) by (unfold k; finish_pull).
  set (f := thenm B E X u p).
  assert (f_bound : term_head_bound f <= n) by (unfold f; finish_pull).
  set (f' := thenm B X X q one).
  assert (f'_bound : term_head_bound f' <= n) by (unfold f'; finish_pull).
  set (kf := thenm B B X k f).
  assert (kf_bound : term_head_bound kf <= n) by (unfold kf; finish_pull).
  set (kf' := thenm B B X k f').
  assert (kf'_bound : term_head_bound kf' <= n) by (unfold kf'; finish_pull).
  set (mf := thenm E B X m f).
  assert (mf_bound : term_head_bound mf <= n) by (unfold mf; finish_pull).
  set (mf' := thenm E B X m f').
  assert (mf'_bound : term_head_bound mf' <= n) by (unfold mf'; finish_pull).
  set (y2 := strip B X f q i).
  assert (y2_bound : term_head_bound y2 <= n) by (unfold y2; finish_pull).
  set (J := around B E X u p q y2).
  assert (J_bound : term_head_bound J <= n).
  { unfold J. apply bounded_self_around.
    constructor; [exact pull_B_bound|]. constructor; [exact E_bound|].
    constructor; [exact X_bound|]. constructor; [exact pull_u_bound|].
    constructor; [exact p_bound|]. constructor; [exact pull_q_bound|].
    constructor; [exact y2_bound|constructor]. }
  apply bounded_glue.
  - finish_pull.
  - constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|]. constructor; [finish_pull|constructor].
  - cbn [map snd].
    constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|]. constructor; [finish_pull|].
    constructor; [finish_pull|constructor].
Qed.

Local Lemma pull_unit_bound h :
  bounded_terms n h -> term_head_bound (self_unit E X p h) <= n.
Proof.
  intro args.
  pose proof pull_signature_bound as signature.
  pose proof pull_υ_bound as target.
  unfold self_unit. fold P υ B. cbv zeta. apply bounded_construction.
  - change (Nat.max (signature_head_bound P) (args_head_bound υ) <= n).
    apply Nat.max_lub_iff. split; [exact signature|now apply list_head_bound_iff].
  - apply bounded_eqT.
    + unfold wk_ty. apply rename_type_head_bound. unfold mapT, B. finish_pull.
    + unfold wk. now apply rename_term_head_bound, bounded_lift.
    + apply bounded_var.
  - unfold B. apply bounded_reflT; [unfold mapT; finish_pull|now apply bounded_lift].
  - exact args.
Qed.

Lemma identity_pull_heads :
  term_head_bound (fst (self_pull E X p)) <= n /\ term_head_bound (snd (self_pull E X p)) <= n.
Proof.
  pose proof pull_signature_bound as signature.
  pose proof pull_σ_bound as sigma. pose proof pull_υ_bound as target.
  pose proof pull_i_bound as i_bound. pose proof pull_x_bound as x_bound. pose proof pull_e_bound as e_bound.
  assert (right : term_head_bound (cone_beta P σ 1) <= n)
    by (apply bounded_cone_beta; [exact SelfPullPieceHeadBounds.structure_maps_bound|exact signature|exact sigma]).
  pose (k := thenm B E B u (self_m E X p)).
  pose (l := glue (mH B B) [k; lft P υ 0; id_ob B]
    [(1, 0, self_unit E X p [self_i E X p; self_x E X p; self_e E X p; k]);
     (1, 2, self_unit E X p (cone_ones (entries P) υ))] 0 2).
  assert (left : term_head_bound l <= n).
  { unfold l. apply bounded_glue.
    - unfold B. finish_pull.
    - unfold k, u, B. finish_pull.
    - cbn [map snd].
      constructor; [apply pull_unit_bound; unfold k, u, B; finish_pull|].
      constructor; [apply pull_unit_bound; finish_pull|constructor]. }
  assert (heads : forall b, term_head_bound
    (inv b 0 star E B (self_m E X p) u u l (cone_beta P σ 1)) <= n).
  { intro b.
    apply RuleHeadBounds.inverse_input_heads; [apply Nat.le_0_l|exact E_bound|exact pull_B_bound|].
    constructor; [exact pull_m_bound|]. constructor; [exact pull_u_bound|].
    constructor; [exact pull_u_bound|]. constructor; [exact left|].
    constructor; [exact right|constructor]. }
  exact (conj (heads false) (heads true)).

Qed.
End Pull.

Theorem identity_pull_head_bound_from_naturality :
  natural_paste_head_bounds -> forall n, bounded_identity_pull n self_pull.
Proof.
  intros transport n E X p E_bound X_bound p_bound.
  exact (identity_pull_heads n E X p E_bound X_bound p_bound transport).
Qed.
