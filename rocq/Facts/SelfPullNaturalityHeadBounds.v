(* The naturality comparison and the resulting identity pullback bound. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds ValueHeadBuilders MorphismBuilderHeadBounds ConeHeadBounds
  SelfPullHeadCombinators SelfPullPieceHeadBounds.

Local Ltac nat_paste_heads :=
  repeat first [
    progress solve_self_pull_builder_heads |
    match goal with
    | |- term_head_bound (paste _ _ _ _ _) <= _ => apply bounded_paste
    end].

Theorem bounded_nat_paste : natural_paste_head_bounds.
Proof.
  intros n E X p σ e E_bound X_bound p_bound σ_bound e_bound.
  pose (P := pull_sg E X X p (id_ob X)).
  assert (P_bound : signature_head_bound P <= n) by (unfold P; nat_paste_heads).
  assert (P_entries : bounded_entries n (entries P)) by (destruct P; now apply list_head_bound_iff).
  unfold nat_paste. cbv beta iota zeta. fold P.
  set (s := skipn 1 σ).
  set (es := skipn 1 (entries P)).
  set (ones := cone_ones es s).
  assert (s_bound : bounded_terms n s) by now apply bounded_skip_terms.
  assert (es_bound : bounded_entries n es) by now apply bounded_skip_entries.
  assert (ones_bound : bounded_terms n ones) by (apply bounded_cone_ones; [exact SelfPullPieceHeadBounds.structure_maps_bound|exact es_bound|exact s_bound]).
  set (e2 := skipn 1 ones ++ skipn 1 s).
  assert (e2_bound : bounded_terms n e2).
  { unfold e2. apply Forall_app. split; now apply bounded_skip_terms. }
  set (point_args := ones ++ s).
  assert (point_args_bound : bounded_terms n point_args) by (unfold point_args; now apply Forall_app).
  pose proof point_args_bound as point_terms. unfold bounded_terms in point_terms.
  pose proof e2_bound as lam_terms. unfold bounded_terms in lam_terms.
  pose proof s_bound as source_terms. unfold bounded_terms in source_terms.
  pose proof ones_bound as identity_terms. unfold bounded_terms in identity_terms.
  apply bounded_construction.
  - change (Nat.max (list_head_bound entry_head_bound es) (args_head_bound s) <= n).
    apply Nat.max_lub_iff. split; apply list_head_bound_iff.
    + exact es_bound.
    + exact s_bound.
  - nat_paste_heads.
  - apply bounded_glue.
    + nat_paste_heads.
    + constructor; [nat_paste_heads|]. constructor; [nat_paste_heads|].
      constructor; [nat_paste_heads|]. constructor; [nat_paste_heads|].
      constructor; [nat_paste_heads|constructor].
    + cbn [map snd].
      constructor; [nat_paste_heads|]. constructor; [nat_paste_heads|].
      constructor; [nat_paste_heads|]. constructor; [nat_paste_heads|constructor].
  - exact e_bound.
Qed.
