(* Transport native observations along an equation of apex maps. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveDiagonalComparison ContractionReflexivityTyping
  EqualityPointElimination Presupposition ProductProjectionTyping RenamingSound RenamingSyntax
  ResidualFormation ResultTypeFormation SourceSubstitution TermFormation TypedRenaming.
Import ListNotations.

Local Definition observation_family g k W X endpoints a b Y :=
  diagonal_comparison_observation g k (wk 1 W) (wk 1 X)
    (fun j => (wk 1 (fst (endpoints j)),wk 1 (snd (endpoints j))))
    (wk 1 a) (wk 1 b) (wk 1 Y,var 0).

Definition absolute_observation_transport g k W X endpoints a b Y h h' path comparison :=
  equality_point_transport true 1 (maps [Y] W) h h' path
    (observation_family g k W X endpoints a b Y) comparison.

Local Lemma observation_family_instance g k W X endpoints a b Y h :
  (observation_family g k W X endpoints a b Y)[^ [h]] =
  diagonal_comparison_observation g k W X endpoints a b (Y,h).
Proof.
  unfold observation_family.
  rewrite diagonal_comparison_observation_substitution.
  change (sub (at_ [h]) (var 0)) with h.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold diagonal_comparison_observation.
  assert (levels :
    level_ty g k W X (fun j =>
      (sub (at_ [h]) (wk 1 (fst (endpoints j))), sub (at_ [h]) (wk 1 (snd (endpoints j))))) =
    level_ty g k W X endpoints).
  { apply AbsoluteParallelSyntax.absolute_parallel_level_ext. intros i bound.
    rewrite !SourceSubstitution.subst_args_cancel_wk. now destruct (endpoints i). }
  cbn [fst snd]. now rewrite levels.
Qed.

Theorem absolute_observation_transport_typed Sigma Gamma g k W X endpoints a b Y h h' path q :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma h (maps [Y] W)) ->
  derivable Sigma (j_tm Gamma h' (maps [Y] W)) ->
  derivable Sigma (j_tm Gamma path (eqT (maps [Y] W) h h')) ->
  derivable Sigma (j_tm Gamma a (level_ty g k W X endpoints)) ->
  derivable Sigma (j_tm Gamma b (level_ty g k W X endpoints)) ->
  derivable Sigma (j_tm Gamma q (diagonal_comparison_observation g k W X endpoints a b (Y,h))) ->
  derivable Sigma (j_tm Gamma (absolute_observation_transport g k W X endpoints a b Y h h' path q)
    (diagonal_comparison_observation g k W X endpoints a b (Y,h'))).
Proof.
  intros checked gap Yt ht h't path_t atype bt qt.
  set (A := maps [Y] W).
  set (F := observation_family g k W X endpoints a b Y).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as formed.
  assert (ctx : derivable Sigma (j_ctx (A::Gamma))) by now apply reflexivity_context_extend.
  assert (family : derivable Sigma (j_ty (A::Gamma) F)).
  { pose proof (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx atype) as left.
    pose proof (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx bt) as right.
    assert (shape : wk_ty 1 (level_ty g k W X endpoints) =
      level_ty g k (wk 1 W) (wk 1 X) (fun j => (wk 1 (fst (endpoints j)),wk 1 (snd (endpoints j))))).
    { unfold wk_ty. rewrite ren_ty_as_sub, AbsoluteParallelSyntax.level_type_substitution.
      rewrite <- !wk_as_sub.
      apply AbsoluteParallelSyntax.absolute_parallel_level_ext. intros j inside. now rewrite <- !wk_as_sub. }
    cbn [length] in left,right.
    rewrite shape in left,right.
    unfold F,observation_family.
    apply diagonal_comparison_observation_formed; try assumption.
    - exact (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx Yt).
    - exact (variable_derivable Sigma (A::Gamma) 0 A ctx eq_refl). }
  assert (eqgap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. cbn. split; [discriminate|apply le_n]. }
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 F)))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (seed : derivable Sigma (j_tm Gamma q (F[^ [h]]))).
  { unfold F. now rewrite observation_family_instance. }
  pose proof (equality_point_transport_typed Sigma Gamma true 1 A h h' path F q checked
    formed ht eqgap family cells seed h't path_t) as typed.
  unfold F in typed. rewrite observation_family_instance in typed.
  exact typed.
Qed.

Definition absolute_positive_section_observation g n j C s path :=
  let m := S (S n) in
  let P := absolute_parallel_apex g m C in
  let W := cell_object g n C in
  let endpoints i := (absolute_parallel_left g m C i,absolute_parallel_right g m C i) in
  absolute_observation_transport g j P C endpoints (fst (endpoints j)) (snd (endpoints j)) P
    (thenm P W P s (delta g m C)) (id_ob P) path
    (absolute_positive_diagonal_with_prefix g n j C (Some (P,s))).

Theorem absolute_positive_section_observation_typed Sigma Gamma g n j C s path :
  definitions_ok Sigma -> g <= 1 -> (j = n \/ j = S n) ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) ->
  derivable Sigma (j_tm Gamma path (snd (trunc g (S (S n)) C) s)) ->
  let m := S (S n) in
  let P := absolute_parallel_apex g m C in
  let endpoints i := (absolute_parallel_left g m C i,absolute_parallel_right g m C i) in
  derivable Sigma (j_tm Gamma (absolute_positive_section_observation g n j C s path)
    (diagonal_comparison_observation g j P C endpoints (fst (endpoints j)) (snd (endpoints j)) (P,id_ob P))).
Proof.
  intros checked gap selected Ct st path_t m P endpoints.
  set (W := cell_object g n C).
  change (derivable Sigma (j_tm Gamma s (maps [P] (cell_object g (S (S n)-2) C)))) in st.
  change (derivable Sigma (j_tm Gamma path
    (eqT (maps [P] P) (thenm P (cell_object g (S (S n)-2) C) P s (delta g m C)) (id_ob P)))) in path_t.
  replace (S (S n)-2) with n in st,path_t by lia.
  fold W in st,path_t.
  pose proof (absolute_positive_delta_typed Sigma Gamma g n C checked gap Ct) as dt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked dt)) as arrow.
  apply maps_formation_iff in arrow as [_ [Pt sources]].
  pose proof (Forall_inv sources) as Wt.
  destruct (absolute_parallel_generators_typed Sigma Gamma g m C checked gap Ct) as [_ fields].
  destruct (fields j ltac:(unfold m; lia)) as [atype bt].
  pose proof (absolute_positive_diagonal_with_prefix_typed Sigma Gamma g n j C (Some (P,s))
    checked gap selected Ct (conj Pt st)) as applied.
  unfold absolute_positive_section_observation. fold m P W endpoints. cbv zeta.
  eapply absolute_observation_transport_typed; try eassumption.
  - now apply thenm_typed.
  - now apply object_identity_typed.
Qed.
