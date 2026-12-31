(* Def 14 (§6). Outer-gap equations on a list of sources. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityCongruenceTyping
  EqualityTelescopeFormation OrderedTensorSources Presupposition RenamingSound
  ResidualFormation ResultTypeFormation SimultaneousWhiskDiskTyping TermFormation SourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma bundle_substitution f sources Z m :
  sub f (bundle_multimap sources Z m) = bundle_multimap (map (sub f) sources) (sub f Z) (sub f m).
Proof.
  change (lft (sub_sg f (ordered_tensor_signature sources)) [sub f m; sub f Z] 0 =
    bundle_multimap (map (sub f) sources) (sub f Z) (sub f m)).
  now rewrite ordered_tensor_signature_substitution.
Qed.

Definition tensor_outer_gap s (sources : list tm) := match s with
  | After => length sources
  | Before => 0
  end.

Local Definition bundle_equation_motive s sources Z m :=
  cell Eq (gap_at s) (wk_ty 2 (maps [ordered_tensor_source sources] Z))
    (wk 2 (bundle_multimap sources Z m))
    (bundle_multimap (map (wk 2) sources) (wk 2 Z) (var 1)).

Definition bundle_outer_map_equation s sources Z m n e :=
  con (ordinary_motive (ePt true (tensor_outer_gap s sources) (maps sources Z) m))
    (bundle_equation_motive s sources Z m)
    (refl_at (gap_at s) (maps [ordered_tensor_source sources] Z) (bundle_multimap sources Z m)) [e; n].

Local Lemma bundle_equation_instance s sources Z m n e :
  (bundle_equation_motive s sources Z m)[^[e; n]] =
  cell Eq (gap_at s) (maps [ordered_tensor_source sources] Z)
    (bundle_multimap sources Z m) (bundle_multimap sources Z n).
Proof.
  change (cell Eq (gap_at s) ((wk_ty 2 (maps [ordered_tensor_source sources] Z))[^ [e;n]])
    ((wk 2 (bundle_multimap sources Z m))[! [e;n]])
    ((bundle_multimap (map (wk 2) sources) (wk 2 Z) (var 1))[! [e;n]]) =
    cell Eq (gap_at s) (maps [ordered_tensor_source sources] Z)
      (bundle_multimap sources Z m) (bundle_multimap sources Z n)).
  rewrite bundle_substitution.
  assert (inputs : map (sub (at_ [e;n])) (map (wk 2) sources) = sources).
  { change (sub_args (at_ [e;n]) (wks (length [e;n]) sources) = sources).
    apply point_substitution_cancel_wks. }
  rewrite inputs.
  change (cell Eq (gap_at s) ((wk_ty (length [e;n]) (maps [ordered_tensor_source sources] Z))[^ [e;n]])
    ((wk (length [e;n]) (bundle_multimap sources Z m))[! [e;n]])
    (bundle_multimap sources ((wk (length [e;n]) Z)[! [e;n]]) n) =
    cell Eq (gap_at s) (maps [ordered_tensor_source sources] Z) (bundle_multimap sources Z m) (bundle_multimap sources Z n)).
  now rewrite EqualityCongruenceTyping.cancel_type_weakening, !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem bundle_outer_map_equation_typed Σ Γ s sources Z m n e :
  definitions_ok Σ -> Forall (fun X => derivable Σ (j_tm Γ X star)) sources ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ m (maps sources Z)) -> derivable Σ (j_tm Γ n (maps sources Z)) ->
  derivable Σ (j_tm Γ e (cell Eq (tensor_outer_gap s sources) (maps sources Z) m n)) ->
  derivable Σ (j_tm Γ (bundle_outer_map_equation s sources Z m n e)
    (cell Eq (gap_at s) (maps [ordered_tensor_source sources] Z)
      (bundle_multimap sources Z m) (bundle_multimap sources Z n))).
Proof.
  intros checked source_types Z_type m_type n_type e_type.
  set (B := maps sources Z) in *.
  set (U := maps [ordered_tensor_source sources] Z).
  set (g := tensor_outer_gap s sources).
  set (A := cell Eq g (wk_ty 1 B) (wk 1 m) (var 0)).
  set (D := [A; B]).
  set (identity := refl_at g B m).
  set (C := bundle_equation_motive s sources Z m).
  assert (base : derivable Σ (j_ty Γ B)).
  { apply maps_formation_iff. split; [exact (term_context _ _ _ _ Z_type)|now split]. }
  set (K := Contraction [j_ty Γ B; j_tm Γ m B; j_side (s_gap Eq g B)] D [identity; m]
      (fun X => j_side (s_cells X))).
  assert (row : contracts_to Γ (ePt true g B m) = Some K) by reflexivity.
  assert (prem : Forall (derivable Σ) (premises K)).
  { constructor; [exact base|]. constructor; [exact m_type|]. constructor; [|constructor].
    apply (derive Σ _ []); [apply r_side|constructor]. split; [discriminate|]. unfold g. destruct s; cbn; lia. }
  assert (contracted : telescope_contracts Σ Γ (ePt true g B m) D [identity; m]).
  { exact (telescope_contraction Σ Γ (ePt true g B m) K row prem). }
  destruct (equality_telescope_formation Σ Γ true g B m D [identity; m] checked contracted) as [frame _].
  pose proof (bundle_multimap_typed Σ Γ sources Z m checked source_types Z_type m_type) as m_lift.
  pose proof (bundle_multimap_typed Σ Γ sources Z n checked source_types Z_type n_type) as n_lift.
  change (derivable Σ (j_tm Γ (bundle_multimap sources Z m) U)) in m_lift.
  change (derivable Σ (j_tm Γ (bundle_multimap sources Z n) U)) in n_lift.
  pose proof (Logic.proj2 (term_presupposition Σ Γ _ _ checked m_lift)) as U_formed.
  assert (motive : derivable Σ (j_ty (D ++ Γ) C)).
  { unfold C, bundle_equation_motive. fold U.
    apply reflexivity_cell_formation.
    - now apply SimultaneousWhiskDiskTyping.weaken_type_checked.
    - exact (weaken_typed_term_aligned Σ Γ D _ _ checked frame m_lift).
    - change (derivable Σ (j_tm (D ++ Γ) (bundle_multimap (map (wk 2) sources) (wk 2 Z) (var 1))
        (maps [wk 2 (ordered_tensor_source sources)] (wk 2 Z)))).
      rewrite ordered_tensor_source_weakening. apply bundle_multimap_typed; [exact checked| | |].
      + apply Forall_map. eapply Forall_impl; [|exact source_types]. intros X typed.
        exact (weaken_typed_term_aligned Σ Γ D X star checked frame typed).
      + exact (weaken_typed_term_aligned Σ Γ D Z star checked frame Z_type).
      + exact (variable_derivable Σ (D ++ Γ) 1 B frame eq_refl).
    - split; [discriminate|]. destruct s; cbn; lia. }
  assert (args : derivable Σ (j_args Γ [e;n] D)).
  { unfold D. apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_empty_iff. exact (type_context Σ Γ B base).
      + now rewrite EqualityCongruenceTyping.substitute_empty_type.
    - unfold A. change (derivable Σ (j_tm Γ e
        (cell Eq g ((wk_ty (length [n]) B)[^[n]]) ((wk 1 m)[![n]]) n))).
      now rewrite EqualityCongruenceTyping.cancel_type_weakening, drop_object_weaken. }
  change (derivable Σ (j_tm Γ (con (ordinary_motive (ePt true g B m)) C (refl_at (gap_at s) U (bundle_multimap sources Z m)) [e;n])
    (cell Eq (gap_at s) U (bundle_multimap sources Z m) (bundle_multimap sources Z n)))).
  replace (cell Eq (gap_at s) U (bundle_multimap sources Z m) (bundle_multimap sources Z n)) with (C[^ [e;n]])
    by (unfold C, U; apply bundle_equation_instance).
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact prem|].
  change (Forall (derivable Σ) [j_ty (D ++ Γ) C; j_side (s_cells C);
    j_tm Γ (refl_at (gap_at s) U (bundle_multimap sources Z m)) (C[^ [identity;m]]); j_args Γ [e;n] D]).
  constructor; [exact motive|]. constructor.
  - apply (derive Σ _ []); [apply r_side|constructor]. discriminate.
  - constructor; [|now constructor]. unfold C. rewrite bundle_equation_instance.
    apply (refl_at_typed Σ Γ (gap_at s) U (bundle_multimap sources Z m) (bundle_multimap sources Z m)).
    apply reflexivity_cell_formation; try assumption. split; [discriminate|].
    destruct s; cbn; lia.
Qed.
