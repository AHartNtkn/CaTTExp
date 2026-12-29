(* The free arrow and its three cells, over every formed ambient context. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma arrow_field_ok es i A :
  closed es -> of_maps A -> base_type A = ([], var i) ->
  carrier_at es i -> el_of es (target_of A) = None ->
  entry_ok FirstOnly [] [] None es (field A []).
Proof.
  intros closed_es map_base shape at_carrier no_el. apply ok_field; try assumption.
  - rewrite shape. constructor.
  - rewrite shape. cbn [fst snd]. now apply between_first.
  - now rewrite no_el.
Qed.

Local Lemma arrow_signature_placed : first_or_last arrow_sg.
Proof.
  apply ordinary_signature, placed_sg.
  - repeat apply more_entries.
    + constructor.
    + now constructor.
    + apply (arrow_field_ok _ 0); try exact I; try reflexivity.
      exact (carrier_at_prefix [] []).
    + apply (arrow_field_ok _ 1); try exact I; try reflexivity; try (split; reflexivity).
      exact (carrier_at_prefix [field (maps [] (var 0)) []] []).
    + apply (arrow_field_ok _ 2); try exact I; try reflexivity; try (split; reflexivity).
      exact (carrier_at_prefix [field (maps [] (var 1)) []; field (maps [] (var 0)) []] []).
  - repeat constructor.
  - repeat split.
Qed.

Local Lemma arrow_object_context Σ Γ :
  derivable Σ (j_ctx Γ) -> derivable Σ (j_ctx (star :: Γ)).
Proof.
  intros ctx. eapply derive; [apply r_ext|].
  constructor; [eapply derive; [apply r_star|now constructor]|constructor].
Qed.

Local Lemma arrow_nullary_map_formed Σ Γ i :
  derivable Σ (j_ctx Γ) -> nth_error Γ i = Some star ->
  derivable Σ (j_ty Γ (maps [] (var i))).
Proof.
  intros ctx lookup. eapply derive; [apply r_maps|].
  constructor; [exact ctx|]. constructor; [|constructor].
  now apply (variable_derivable Σ Γ i star).
Qed.

Lemma arrow_signature_formed Σ Γ :
  derivable Σ (j_ctx Γ) -> first_signature_over Σ Γ (entries arrow_sg).
Proof.
  intros ctx. constructor; [exact arrow_signature_placed|].
  change (Forall (derivable Σ) [j_ctx
    (cell To 0 (maps [] (var 2)) (var 1) (var 0) ::
      maps [] (var 1) :: maps [] (var 0) :: star :: Γ)]).
  assert (object : derivable Σ (j_ctx (star :: Γ))) by now apply arrow_object_context.
  assert (source : derivable Σ (j_ctx (maps [] (var 0) :: star :: Γ))).
  { eapply derive; [apply r_ext|]. constructor; [|constructor].
    now apply arrow_nullary_map_formed. }
  assert (endpoints : derivable Σ (j_ctx (maps [] (var 1) :: maps [] (var 0) :: star :: Γ))).
  { eapply derive; [apply r_ext|]. constructor; [|constructor].
    now apply arrow_nullary_map_formed. }
  constructor; [|constructor]. eapply derive; [apply r_ext|]. constructor; [|constructor].
  eapply derive; [apply r_cell|].
  constructor; [now apply arrow_nullary_map_formed|].
  constructor; [now apply (variable_derivable Σ _ 1 (maps [] (var 0)))|].
  constructor; [now apply (variable_derivable Σ _ 0 (maps [] (var 1)))|].
  constructor; [eapply derive; [apply r_side; split; [exact (fun _ => I)|lia]|constructor]|constructor].
Qed.

Theorem free_arrow_typed Σ Γ :
  derivable Σ (j_ctx Γ) ->
  derivable Σ (j_tm Γ I_ star) /\
  (forall b, derivable Σ (j_tm Γ (Iend b) (maps [] I_))) /\
  derivable Σ (j_tm Γ Iarr (cell To 0 (maps [] I_) (Iend false) (Iend true))).
Proof.
  intros ctx. pose proof (arrow_signature_formed Σ Γ ctx) as signature.
  pose proof (generated_structure_typed Σ Γ First _ signature) as components.
  change (derivable Σ (j_args Γ [Iarr; Iend true; Iend false; I_]
    [cell To 0 (maps [] (var 2)) (var 1) (var 0); maps [] (var 1); maps [] (var 0); star]))
    in components.
  apply arguments_ext_iff in components as [components arrow].
  apply arguments_ext_iff in components as [components finish].
  apply arguments_ext_iff in components as [components start].
  apply arguments_ext_iff in components as [_ object].
  split; [exact object|]. split; [intros []; assumption|exact arrow].
Qed.
