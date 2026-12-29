(* Formation and identity of the ordinary morphism telescope of a pullback. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation ConePartsSubstitution ConeSubstitution JudgmentPresentations LiftRenaming
  MorphismTelescopeFormation Presupposition RecordedSignatureFormation RecordedSignatureSyntax
  SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma pullback_operation_entries E S X p q :
  operation_entries (entries (pull_sg E S X p q)).
Proof.
  set (P := pull_sg E S X p q).
  set (A := nth 1 (entries P) carrier).
  set (B := nth 2 (entries P) carrier).
  change (operation_entries (nth 0 (entries P) carrier :: A :: B :: [carrier])).
  apply operation_field_at; [|exact I|exact (operation_ambient_target _ X)|].
  - apply operation_map; [|exact (operation_ambient_target _ S)|].
    + apply operation_map; [now repeat constructor|exact (operation_ambient_target _ E)|].
      constructor; [exact (recorded_carrier_operation_source [] [] [])|constructor].
    + constructor; [exact (recorded_carrier_operation_source [B] [] [])|constructor].
  - constructor; [exact (recorded_carrier_operation_source [A; B] [] [])|constructor].
Qed.

Local Lemma one_at_object_source_self self self' d es A X r σ ones x :
  one_at self d es (Atom A [of_ty X r]) σ ones x =
  one_at self' d es (Atom A [of_ty X r]) σ ones x.
Proof.
  destruct r; cbn [one_at gen_C point_of along sources wk_atom map source_map]; reflexivity.
Qed.

Lemma cone_ones_is_identity es σ :
  carrier_cone es -> length σ = total entry_size es ->
  cone_ones es σ = one_mor Last es σ.
Proof.
  intro shape. revert σ.
  induction shape as [|later A Z shape IH base faces_ gap_]; intros [|x σ] width; try discriminate.
  - reflexivity.
  - set (es := later ++ [carrier]).
    assert (tail_width : length σ = total entry_size es) by now injection width.
    change (one_at no_self Last es (atom_of A [Some 1]) σ (cone_ones es σ) x :: cone_ones es σ =
      one_at self_pull Last es (atom_of A [Some 1]) σ (one_mor Last es σ) x :: one_mor Last es σ).
    pose proof (IH σ tail_width) as same_tail. fold es in same_tail.
    rewrite same_tail.
    assert (atom : atom_of A [Some 1] = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
    { unfold atom_of, inputs. now rewrite base. }
    rewrite atom, (one_at_object_source_self no_self self_pull). reflexivity.
Qed.

Lemma pullback_identity_morphism Σ Γ E S X p q :
  definitions_ok Σ ->
  last_signature_over Σ Γ (entries (pull_sg E S X p q)) ->
  let P := pull_sg E S X p q in let υ := gens P in
  let T := mor_ctx P υ υ (one_mor Last (entries P) υ) in
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ (cone_ones (entries P) υ) T).
Proof.
  intros registry signature P υ T.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as actual.
  apply signature_over_iff in signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (operation_morphism_context_and_identity Σ registry _ (pullback_operation_entries E S X p q))
    as [context identity].
  change (derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ))) in formed.
  change (derivable Σ (j_args Γ υ (sg_ctx (entries P)))) in actual.
  rewrite cone_ones_is_identity by (apply pull_signature_carrier_cone || reflexivity).
  split; [exact (context Γ Last υ υ formed actual actual)|exact (identity Γ Last υ formed actual)].
Qed.


Lemma pullback_endomorphism_arguments Σ Γ E S X p q h0 h1 h2 h3 :
  definitions_ok Σ -> last_signature_over Σ Γ (entries (pull_sg E S X p q)) ->
  let P := pull_sg E S X p q in let σ := gens P in
  let ones := one_mor Last (entries P) σ in
  derivable Σ (j_tm Γ h0 (mor_ty Last (entries P) 0 σ σ [] ones)) ->
  derivable Σ (j_tm Γ h1 (mor_ty Last (entries P) 1 σ σ [h0] ones)) ->
  derivable Σ (j_tm Γ h2 (mor_ty Last (entries P) 2 σ σ [h1; h0] ones)) ->
  derivable Σ (j_tm Γ h3 (mor_ty Last (entries P) 3 σ σ [h2; h1; h0] ones)) ->
  derivable Σ (j_args Γ [h3; h2; h1; h0] (mor_ctx P σ σ ones)).
Proof.
  intros registry signature P σ ones h0_typed h1_typed h2_typed h3_typed.
  apply signature_over_iff in signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as formed.
  destruct (operation_signature_scopes Σ Γ Last _ registry (pullback_operation_entries E S X p q) formed)
    as (placed & scope & display).
  assert (instantiate : forall j h, j < 4 -> length h = j ->
    (numbered_morphism_type P σ σ ones j)[^ h] = mor_ty Last (entries P) j σ σ h ones).
  { intros j h bound width. unfold numbered_morphism_type.
    change (dir_of P) with Last. change P with (Sg Last (entries P)) at 1.
    apply (instantiate_indexed_morphism_type (length Γ)) ; try assumption;
      try (change (j < 4); exact bound); try reflexivity.
  }
  change (derivable Σ (j_args Γ [h3; h2; h1; h0] (morphism_prefix P σ σ ones 4))).
  repeat rewrite morphism_prefix_extend.
  change (morphism_prefix P σ σ ones 0) with ([] : list ty).
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h3_typed].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h2_typed].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h1_typed].
  apply arguments_ext_iff. split; [|rewrite instantiate by (cbn [length]; lia); exact h0_typed].
  apply arguments_empty_iff. exact (term_context _ _ _ _ h0_typed).
Qed.

Local Lemma unary_carried_self self self' es A X r σ τ h x :
  carried self Last es (Atom A [of_ty X r]) σ τ h (one_mor Last es σ) x =
  con (ordinary_motive (eMor (Sg Last es) σ))
    (gen_C self' Last es (Atom A [of_ty X r]) σ (one_mor Last es σ))
    (point_of self' Last es (Atom A [of_ty X r]) σ (one_mor Last es σ) x) (h ++ τ).
Proof.
  destruct r; cbn [carried gen_C point_of along sources wk_atom map source_map]; reflexivity.
Qed.

Lemma carrier_cone_morphism_comparison newer arguments later A Z x σ y τ h :
  length arguments = length newer ->
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let P := Sg Last (newer ++ field A [Some 1] :: es) in
  let H := pre (last σ (var 0)) (last h (var 0)) (Cel (view (A[^ τ])) y) in
  comp_at self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) x y =
  eqT (ty_of (hom_of H)) (carried_ (part_at P (arguments ++ x :: σ) (length es)) (h ++ τ)) (term H).
Proof.
  intros arguments_size shape base σ_size h_size es P H.
  unfold comp_at. unfold P.
  rewrite part_at_from_suffix by exact arguments_size.
  assert (along_eq : along self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) y = H).
  { now apply along_from_carrier with (Z := Z). }
  rewrite along_eq. f_equal.
  assert (σ_width : length σ = total entry_size es).
  { unfold es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
  unfold part_at.
  change (length (entries (Sg Last (field A [Some 1] :: es)))) with (S (length es)).
  replace (S (length es) - length es) with 1 by lia.
  cbn [entries Nat.sub nth skipn carried_].
  rewrite cone_ones_is_identity by assumption.
  assert (atom : atom_of A [Some 1] = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold atom_of, inputs. now rewrite base. }
  rewrite atom.
  exact (unary_carried_self self_pull no_self es A (var (total entry_size later)) (Some 1) σ τ h x).
Qed.
