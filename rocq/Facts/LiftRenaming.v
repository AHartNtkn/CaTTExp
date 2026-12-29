(* The lift term rule under placement, signature entry types and substitution of each ordinary cut atom. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import LiftComponentSubstitution LiftAtomSubstitution LiftSignatureSubstitution
  SignatureContextSubstitution SignaturePremiseRenaming SignatureInversePremises GeneratorRenaming
  PlacesAmbientSyntax SourceSubstitution StructureSourceSubstitution TypingScope ScopeTraversal
  RenamingInduction TypedRenaming SubstitutionJudgment RuleWidths.
From Stdlib Require Import Lia.

Definition lift_result_type P s i :=
  let '(σ, τ) := match dir_of P with First => (gens P, s) | Last => (s, gens P) end in
  mor_ty (dir_of P) (entries P) i σ τ (lifts P s i)
    (one_mor (dir_of P) (entries P) σ).

Local Lemma gens_substitution f P : sub_args f (gens P) = gens (sub_sg f P).
Proof.
  unfold gens, sub_args. rewrite substituted_signature_entry_size, map_map.
  apply map_ext. reflexivity.
Qed.

Local Lemma lifts_substitution f P s i :
  sub_args f (lifts P s i) = lifts (sub_sg f P) (sub_args f s) i.
Proof. unfold lifts, sub_args. rewrite map_map. apply map_ext. reflexivity. Qed.

Local Lemma gens_length P : length (gens P) = sg_size P.
Proof. unfold gens. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma lifts_length P s i : length (lifts P s i) = i.
Proof. unfold lifts. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma lift_direction_substitution f P : dir_of (sub_sg f P) = dir_of P.
Proof. now destruct P. Qed.

Local Lemma lift_pair_result_substitution n f m d es i σ τ h {bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  signature_cut_atoms_substitution f es -> i < total mor_size es ->
  length σ = total entry_size es -> length τ = total entry_size es -> length h = i ->
  sub_ty f (mor_ty d es i σ τ h (one_mor d es σ)) =
  mor_ty d (substitute_entries f es) i (sub_args f σ) (sub_args f τ) (sub_args f h)
    (one_mor d (substitute_entries f es) (sub_args f σ)).
Proof.
  intros placed signature context atoms index σ_width τ_width h_width.
  rewrite (mor_ty_checked_substitution n f m d es i σ τ h (one_mor d es σ) (bz := bz))
    by (try assumption; apply one_mor_length).
  rewrite (one_mor_checked_substitution n f m d es σ (bz := bz)) by assumption.
  reflexivity.
Qed.

Theorem lift_result_substitution n f d es s i :
  first_or_last (Sg d es) -> scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  signature_cut_atoms_substitution f es ->
  length s = sg_size (Sg d es) -> i < sg_mor (Sg d es) ->
  sub_ty f (lift_result_type (Sg d es) s i) =
  lift_result_type (sub_sg f (Sg d es)) (sub_args f s) i.
Proof.
  intros placement signature context atoms s_width i_bound.
  destruct (first_or_last_entries _ placement) as [bz entries_ok].
  pose proof (gens_length (Sg d es)) as gen_width.
  pose proof (lifts_length (Sg d es) s i) as lift_width.
  unfold lift_result_type.
  rewrite lift_direction_substitution, substitute_entries_direction.
  rewrite <- gens_substitution, <- lifts_substitution.
  destruct d; cbn [dir_of entries].
  all: eapply (lift_pair_result_substitution n f); try eassumption.
Qed.

Lemma signature_cut_atoms_from_parts_and_sources f d es :
  (forall before e tail, es = before ++ e :: tail -> entry_parts_substitution f d e tail) ->
  (forall before e tail j, es = before ++ e :: tail ->
    e <> carrier -> mor_size e <= 2 -> j < mor_size e ->
    part_sources (substitute_entries f tail) (sub_entry (up_sub (total entry_size tail) f) e) j =
    map (substitute_source (up_sub (j + total entry_size tail) f)) (part_sources tail e j)) ->
  signature_cut_atoms_substitution f es.
Proof.
  intros parts sources before e tail j shape noncarrier ordinary index.
  apply cut_atom_substitution_from_parts; [exact ordinary|exact index| |].
  - pose proof (parts before e tail shape j (component_entry_index e j index)) as image.
    rewrite substitute_entries_direction in image.
    rewrite (sub_ty_agree_globally _ _ _ (up_sub_nested f j (total entry_size tail))) in image.
    exact image.
  - now apply (sources before).
Qed.

Local Lemma lift_row Σ Ω P s i :
  rule_tm Σ Ω (lft P s i) =
  if i <? sg_mor P then
    Some (j_side (s_signature P) :: sg_ok Ω P ++ [j_args Ω s (sg_ctx (entries P))], lift_result_type P s i)
  else None.
Proof.
  cbn [rule_tm]. unfold lift_result_type. destruct (i <? sg_mor P); [now destruct (dir_of P)|reflexivity].
Qed.

Theorem rename_lift_from_checked_signature Σ Ω d es s i A ps :
  definitions_ok Σ ->
  rule_tm Σ Ω (lft (Sg d es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  (forall ρ before e tail, es = before ++ e :: tail ->
    entry_parts_substitution (fun j => var (ρ j)) d e tail) ->
  (forall ρ, signature_cut_atoms_substitution (fun j => var (ρ j)) es) ->
  (forall ρ, first_or_last (Sg d es) -> first_or_last (sub_sg (fun j => var (ρ j)) (Sg d es))) ->
  renaming_preserves_at Σ (j_tm Ω (lft (Sg d es) s i) A).
Proof.
  intros checked table premises IH parts atoms placement Γ Δ F ρ shape typed.
  set (P := Sg d es) in *.
  assert (original : derivable Σ (j_tm Ω (lft P s i) A)).
  { eapply derive; [apply r_tm; exact table | exact premises]. }
  pose proof (checked_term_scope Σ checked Ω (lft P s i) A original) as [_ [[signature _] _]].
  rewrite lift_row in table.
  destruct (i <? sg_mor P) eqn:bound; [|discriminate].
  injection table as <- <-.
  pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv premises)) as side.
  change (first_or_last P) in side.
  apply Forall_cons_iff in premises as [_ premises].
  change (Forall (derivable Σ) (sg_ok Ω P ++ [j_args Ω s (sg_ctx es)])) in premises.
  apply Forall_app in premises as [premises args].
  apply Forall_cons_iff in IH as [_ IH].
  change (Forall (renaming_preserves_at Σ) (sg_ok Ω P ++ [j_args Ω s (sg_ctx es)])) in IH.
  apply Forall_app in IH as [signature_IH args_IH].
  pose proof (checked_context_scope Σ checked _ (Forall_inv premises)) as context.
  change (scoped_ctx 0 (sg_ctx es ++ Ω)) in context.
  apply scoped_ctx_app in context as [context _]. rewrite Nat.add_0_r in context.
  pose proof (arguments_length Σ Ω s (sg_ctx es) (Forall_inv args)) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size P) in width.
  set (target := ren_prefix ρ F ++ Δ).
  set (lifted := up_ren (length F) ρ).
  set (f := fun j => var (lifted j)).
  pose proof (placement lifted side) as placed_image.
  pose proof (signature_context_action_from_parts f d es (parts lifted)) as contexts.
  assert (entries_commute : signature_entry_action f d es).
  { destruct (first_or_last_entries _ side) as [bz entries_ok].
    exact (signature_entry_action_from_checked_entries f d _ [] [] bz _ entries_ok). }
  change (derivable Σ (j_tm target (ren lifted (lft P s i)) (ren_ty lifted (lift_result_type P s i)))).
  rewrite ren_tm_as_sub, ren_ty_as_sub.
  change (derivable Σ (j_tm target (sub f (lft P s i)) (sub_ty f (lift_result_type (Sg d es) s i)))).
  rewrite (lift_result_substitution (length Ω) f d es s i side signature context (atoms lifted) width
    (Logic.proj1 (Nat.ltb_lt _ _) bound)).
  change (derivable Σ (j_tm target (lft (sub_sg f P) (sub_args f s) i)
    (lift_result_type (sub_sg f P) (sub_args f s) i))).
  eapply derive.
  - apply r_tm. rewrite lift_row.
    rewrite substituted_signature_mor_size, bound. reflexivity.
  - constructor.
    + eapply derive; [apply r_side; exact placed_image|constructor].
    + apply Forall_app. split.
      * exact (rename_signature_ok Σ Ω Γ Δ F ρ d es shape typed contexts entries_commute signature_IH).
      * constructor; [|constructor].
        pose proof (Forall_inv args_IH Γ Δ F ρ shape typed) as renamed_args.
        change (derivable Σ (j_args target (ren_args lifted s) (sub_ctx f (sg_ctx es)))) in renamed_args.
        rewrite ren_args_as_sub_args, <- (contexts [] es eq_refl) in renamed_args.
        exact renamed_args.
Qed.
