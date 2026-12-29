(* Inverse-data premises for cells over an El entry. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SignaturePremiseRenaming SignatureFamilyPremises
  PlacesAmbientSyntax PlacesAmbientFamilies ConeSubstitution NamedTermSubstitution PullConeSubstitution SourceSubstitution
  GeneratorRenaming RenamingInduction SignatureContextSubstitution PlacesAmbientTransportInputs.

Local Lemma el_of_parts_fixed f es i F : el_of es i = Some F ->
  sub (up_sub (total entry_size es) f) (fam_total F) = fam_total F /\
  sub (up_sub (total entry_size es) f) (fam_map F) = fam_map F.
Proof.
  intros found. set (env := up_sub (total entry_size es) f).
  destruct (protected_el_substitution f es i F found) as [_ stable].
  pose proof (el_of_fibration_width es i F found (var 0)) as widths.
  destruct (value_projections_substitution env (itself (var 0) F) widths) as [first second].
  change (fam_total (sub_fam env F) = sub env (fam_total F)) in first.
  change (fam_map (sub_fam env F) = sub env (fam_map F)) in second.
  fold env in stable. rewrite stable in first, second. split; symmetry; assumption.
Qed.

(* A missing face uses zero as its fallback variable. *)
Local Lemma map_first_faces f H : sub f (var 0) = var 0 ->
  src (sub_hom f H) 0 = sub f (src H 0) /\ tgt (sub_hom f H) 0 = sub f (tgt H 0).
Proof.
  destruct H as [domain g [|[[k x] y] fs]]; intros stable.
  - change (var 0 = sub f (var 0) /\ var 0 = sub f (var 0)). now rewrite stable.
  - now split.
Qed.

Lemma subst_into_pull f E S_ X p u W e x i :
  sub f (into_pull E S_ X p u W e x i) =
  into_pull (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u)
    (sub f W) (sub f e) (sub f x) (sub f i).
Proof.
  unfold into_pull. cbn [sub tr_tm map]. fold sub sub_sg. now rewrite subst_pull_sg.
Qed.

Theorem value_map_substitution_for_el f d es w c F :
  el_of es (target_of (fst (fst (declared es)))) = Some F ->
  let env := up_sub (total entry_size es) f in
  value_map (entries (sub_sg f (Sg d es))) (sub env w) (sub env c) =
  let '(P, Q, m) := value_map es w c in (sub env P, sub env Q, sub env m).
Proof.
  intros family env.
  assert (positive : 0 < total entry_size es).
  { destruct (Nat.lt_ge_cases (target_of (fst (fst (declared es))))
      (total entry_size es)) as [inside|outside]; [lia|].
    rewrite (el_of_outside _ _ outside) in family. discriminate. }
  pose proof (up_sub_keeps _ f 0 positive) as zero.
  change (sub env (var 0) = var 0) in zero.
  pose proof (el_of_parts_fixed f es _ F family) as [fixed_total fixed_map].
  fold env in fixed_total, fixed_map.
  unfold value_map. rewrite substitute_entries_direction, declared_substituted_entries. cbn [entries].
  destruct (declared es) as [[A records] place] eqn:decl. cbn [fst] in family.
  cbn beta iota zeta. unfold target_fam. rewrite target_el_of_substituted_entries, family.
  fold env. rewrite view_substitution.
  rewrite (PlacesAmbientTransportInputs.sub_hom_initial_inputs env (view A) zero),
    (PlacesAmbientTransportInputs.sub_hom_output env (view A) zero).
  destruct (map_first_faces env (view A) zero) as [source target]. rewrite source, target.
  destruct F as [v s G|V]; try (destruct v).
  all: unfold pull.
  all: now rewrite !subst_into_pull, !subst_pull_part, fixed_total, fixed_map.
Qed.

Lemma checked_inverse_premises_substitution f d m vis hid bz es e :
  entry_ok m vis hid bz es e -> inverse_premises_substitution f d e es.
Proof.
  intros checked. destruct e; try solve [now apply inverse_premises_empty_substitution].
  destruct i as [|i2 [|i1 [|extra rest]]]; try solve [apply inverse_premises_empty_substitution; discriminate].
  apply inverse_premises_pair_substitution.
  inversion checked; subst.
  match goal with
  | declaration : fst (fst (declared es)) = cell ?k ?g ?A ?t ?u,
    found : el_of es (target_of ?A) = Some ?F |- _ =>
    eapply value_map_substitution_for_el;
    rewrite declaration; exact found
  end.
Qed.

Local Lemma suffix_entry_ok m vis hid bz es before e tail :
  all_entries m vis hid bz es -> es = before ++ e :: tail ->
  entry_ok m vis hid bz tail e.
Proof.
  revert es. induction before as [|x before IH]; intros es checked shape; subst es.
  - now inversion checked.
  - inversion checked; subst. eapply IH; [eassumption|reflexivity].
Qed.

Theorem signature_entry_action_from_checked_entries f d m vis hid bz es :
  all_entries m vis hid bz es -> signature_entry_action f d es.
Proof.
  intros checked before e tail shape. apply entry_premises_from_families_and_inverses.
  - eapply entry_fibration_widths. exact (suffix_entry_ok m vis hid bz es before e tail checked shape).
  - eapply checked_inverse_premises_substitution.
    exact (suffix_entry_ok m vis hid bz es before e tail checked shape).
Qed.

Theorem rename_generator_from_checked_signature Σ Ω d es i A ps :
  rule_tm Σ Ω (gen (Sg d es) i) = Some (ps, A) ->
  Forall (renaming_preserves_at Σ) ps ->
  (forall ρ before e tail, es = before ++ e :: tail ->
    entry_parts_substitution (fun j => var (ρ j)) d e tail) ->
  (forall ρ, first_or_last (Sg d es) -> first_or_last (sub_sg (fun j => var (ρ j)) (Sg d es))) ->
  renaming_preserves_at Σ (j_tm Ω (gen (Sg d es) i) A).
Proof.
  intros row premises parts placement.
  assert (checked : first_or_last (Sg d es)).
  { cbn [rule_tm] in row. destruct (i <? sg_size (Sg d es)); [|discriminate].
    injection row as <- _.
    exact (derivable_side_holds Σ (s_signature (Sg d es)) (Forall_inv premises)). }
  apply (rename_generator_at Σ Ω d es i A ps); [exact row|exact premises| | |exact placement].
  - intros ρ. apply signature_context_action_from_parts, parts.
  - intros ρ. eapply (signature_entry_action_from_checked_entries _ d _ [] [] None).
    unfold first_or_last in checked. inversion checked. eassumption.
Qed.
