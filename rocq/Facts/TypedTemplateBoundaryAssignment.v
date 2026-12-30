(* The compact template endpoints and the displayed substituted endpoints
   have corresponding values under the composed generator assignment. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedValueRenaming CoherenceDomain CoherenceValueRenaming CompleteSubstitution ContractedArgumentShape
  ContractionChecks ContractionValueAlignment ContractionValueExistence FiniteSubstitution
  ImageAssociativity MapPreservingImageAssignment OperationFreeTyping PlanarCellImage PlanarImageFunctor
  PlanarMapSubstitution PlanarRenamingAssignment PlanarSemanticAction Presupposition
  RenamingSyntax SemanticTemplateBoundary Substitution SubstitutionInduction SubstitutionJudgment TypedArgumentCertificates
  TypedAssignedValues TypedPlanarMapValues TypedRenaming TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Section CompactBoundary.
Context (Σ : list opaque) (Θ Δ Γ : list ty) (s : list tm) (st : state) (ρ : nat -> nat)
  (v : nat -> list gcell).
Local Abbreviation D := (tyat Δ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation K := (now Θ st).
Local Abbreviation xs := (seq 0 (length Δ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation κ := (kappa st).
Local Abbreviation f := (at_ s).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation target_assignment := (compose_image_assignment v (planar_renaming_values D ρ)).
Context (checked : definitions_ok Σ) (contracted : ct Θ st)
  (free_context : Forall operation_free_ty Θ)
  (substitution : derivable Σ (j_sub Γ s Θ)) (free_s : Forall operation_free s)
  (source : pasting D xs) (target : pasting E ys).
Context (domain : Permutation (map ρ xs) (rest st))
  (lookup : forall c, In c xs -> K (ρ c) = ren_ty ρ (D c)).
Context (assignment : planar_assignment K E (rest st) ys rho v)
  (arguments : forall c, In c (rest st) -> assigned_value_of E ys (f c) (v c)).
Local Abbreviation renames :=
  (planar_renaming_assignment D K xs (rest st) ρ source (seq_NoDup _ _) lookup domain).
Local Abbreviation composed :=
  (certified_assignment_compose D K E xs (rest st) ys ρ rho
    (planar_renaming_values D ρ) v source renames assignment).
Local Abbreviation generators :=
  (map_preserving_generators K (rest st) E ys rho v
    (planar_assignment_maps K E (rest st) ys rho v assignment)).

Local Lemma named_compact_value (formed : derivable Σ (j_ctx Δ)) c :
  In c xs -> value_of D xs (var c) (planar_identity_assignment D c).
Proof.
  intro declared.
  apply in_seq in declared as [_ within].
  assert (typed_var : derivable Σ (j_tm Δ (var c) (D c))).
  { unfold tyat. destruct (nth_error Δ c) as [B|] eqn:found;
      [exact (variable_derivable Σ Δ c B formed found)|now apply nth_error_Some in within]. }
  destruct (typed_operation_free_assigned_value Σ Δ (var c) (D c)
    checked source typed_var (free_var c)) as (z & assigned & _).
  apply assigned_value_is_value in assigned.
  inversion assigned as [D' xs' X known object|D' xs' c' ins out known inputs result base directed|]; subst.
  - unfold planar_identity_assignment. now rewrite object.
  - destruct (planar_identity_on_declarations D xs) as [_ named].
    now rewrite (named c ins out known base directed).
Qed.

Local Lemma composite_on_compact_name (formed : derivable Σ (j_ctx Δ)) c :
  In c xs -> target_assignment c = v (ρ c).
Proof.
  intro declared.
  pose proof (assigned_value_rename D K xs (rest st) ρ domain lookup (var c)
    (planar_identity_assignment D c)
    (assigned_variable D xs c _ (named_compact_value formed c declared))) as renamed.
  apply assigned_value_is_value in renamed.
  change (value_of K (rest st) (var (ρ c)) (planar_renaming_values D ρ c)) in renamed.
  unfold compose_image_assignment.
  exact (variable_value_image K E (rest st) ys rho v (ρ c) _ (Logic.proj2 contracted) generators renamed).
Qed.

Local Lemma composed_values (formed : derivable Σ (j_ctx Δ)) :
  forall c, In c xs -> assigned_value_of E ys (f (ρ c)) (target_assignment c).
Proof.
  intros c declared. rewrite composite_on_compact_name by assumption.
  apply arguments. apply (Permutation_in _ domain). now apply in_map.
Qed.

Local Lemma typed_arguments_identify_contracted_equalities :
  argument_values_identify_equalities Θ E ys f.
Proof.
  apply TypedArgumentCertificates.argument_equalities.
  intros c bound.
  apply (typed_operation_free_assigned_value Σ Γ); try assumption.
  - destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
    unfold tyat. destruct (nth_error Θ c) as [A|] eqn:found;
      [exact (images c A found)|now apply nth_error_Some in bound].
  - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_s bound).
Qed.

Theorem compact_endpoint_value_image B A t u :
  derivable Σ (j_tm Δ t B) -> operation_free t ->
  derivable Σ (j_tm Θ u A) -> operation_free u ->
  sub κ u = ren ρ t ->
  template_value_image Δ Γ target_assignment t (sub f u).
Proof.
  intros typed_t free_t typed_u free_u identifies a b old_value new_value.
  pose proof (term_context Σ Δ t B typed_t) as formed.
  destruct (typed_operation_free_assigned_value Σ Δ t B checked source typed_t free_t)
    as (z & assigned_t & _).
  destruct (assigned_value_image_substitution_closed D E xs ys (fun c => rho (ρ c))
    target_assignment (fun c => f (ρ c)) t z source
    (map_preserving_generators D xs E ys _ _ (planar_assignment_maps _ _ _ _ _ _ composed))
    (composed_values formed) assigned_t) as (w & transported & row).
  apply assigned_value_is_value in transported.
  assert (same_term : sub (fun c => f (ρ c)) t = sub f (sub κ u)).
  { rewrite identifies, ren_tm_as_sub.
    symmetry. now apply sub_tm_comp. }
  rewrite same_term in transported.
  pose proof (typed_contraction_factors_endpoint_values Σ Γ Θ s st u checked free_context target substitution free_s
    typed_arguments_identify_contracted_equalities (Logic.proj1 (Logic.proj1 contracted))) as alignment.
  destruct (Logic.proj1 alignment w transported) as (q & q_value & transfer).
  pose proof (substitute_complete_term Σ checked Θ Γ s u A substitution typed_u) as typed_image.
  assert (free_image : operation_free (sub f u)).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact free_u].
    exact (ContractionValueAlignment.operation_free_declared_arguments s free_s). }
  transitivity q.
  - exact (typed_operation_free_value_unique Σ Γ _ _ E ys b q checked typed_image free_image new_value q_value).
  - transitivity w; [now symmetry|].
    transitivity (flat_map (image target_assignment) z); [now symmetry|].
    apply Permutation_flat_map.
    exact (typed_operation_free_value_unique Σ Δ t B D xs z a checked typed_t free_t
      (assigned_value_is_value _ _ _ _ assigned_t) old_value).
Qed.

Theorem compact_annotation_value_image B A :
  derivable Σ (j_ty Δ B) -> operation_free_ty B ->
  derivable Σ (j_ty Θ A) -> operation_free_ty A ->
  sub_ty κ A = ren_ty ρ B ->
  template_annotation_image Δ Γ target_assignment B (sub_ty f A).
Proof.
  revert B. induction A as [|ins out|k g A IH a b]; intros B typed_B free_B typed_A free_A coordinates.
  - destruct B; try discriminate. exact I.
  - destruct B; try discriminate. exact I.
  - destruct B as [| |k' g' B l r]; try discriminate.
    change (cell k g (sub_ty κ A) (sub κ a) (sub κ b) = cell k' g' (ren_ty ρ B) (ren ρ l) (ren ρ r)) in coordinates.
    injection coordinates as <- <- base left right.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed_A) as (a_typed & b_typed).
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed_B) as (l_typed & r_typed).
    pose proof (OperationFreeTyping.cell_type_base_formed _ _ _ _ _ _ _ typed_A) as typed_A0.
    pose proof (OperationFreeTyping.cell_type_base_formed _ _ _ _ _ _ _ typed_B) as typed_B0.
    inversion free_A as [| |? ? ? ? ? free_A0 free_a free_b]; subst.
    inversion free_B as [| |? ? ? ? ? free_B0 free_l free_r]; subst.
    change (k = k /\ g = g /\ template_annotation_image Δ Γ target_assignment B (sub_ty f A) /\
      template_value_image Δ Γ target_assignment l (sub f a) /\ template_value_image Δ Γ target_assignment r (sub f b)).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + exact (IH B typed_B0 free_B0 typed_A0 free_A0 base).
    + split.
      * exact (compact_endpoint_value_image B A l a l_typed free_l a_typed free_a left).
      * exact (compact_endpoint_value_image B A r b r_typed free_r b_typed free_b right).
Qed.

Theorem compact_annotation_base_image B A ins out :
  derivable Σ (j_ty Θ A) -> operation_free_ty A ->
  sub_ty κ A = ren_ty ρ B ->
  base_of (view B) = Some (map var ins, var out) ->
  base_of (view (sub_ty f A)) =
    Some (map var (map (fun i => rho (ρ i)) ins), var (rho (ρ out))).
Proof.
  intros typed free coordinates profile.
  pose proof (TypedPlanarMapValues.typed_arguments_solve_object_equalities Σ Γ Θ s
    target substitution free_s) as solve.
  assert (sparse_profile :
    base_of (view (sub_ty κ A)) = Some (map var (map ρ ins), var (ρ out))).
  { rewrite coordinates, CoherenceValueRenaming.rename_view. cbn [base_of].
    rewrite profile. cbn [option_map]. now rewrite CoherenceValueRenaming.rename_var_list. }
  destruct (contracted_type_base Σ Γ Θ s st A (map ρ ins) (ρ out)
    (substitution_target Σ Γ s Θ substitution) free_context typed free substitution free_s
    (Logic.proj1 (Logic.proj1 contracted)) solve sparse_profile) as (_ & _ & image).
  now rewrite (map_map ρ rho ins) in image.
Qed.
End CompactBoundary.

Section ArgumentRows.
Context (Σ : list opaque) (Θ Δ Γ : list ty) (s : list tm) (st : state) (ρ : nat -> nat).
Local Abbreviation D := (tyat Δ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation K := (now Θ st).
Local Abbreviation xs := (seq 0 (length Δ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation val v := (compose_image_assignment v (planar_renaming_values D ρ)).
Context (checked : definitions_ok Σ) (contracted : ct Θ st)
  (free_context : Forall operation_free_ty Θ)
  (substitution : derivable Σ (j_sub Γ s Θ)) (free_s : Forall operation_free s)
  (source : pasting D xs) (target : pasting E ys)
  (domain : Permutation (map ρ xs) (rest st))
  (lookup : forall c, In c xs -> K (ρ c) = ren_ty ρ (D c)).

Local Lemma annotation_image_permutation v v' B C :
  (forall c, In c xs -> Permutation (v c) (v' c)) ->
  template_annotation_image Δ Γ v B C ->
  template_annotation_image Δ Γ v' B C.
Proof.
  intros images.
  assert (term_image : forall t u, template_value_image Δ Γ v t u ->
      template_value_image Δ Γ v' t u).
  { intros t u found a b xa yb. etransitivity; [exact (found a b xa yb)|].
    apply (image_chain_permutation xs); [exact (Logic.proj1 values_supported _ _ _ _ xa)|reflexivity|exact images]. }
  revert C. induction B as [|ins out|k g B IH l r]; intros []; cbn; try tauto.
  intros (kind & gap & lower & left & right).
  split; [exact kind|]. split; [exact gap|]. split; [now apply IH|].
  split; now apply term_image.
Qed.

Theorem compact_annotation_from_argument_rows v B A :
  planar_assignment K E (rest st) ys rho v ->
  (forall c, In c (rest st) -> exists raw,
    value_of E ys (at_ s c) raw /\ Permutation (v c) raw) ->
  derivable Σ (j_ty Δ B) -> operation_free_ty B ->
  derivable Σ (j_ty Θ A) -> operation_free_ty A ->
  sub_ty (kappa st) A = ren_ty ρ B ->
  template_annotation_image Δ Γ (val v) B (sub_ty (at_ s) A).
Proof.
  intros assignment each typed_B free_B typed_A free_A renamed.
  destruct (complete_substitution_action Σ Θ Γ s substitution) as (formed & _ & typed_images).
  assert (typed_argument : forall c, c < length Θ ->
    derivable Σ (j_tm Γ (at_ s c) (sub_ty (at_ s) (tyat Θ c)))).
  { intros c bound. unfold tyat. destruct (nth_error Θ c) as [C|] eqn:found.
    - exact (typed_images c C found).
    - now apply nth_error_Some in bound. }
  assert (arguments : forall c, c < length Θ -> exists z,
    assigned_value_of E ys (at_ s c) z /\ typed_value_at E ys (sub_ty (at_ s) (tyat Θ c)) z).
  { intros c bound. apply (typed_operation_free_assigned_value Σ Γ); try assumption.
    - now apply typed_argument.
    - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_s bound). }
  destruct (typed_coherence_argument_assignment Σ Γ Θ s st checked formed free_context
    substitution free_s target contracted arguments) as (v' & exact_values & maps & boundaries).
  assert (assignment' : planar_assignment K E (rest st) ys rho v') by now constructor.
  pose proof (compact_annotation_value_image Σ Θ Δ Γ s st ρ v' checked contracted free_context
    substitution free_s source target domain lookup assignment' exact_values
    B A typed_B free_B typed_A free_A renamed) as exact_image.
  eapply annotation_image_permutation; [|exact exact_image].
  assert (source_formed : derivable Σ (j_ctx Δ)) by (eapply Presupposition.type_context; exact typed_B).
  intros c declared.
  rewrite (composite_on_compact_name Σ Θ Δ Γ s st ρ v checked contracted source domain lookup
    assignment source_formed c declared).
  rewrite (composite_on_compact_name Σ Θ Δ Γ s st ρ v' checked contracted source domain lookup
    assignment' source_formed c declared).
  assert (known : In (ρ c) (rest st)) by (apply (Permutation_in _ domain); now apply in_map).
  pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) _ known) as bound.
  destruct (each _ known) as (raw & raw_value & perm).
  transitivity raw; [|now symmetry]. symmetry.
  exact (typed_operation_free_value_unique Σ Γ _ _ E ys raw (v' (ρ c)) checked
    (typed_argument _ bound) (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s _ substitution free_s bound)
    raw_value (assigned_value_is_value _ _ _ _ (exact_values _ known))).
Qed.
End ArgumentRows.
