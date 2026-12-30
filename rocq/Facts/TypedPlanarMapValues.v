(* Every typed operation-free multimap over a planar pasting has a planar
   map value with its displayed inputs and output. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import ContractionChecks ContractionJoining ContractionTypedSupport
  KernelPieces OperationFreeTyping PlanarMapSubstitution PlanarMapValues Presupposition
  SubstitutionInduction SubstitutionJudgment TypedObjectEqualities TypedOperationFreeValues.
Import ListNotations.

Local Definition declared_object D x := x < length D /\ tyat D x = star.

Local Lemma map_declaration_names Σ D c Xs Z :
  derivable Σ (j_ctx D) -> Forall operation_free_ty D ->
  tyat D c = maps Xs Z ->
  exists xs z, Xs = map var xs /\ Z = var z /\ Forall (declared_object D) (z :: xs).
Proof.
  intros formed free declaration. unfold tyat in declaration.
  destruct (nth_error D c) as [[|inputs output|]|] eqn:found; try discriminate.
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  assert (map_free : operation_free_ty (maps inputs output)).
  { rewrite Forall_forall in free. apply free. eapply nth_error_In; exact found. }
  destruct (operation_free_map_variables Σ _ inputs output typed map_free) as (xs & z & -> & -> & declared).
  change (maps (map (fun t => ren (Nat.add (S c)) t) (map var xs)) (var (S c + z)) = maps Xs Z) in declaration.
  injection declaration as <- <-.
  exists (map (Nat.add (S c)) xs), (S c + z). split; [now rewrite !map_map|].
  split; [reflexivity|].
  change (Forall (declared_object D) (map (Nat.add (S c)) (z :: xs))).
  apply Forall_map. eapply Forall_impl; [|exact declared].
  intros x [bound type]. unfold declared_object.
  split; [rewrite length_skipn in bound; lia|now rewrite type_at_suffix, type].
Qed.

Local Lemma typed_free_argument Σ Γ Θ s i :
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s -> i < length Θ -> operation_free (at_ s i).
Proof.
  intros typed free bound.
  pose proof (substitution_length Σ Γ s Θ typed) as width.
  unfold at_. rewrite Forall_forall in free. apply free, nth_In. now rewrite width.
Qed.

Local Lemma typed_arguments_solve_object_equalities Σ Γ Θ s :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  solves_object_equalities Θ (at_ s).
Proof.
  intros diagram substitution free.
  destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
  apply argument_object_equalities.
  intros i B found.
  assert (bound : i < length Θ) by (apply nth_error_Some; now rewrite found).
  specialize (images i B found).
  remember (sub_ty (at_ s) (wk_ty (S i) B)) as A in images |- *.
  destruct A as [|Xs Z|[|] g [| |] l r]; try exact I.
  exact (typed_operation_free_object_equality_identifies_endpoints Σ Γ _ g l r diagram images
    (typed_free_argument Σ Γ Θ s i substitution free bound)).
Qed.

Local Lemma contracted_object_argument Σ Γ Θ s st x :
  derivable Σ (j_ctx Θ) -> Forall operation_free_ty Θ ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  steps Θ (State var (seq 0 (length Θ))) st ->
  solves_object_equalities Θ (at_ s) ->
  declared_object Θ x ->
  exists y, kappa st x = var y /\ at_ s x = var (coherence_object_images s y).
Proof.
  intros formed free_context substitution free run solves [bound object].
  destruct (contraction_preserves_object_images Σ Θ st (at_ s)
    formed free_context run solves x object) as (y & image & y_object & same).
  destruct (contraction_preserves_declaration_types Σ Θ st formed run _ _ bound image) as [y_bound _].
  destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
  assert (typed : derivable Σ (j_tm Γ (at_ s y) star)).
  { unfold tyat in y_object.
    destruct (nth_error Θ y) as [B|] eqn:found; [|apply nth_error_Some in y_bound; contradiction].
    pose proof (images y B found) as typed.
    rewrite y_object in typed. exact typed. }
  destruct (operation_free_object_variable Σ Γ _ typed (typed_free_argument Σ Γ Θ s y substitution free y_bound))
    as (z & var_image).
  exists y. split; [exact image|]. rewrite same, var_image.
  unfold coherence_object_images. f_equal.
  unfold at_ in var_image.
  rewrite (nth_indep _ (var 0) (var (y - length s))) by now rewrite (substitution_length Σ Γ s Θ substitution).
  now rewrite var_image.
Qed.

Local Lemma contracted_map_arguments Σ Γ Θ s st xs z :
  derivable Σ (j_ctx Θ) -> Forall operation_free_ty Θ ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  steps Θ (State var (seq 0 (length Θ))) st ->
  solves_object_equalities Θ (at_ s) ->
  Forall (declared_object Θ) (z :: xs) ->
  exists ys w,
    sub_ty (kappa st) (maps (map var xs) (var z)) = maps (map var ys) (var w) /\
    sub_ty (at_ s) (maps (map var xs) (var z)) =
      maps (map var (map (coherence_object_images s) ys)) (var (coherence_object_images s w)).
Proof.
  intros formed free_context substitution free run solves declared.
  assert (each : forall x, In x (z :: xs) ->
    exists y, kappa st x = var y /\ at_ s x = var (coherence_object_images s y)).
  { rewrite Forall_forall in declared. intros x present.
    exact (contracted_object_argument Σ Γ Θ s st x formed free_context substitution free run solves
      (declared x present)). }
  destruct (choose_on_names 0 _ _ each) as (name & images).
  exists (map name xs), (name z).
  assert (outputs := images z (or_introl eq_refl)).
  cbn [sub_ty tr_ty tr_tm]. rewrite !map_map, (Logic.proj1 outputs), (Logic.proj2 outputs).
  split; f_equal; apply map_ext_in; intros x inside; apply images; now right.
Qed.

Local Definition has_typed_planar_map_value Γ t A :=
  forall U, planar (tyat Γ) U -> Permutation (tree_vars U) (seq 0 (length Γ)) ->
  forall Xs Z, A = maps Xs Z ->
  exists ins out, Xs = map var ins /\ Z = var out /\
  exists h : planar_map (tyat Γ) U ins out,
    value_of (tyat Γ) (seq 0 (length Γ)) t (planar_map_chain (tyat Γ) U ins out h).

Theorem typed_operation_free_planar_map_has_named_value Σ Γ U t Xs Z :
  planar (tyat Γ) U -> Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (maps Xs Z)) -> operation_free t ->
  exists ins out, Xs = map var ins /\ Z = var out /\
  exists h : planar_map (tyat Γ) U ins out,
    value_of (tyat Γ) (seq 0 (length Γ)) t (planar_map_chain (tyat Γ) U ins out h).
Proof.
  intros diagram names typed free.
  refine (typed_operation_free_induction Σ has_typed_planar_map_value _ _ _ _ _ typed free _ diagram names _ _ eq_refl).
  - intros Δ x bound T tree names' inputs output type.
    assert (target : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
    assert (declared : In x (seq 0 (length Δ))) by (apply in_seq; lia).
    destruct (pasting_lookup_classification (tyat Δ) _ target x declared)
      as [object|(ins & out & base & _)].
    { congruence. }
    rewrite type in base. injection base as -> ->.
    exists ins, out. split; [reflexivity|]. split; [reflexivity|].
    destruct (planar_map_variable_value (tyat Δ) T tree _ names' (seq_NoDup _ _)
      ins out x declared type) as (h & _ & value).
    now exists h.
  - intros Δ Θ B s formed side substitution free_args IH T tree names' inputs output map_type.
    destruct B as [|sources target_object|]; try discriminate.
    destruct side as (_ & free_context & free_type & st & contracted & one).
    destruct (operation_free_map_variables Σ Θ sources target_object formed free_type) as (xs & z & -> & -> & original_names).
    pose proof (type_context Σ Θ _ formed) as context.
    pose proof (Logic.proj1 (Logic.proj1 contracted)) as run.
    assert (target : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
    pose proof (typed_arguments_solve_object_equalities Σ Δ Θ s target substitution free_args) as solves.
    destruct (contracted_map_arguments Σ Δ Θ s st xs z context free_context substitution free_args run solves
      original_names) as (ys & w & contracted_type & actual_type).
    rewrite actual_type in map_type. injection map_type as same_inputs same_output.
    subst inputs output.
    exists (map (coherence_object_images s) ys), (coherence_object_images s w).
    split; [reflexivity|]. split; [reflexivity|].
    apply (map_coherence_value_from_typed_arguments Σ Δ T Θ _ s st ys w
      tree names' substitution free_args contracted contracted_type one).
    intros c slot_inputs slot_output survives type.
    assert (orig : exists Xin Yout, tyat Θ c = maps Xin Yout).
    { unfold now in type. destruct (tyat Θ c); try discriminate. now eexists _, _. }
    destruct orig as (Xin & Yout & original_type).
    destruct (map_declaration_names Σ Θ c Xin Yout context free_context original_type)
      as (in_names & out_name & -> & -> & declared_names).
    destruct (contracted_map_arguments Σ Δ Θ s st in_names out_name context free_context substitution free_args run solves
      declared_names) as (in_images & out_image & contracted_map & expected).
    unfold now in type. rewrite original_type, contracted_map in type.
    injection type as same_ins same_out. apply PlanarMapSubstitution.map_var_names_injective in same_ins. subst slot_inputs slot_output.
    pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c survives) as bound.
    unfold tyat in original_type.
    destruct (nth_error Θ c) as [D|] eqn:found; [|apply nth_error_Some in bound; contradiction].
    specialize (IH c D found T tree names' (map var (map (coherence_object_images s) in_images))
      (var (coherence_object_images s out_image))).
    rewrite original_type, expected in IH.
    destruct (IH eq_refl) as (slot_inputs & slot_output & ins_equal & out_equal & h & value).
    apply PlanarMapSubstitution.map_var_names_injective in ins_equal.
    injection out_equal as out_name_equal. subst slot_inputs slot_output.
    unfold at_ in value.
    rewrite (nth_indep _ (var (c - length s)) (var 0)) in value
      by now rewrite (substitution_length Σ Δ s Θ substitution).
    now exists h.
Qed.

Corollary typed_operation_free_planar_map_has_value Σ Γ U t ins out :
  planar (tyat Γ) U -> Permutation (tree_vars U) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (maps (map var ins) (var out))) -> operation_free t ->
  exists h : planar_map (tyat Γ) U ins out,
    value_of (tyat Γ) (seq 0 (length Γ)) t (planar_map_chain (tyat Γ) U ins out h).
Proof.
  intros diagram names typed free.
  destruct (typed_operation_free_planar_map_has_named_value Σ Γ U t _ _ diagram names typed free)
    as (xs & z & input_names & output_name & h & value).
  apply PlanarMapSubstitution.map_var_names_injective in input_names.
  injection output_name as out_equal. subst xs z.
  now exists h.
Qed.
