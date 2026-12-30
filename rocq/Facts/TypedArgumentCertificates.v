(* The typing induction's conclusions for arguments supply the
   assignments of their names in a contracted coherence template. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import AssignedCoherenceArguments CompleteSubstitution CompositeEvaluation
  ContractionChecks ContractionValueAlignment ContractedArgumentShape DirectedVariableValues ImageNodeBoundary MapPreservingImageAssignment
  KernelPieces PlanarMapSubstitution PlanarMapValues SubstitutionInduction SubstitutionJudgment TypedObjectEqualities TypedPlanarMapValues
  TypedValueUniqueness ValueImageSubstitution.
From CaTTExp.FreeStructure Require Import PlanarMaps.
Import ListNotations.

Definition typed_value_at E ys (A : ty) (z : list gcell) : Prop :=
  match A with
  | star => True
  | maps inputs output =>
    exists ins out, inputs = map var ins /\ output = var out /\ is_map E ys ins out z
  | cell To g B l r =>
    exists ins out a b,
      base_of (view B) = Some (map var ins, var out) /\
      value_of E ys l a /\ value_of E ys r b /\
      is_cell E ys g ins out (S (levels B)) a b z
  | cell Eq _ _ l r => equivalent_kernel_values E ys l r
  end.

Section Arguments.
Context (Σ : list opaque) (Γ Θ : list ty) (s : list tm) (st : state).
Context (checked : definitions_ok Σ) (formed : derivable Σ (j_ctx Θ))
  (free_context : Forall operation_free_ty Θ)
  (typed : derivable Σ (j_sub Γ s Θ)) (free : Forall operation_free s)
  (target : pasting (tyat Γ) (seq 0 (length Γ))) (contracted : ct Θ st).

Local Abbreviation D := (now Θ st).
Local Abbreviation xs := (rest st).
Local Abbreviation E := (tyat Γ).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation arg := (at_ s).
Local Abbreviation actual c := (sub_ty arg (tyat Θ c)).

Context (arguments : forall c, c < length Θ -> exists z,
  assigned_value_of E ys (arg c) z /\ typed_value_at E ys (actual c) z).

Local Lemma argument_term c :
  c < length Θ -> derivable Σ (j_tm Γ (arg c) (actual c)).
Proof.
  intro bound.
  destruct (complete_substitution_action Σ Θ Γ s typed) as (_ & _ & images).
  unfold tyat. destruct (nth_error Θ c) as [B|] eqn:found.
  - exact (images c B found).
  - now apply nth_error_Some in bound.
Qed.

Local Lemma argument_equalities : argument_values_identify_equalities Θ E ys arg.
Proof.
  intros c g B l r declaration.
  assert (bound : c < length Θ).
  { unfold tyat in declaration. apply nth_error_Some. intros unknown.
    now rewrite unknown in declaration. }
  destruct (arguments c bound) as (z & _ & fits).
  now rewrite declaration in fits.
Qed.

Local Lemma local_argument_certificate c :
  In c xs -> exists z, coherence_argument_certificate D E ys rho arg c z.
Proof.
  intro declared.
  pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c declared) as bound.
  destruct (arguments c bound) as (z & value & fits).
  exists z. constructor; [exact value| | |].
  - intro object.
    destruct (PlanarMapSubstitution.typed_coherence_object_image Σ Γ Θ s st c
      typed free contracted declared object) as (name & present & typed_name).
    split; [exact present|]. split; [exact typed_name|].
    pose proof (substitution_length Σ Γ s Θ typed) as width.
    assert (at_name : arg c = var (rho c)).
    { unfold at_. now rewrite (nth_indep _ (var (c - length s)) (var 0))
        by (rewrite width; exact bound). }
    pose proof (assigned_value_is_value _ _ _ _ value) as raw.
    rewrite at_name in raw. exact (value_at_object E ys (rho c) z typed_name raw).
  - intros ins out map_shape.
    assert (base : base_of (view (D c)) = Some (map var ins, var out)) by now rewrite map_shape.
    pose proof (contracted_argument_base Σ Γ Θ s st c ins out formed free_context typed free
      (Logic.proj1 (Logic.proj1 contracted))
      (TypedPlanarMapValues.typed_arguments_solve_object_equalities Σ Γ Θ s target typed free)
      base) as mapped.
    unfold now in map_shape.
    destruct (tyat Θ c) as [|inputs output|] eqn:original; try discriminate.
    change (Some (map (sub arg) inputs, sub arg output) =
      Some (map var (map rho ins), var (rho out))) in mapped.
    injection mapped as actual_inputs actual_output.
    change (typed_value_at E ys (maps (map (sub arg) inputs) (sub arg output)) z) in fits.
    rewrite actual_inputs, actual_output in fits.
    cbn [typed_value_at] in fits.
    destruct fits as (ins' & out' & inputs_eq & output_eq & map_z).
    apply PlanarMapSubstitution.map_var_names_injective in inputs_eq.
    injection output_eq as <-. now subst ins'.
  - intros g A a b ins out cell_shape base.
    destruct (contracted_argument_cell Θ s st c To g A (var a) (var b) cell_shape)
      as (B & l & r & original & base_eq & left_eq & right_eq & actual_eq).
    assert (at_base : base_of (view (D c)) = Some (map var ins, var out)) by now rewrite cell_shape.
    pose proof (contracted_argument_base Σ Γ Θ s st c ins out formed free_context typed free
      (Logic.proj1 (Logic.proj1 contracted))
      (TypedPlanarMapValues.typed_arguments_solve_object_equalities Σ Γ Θ s target typed free)
      at_base) as mapped.
    rewrite actual_eq in mapped, fits. cbn [view base_of typed_value_at] in mapped, fits.
    destruct fits as (ins' & out' & left & right & base_actual & raw_left & raw_right & cell_z).
    rewrite mapped in base_actual. injection base_actual as ins_eq <-.
    apply PlanarMapSubstitution.map_var_names_injective in ins_eq. subst ins'.
    pose proof (contracted_argument_degree_gap Θ s st c) as [levels_eq _].
    rewrite cell_shape, actual_eq in levels_eq. cbn [levels] in levels_eq.
    rewrite levels_eq in cell_z.
    pose proof (typed_contraction_factors_endpoint_values Σ Γ Θ s st l checked free_context target typed free
      argument_equalities (Logic.proj1 (Logic.proj1 contracted))) as equivalent_left.
    pose proof (typed_contraction_factors_endpoint_values Σ Γ Θ s st r checked free_context target typed free
      argument_equalities (Logic.proj1 (Logic.proj1 contracted))) as equivalent_right.
    rewrite left_eq in equivalent_left. rewrite right_eq in equivalent_right.
    destruct (Logic.proj2 equivalent_left left raw_left) as (a' & value_a & same_a).
    destruct (Logic.proj2 equivalent_right right raw_right) as (b' & value_b & same_b).
    exists a', b'. split; [exact value_a|]. split; [exact value_b|].
    exact (AssignedCoherenceArguments.image_cell_endpoints_permutation E ys g _ _ _ _ _ _ _ _
      same_a same_b cell_z).
Qed.

Theorem typed_coherence_argument_assignment :
  exists v, (forall c, In c xs -> assigned_value_of E ys (arg c) (v c)) /\
    map_preserving_generator_image_assignment D xs E ys rho v /\
    (forall c, In c xs -> local_name_image_boundary D E v c).
Proof.
  apply choose_coherence_argument_assignment.
  - exact (Logic.proj2 contracted).
  - exact local_argument_certificate.
  - intros c declared z z' first second.
    pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c declared) as bound.
    exact (typed_operation_free_value_unique Σ Γ (arg c) (actual c) E ys z z'
      checked (argument_term c bound)
      (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c typed free bound) first second).
Qed.
End Arguments.

Theorem pasted_variable_typed_value D xs c :
  NoDup xs -> pasting D xs -> In c xs ->
  exists z, assigned_value_of D xs (var c) z /\ typed_value_at D xs (D c) z.
Proof.
  intros distinct pasted declared.
  destruct (pasting_lookup_classification D xs pasted c declared) as [object|(ins & out & base & directed)].
  - exists [GE c]. split.
    + apply assigned_variable. now apply value_ob.
    + now rewrite object.
  - destruct (D c) as [|inputs output|[|] g B l r] eqn:declared_type; [discriminate| | |].
    + cbn [view base_of] in base. injection base as -> ->.
      destruct pasted as (T & planar_T & names).
      destruct (planar_map_variable_value D T planar_T xs names distinct ins out c declared declared_type)
        as (map_value & _ & raw).
      exists (planar_map_chain D T ins out map_value). split; [now apply assigned_variable|].
      exists ins, out. split; [reflexivity|]. split; [reflexivity|].
      exact (planar_map_chain_sound D T planar_T xs names ins out map_value).
    + destruct (directed_pasting_variable_value D xs c g B l r pasted declared declared_type)
        as (inputs & output & a & b & z & source_base & first & last & raw & directed_z).
      exists z. split; [now apply assigned_variable|].
      exists inputs, output, a, b. split; [exact source_base|].
      split; [exact first|]. split; [exact last|exact directed_z].
    + destruct directed as [impossible _]. discriminate impossible.
Qed.
