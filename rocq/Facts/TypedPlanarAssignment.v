(* A typed substitution between pastings supplies the arguments of a planar assignment. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import GlobeComplex.
From CaTTExp.Facts Require Import AssignedCoherenceArguments ContractionIdentity
  ContractionReindex KernelPieces OperationFreeTyping PastingOrder PlanarMapSubstitution
  PlanarSemanticAction SubstitutionInduction TypedArgumentCertificates TypedAssignedValues
  TypedPlanarMapValues TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Local Lemma globular_declarations_operation_free D gap :
  (forall A P, globular D gap A P -> operation_free_ty A ->
     forall c, In c (globe_vars P) -> operation_free_ty (D c)) /\
  (forall A x Ps, globulars D gap A x Ps -> D x = A -> operation_free_ty A ->
     forall c, In c (globe_vars (Glob x Ps)) -> operation_free_ty (D c)).
Proof.
  apply (local_globular_mutind D gap).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type free c [<- | []]. now rewrite type.
  - intros A x P y Ps _ child type_y _ tail type_x free c occurs.
    apply local_faces_cons in occurs as [-> | [in_child | in_tail]].
    + now rewrite type_x.
    + apply child; [|exact in_child]. constructor; [exact free|constructor|constructor].
    + now apply tail.
Qed.

Local Lemma pasting_context_operation_free Θ :
  pasting (tyat Θ) (seq 0 (length Θ)) -> Forall operation_free_ty Θ.
Proof.
  intros (T & typed & names).
  apply Forall_forall. intros A occurs.
  apply In_nth_error in occurs as (c & at_c).
  assert (known : In c (seq 0 (length Θ))).
  { apply in_seq. split; [apply Nat.le_0_l|now apply nth_error_Some; rewrite at_c]. }
  apply (Permutation_in c (Permutation_sym names)) in known.
  assert (free : operation_free_ty (tyat Θ c)).
  { destruct (planar_declaration_site (tyat Θ) T c typed known)
      as [object | (P & gap & Y & Ts & _ & globe & local & _)].
    - rewrite object. constructor.
    - eapply (Logic.proj1 (globular_declarations_operation_free (tyat Θ) gap)); [exact globe| |exact local].
      constructor; [apply Forall_map, Forall_forall; intros; constructor|constructor]. }
  unfold tyat in free. rewrite at_c in free. unfold wk_ty in free.
  now apply (OperationFreeTyping.operation_free_type_renaming_reflect (Nat.add (S c))).
Qed.

Local Lemma pasting_context_equality_free Θ :
  pasting (tyat Θ) (seq 0 (length Θ)) -> Forall (fun A => ~ is_eq A) Θ.
Proof.
  intros pasted. apply Forall_forall. intros A occurs.
  apply In_nth_error in occurs as (c & at_c).
  assert (known : In c (seq 0 (length Θ))).
  { apply in_seq. split; [apply Nat.le_0_l|now apply nth_error_Some; rewrite at_c]. }
  assert (different : ~ is_eq (tyat Θ c)).
  { destruct (pasting_lookup_classification _ _ pasted c known) as [object | (ins & out & _ & directed)].
    - now rewrite object.
    - destruct (tyat Θ c) as [|Xs Z|[|] g B l r]; cbn [all_to is_eq] in *; intuition discriminate. }
  intro equality. apply different. unfold tyat. rewrite at_c. unfold wk_ty.
  now apply reindex_renamed_equality.
Qed.

Theorem typed_operation_free_planar_assignment Σ Θ Γ s :
  definitions_ok Σ ->
  pasting (tyat Θ) (seq 0 (length Θ)) ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  exists v,
    (forall c, In c (seq 0 (length Θ)) ->
      assigned_value_of (tyat Γ) (seq 0 (length Γ)) (at_ s c) (v c)) /\
    planar_assignment (tyat Θ) (tyat Γ) (seq 0 (length Θ)) (seq 0 (length Γ))
      (coherence_object_images s) v.
Proof.
  intros checked source target typed free.
  destruct (complete_substitution_action Σ Θ Γ s typed) as (formed & _ & images).
  assert (argument_term : forall c, c < length Θ ->
    derivable Σ (j_tm Γ (at_ s c) (sub_ty (at_ s) (tyat Θ c)))).
  { intros c bound. unfold tyat. destruct (nth_error Θ c) as [A|] eqn:found.
    - exact (images c A found).
    - now apply nth_error_Some in bound. }
  assert (arguments : forall c, c < length Θ -> exists z,
    assigned_value_of (tyat Γ) (seq 0 (length Γ)) (at_ s c) z /\
    typed_value_at (tyat Γ) (seq 0 (length Γ)) (sub_ty (at_ s) (tyat Θ c)) z).
  { intros c bound. apply (typed_operation_free_assigned_value Σ Γ); try assumption.
    - now apply argument_term.
    - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c typed free bound). }
  set (initial := State var (seq 0 (length Θ))).
  assert (contracted : ct Θ initial).
  { apply (Logic.proj2 (equality_free_contraction Θ initial (pasting_context_equality_free Θ source))).
    now split. }
  assert (certificates : forall c, In c (seq 0 (length Θ)) -> exists z,
    coherence_argument_certificate (tyat Θ) (tyat Γ) (seq 0 (length Γ))
      (coherence_object_images s) (at_ s) c z).
  { intros c declared.
    destruct (TypedArgumentCertificates.local_argument_certificate Σ Γ Θ s initial checked formed
      (pasting_context_operation_free Θ source) typed free target contracted arguments c declared)
      as [z [value object map cell]].
    exists z. constructor; [exact value| | |].
    - rewrite <- (ContractionIdentity.initial_lookup Θ c). exact object.
    - rewrite <- (ContractionIdentity.initial_lookup Θ c). exact map.
    - rewrite <- (ContractionIdentity.initial_lookup Θ c). exact cell. }
  destruct (choose_coherence_argument_assignment (tyat Θ) (seq 0 (length Θ)) (tyat Γ)
    (seq 0 (length Γ)) (coherence_object_images s) (at_ s) source certificates)
    as (v & assigned & maps & boundaries).
  - intros c declared z z' first second. apply in_seq in declared as [_ bound].
    exact (typed_operation_free_value_unique Σ Γ (at_ s c) (sub_ty (at_ s) (tyat Θ c))
      _ _ z z' checked (argument_term c bound)
      (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c typed free bound) first second).
  - exists v. split; [exact assigned|now constructor].
Qed.

Theorem typed_planar_assignment_substitution Σ Θ Γ s :
  definitions_ok Σ ->
  pasting (tyat Θ) (seq 0 (length Θ)) ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  exists v,
    planar_assignment (tyat Θ) (tyat Γ) (seq 0 (length Θ)) (seq 0 (length Γ))
      (coherence_object_images s) v /\
    forall t z, assigned_value_of (tyat Θ) (seq 0 (length Θ)) t z ->
      exists w, assigned_value_of (tyat Γ) (seq 0 (length Γ)) (sub (at_ s) t) w /\
        Permutation (flat_map (image v) z) w.
Proof.
  intros checked source target typed free.
  destruct (typed_operation_free_planar_assignment Σ Θ Γ s checked source target typed free)
    as (v & assigned & assignment).
  exists v. split; [exact assignment|].
  intros t z value.
  eapply (assigned_value_image_substitution_closed _ _ _ _ (coherence_object_images s) v);
    [exact source| |exact assigned|exact value].
  exact (MapPreservingImageAssignment.map_preserving_generators _ _ _ _ _ _
    (planar_assignment_maps _ _ _ _ _ _ assignment)).
Qed.
