(* Every row of a represented surviving argument agrees with its assignment diagram. *)
From CaTTExp.Facts Require Import RepresentedValueRowFacts.
From CaTTExp.Facts Require Import CoherenceDimensions.
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarComplexOrder PlanarPieces.
From CaTTExp.Facts Require Import AssignedCoherenceArguments AssignmentSemanticDiagram CoherenceEvalRank
  ContractedArgumentShape ContractedSemanticValues ContractionChecks ContractionValueAlignment KernelPieces MapPreservingImageAssignment
  CoherenceValueRenaming ImageAssociativity PieceFillers PlanarDeclarationAtom PlanarDeclarationRows PlanarRenamingAssignment SimultaneousWhiskValueImages PlanarImageFunctor PlanarImageRows PlanarMapSubstitution PlanarMapValues
  PlanarSemanticAction PlanarSemanticDiagram SubstitutionInduction TypedArgumentCertificates TypedAssignedValues
  TypedPieceFrames TypedPlanarMapValues TypedValueUniqueness ValueImageSubstitution RepresentedValueRows.
Import ListNotations.

Section Rows.
Context (Σ : list opaque) (Γ Θ : list ty) (s : list tm) (st : state) (U : tree)
  (target : planar (tyat Γ) U) (names : Permutation (tree_vars U) (seq 0 (length Γ))).
Local Abbreviation E := (tyat Γ).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation D := (now Θ st).
Local Abbreviation xs := (rest st).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation arg := (at_ s).
Context (checked : definitions_ok Σ) (substitution : derivable Σ (j_sub Γ s Θ))
  (free_context : Forall operation_free_ty Θ) (free_args : Forall operation_free s) (contracted : ct Θ st).
Context (v : nat -> list gcell) (assignment : planar_assignment D E xs ys rho v)
  (evaluated : forall c, In c xs -> value_of E ys (arg c) (v c)).
Local Abbreviation diagram_rows := (assignment_diagram_rows D rho v).

Local Lemma arg_term c : c < length Θ -> derivable Σ (j_tm Γ (arg c) (sub_ty arg (tyat Θ c))).
Proof.
  intro bound. destruct (complete_substitution_action Σ Θ Γ s substitution) as (_ & _ & images).
  unfold tyat. destruct (nth_error Θ c) as [A|] eqn:found.
  - exact (images c A found).
  - now apply nth_error_Some in bound.
Qed.

Local Lemma arg_endpoints_align t :
  equivalent_kernel_values E ys (sub arg (sub (kappa st) t)) (sub arg t).
Proof.
  assert (target_pasting : pasting E ys) by now exists U.
  assert (arguments : forall c, c < length Θ -> exists z,
    assigned_value_of E ys (arg c) z /\ typed_value_at E ys (sub_ty arg (tyat Θ c)) z).
  { intros c bound. apply (typed_operation_free_assigned_value Σ Γ); try assumption.
    - now apply arg_term.
    - exact (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound). }
  exact (typed_contraction_factors_endpoint_values Σ Γ Θ s st t checked free_context target_pasting
    substitution free_args (TypedArgumentCertificates.argument_equalities Γ Θ s arguments)
    (Logic.proj1 (Logic.proj1 contracted))).
Qed.

Local Lemma aligned_endpoint_top t c z :
  In c xs -> sub (kappa st) t = var c -> value_of E ys (sub arg t) z -> Permutation z (v c).
Proof.
  intros known endpoint interpreted.
  pose proof (Logic.proj2 (arg_endpoints_align t) z interpreted) as (arg_z & value & same).
  rewrite endpoint in value. cbn [sub tr_tm] in value.
  pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known) as bound.
  transitivity arg_z; [exact same|].
  exact (typed_operation_free_value_unique Σ Γ (arg c) (sub_ty arg (tyat Θ c)) E ys arg_z (v c)
    checked (arg_term c bound) (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound)
    value (evaluated c known)).
Qed.

Local Lemma declared_row_top c side :
  In c xs -> diagram_rows c (levels (D c)) side = v c.
Proof.
  intro known.
  destruct (Logic.proj2 contracted) as (T & ambient & declared).
  pose proof (assignment_diagram_preserves_given_values D E T ambient xs ys declared rho v assignment c known) as read.
  unfold diagram_top in read.
  destruct side; [|exact read].
  replace (diagram_rows c (levels (D c)) true) with (diagram_rows c (levels (D c)) false);
    [exact read|].
  destruct (pasting_lookup_classification _ _ (Logic.proj2 contracted) c known)
    as [object|(ins & out & profile & directed)].
  - unfold assignment_diagram_rows. now rewrite object.
  - rewrite !(assignment_diagram_rows_at_base D rho v c ins out) by exact profile.
    destruct (D c) as [|args out'|k g B t u] eqn:shape; try reflexivity.
    destruct directed as [-> _].
    destruct (pasting_directed_endpoints _ _ c g B t u (Logic.proj2 contracted) known shape)
      as (a & b & -> & -> & _).
    cbn [levels declaration_rows]. now rewrite Nat.compare_refl.
Qed.

Local Lemma declared_row_above c i side :
  In c xs -> levels (D c) < i -> diagram_rows c i side = [].
Proof.
  intros known above.
  destruct (pasting_lookup_classification _ _ (Logic.proj2 contracted) c known)
    as [object|(ins & out & profile & _)].
  - unfold assignment_diagram_rows. rewrite object. rewrite object in above.
    now destruct i.
  - rewrite (assignment_diagram_rows_at_base D rho v c ins out) by exact profile.
    now rewrite AssignmentSemanticDiagram.declaration_above.
Qed.

Local Lemma declared_face_reads c g A a b i side (selected : bool) :
  In c xs -> D c = cell To g A (var a) (var b) ->
  diagram_rows (if selected then b else a) i side =
  match Nat.compare i (levels A) with
  | Datatypes.Eq => diagram_rows c (levels A) selected
  | Lt => diagram_rows c i side
  | Gt => []
  end.
Proof.
  intros known shape.
  destruct (pasting_lookup_classification _ _ (Logic.proj2 contracted) c known)
    as [object|(ins & out & profile & _)].
  { congruence. }
  destruct (pasting_directed_endpoints _ _ c g A (var a) (var b) (Logic.proj2 contracted) known shape)
    as (a' & b' & same_a & same_b & _ & _ & type_a & type_b).
  injection same_a as <-. injection same_b as <-.
  assert (face_type : D (if selected then b else a) = A) by now destruct selected.
  assert (face_profile : base_of (view (D (if selected then b else a))) =
    Some (map var ins, var out)) by (rewrite face_type; now rewrite shape in profile).
  rewrite (assignment_diagram_rows_at_base D rho v _ ins out _ _ face_profile), face_type.
  rewrite (AssignmentSemanticDiagram.declaration_face D c g A a b ins i side selected shape).
  destruct (Nat.compare i (levels A)); try reflexivity;
    now rewrite (assignment_diagram_rows_at_base D rho v c ins out) by exact profile.
Qed.

Local Lemma top_read S cut g bound n (x : connected_piece_cells E U target S cut g bound n) side :
  Permutation (semantic_piece_row E U S target cut g bound n x n side)
    (PlanarRowReadout.kernel_top E U S target cut g bound n x).
Proof.
  destruct side; [|reflexivity].
  unfold semantic_piece_row, PlanarRowReadout.kernel_top, PlanarRowReadout.piece_basis_chain.
  apply Permutation_map.
  apply (Logic.proj1 (positive_chain_equiv (piece_basis_eq_dec _ _ _ _) _ _)).
  intro test. symmetry. exact (nu_top _ _ _ (proj2_sig (snd x)) test).
Qed.

Theorem assigned_argument_piece_rows A c S (cut : connected_subtree S U) g bound
    (x : connected_piece_cells E U target S cut g bound (levels (sub_ty arg A))) :
  In c xs -> D c = sub_ty (kappa st) A ->
  piece_lower_boundary Γ U S target cut g bound (sub_ty arg A) x ->
  Permutation (PlanarRowReadout.kernel_top E U S target cut g bound _ x) (v c) ->
  forall i side, Permutation (semantic_piece_row E U S target cut g bound _ x i side) (diagram_rows c i side).
Proof.
  revert c S cut g bound x.
  induction A as [|args output|kind gap B IH l r]; intros c S cut g bound x known shape lower top i side.
  all: lazymatch type of x with
    | connected_piece_cells _ _ _ _ _ _ _ ?n =>
        assert (degree : levels (D c) = n) by (rewrite shape, !CoherenceDimensions.sub_levels; reflexivity);
        destruct (Nat.lt_trichotomy i n) as [below|[at_top|above]]
    end.
  all: try solve [subst i; transitivity (v c);
    [etransitivity; [apply top_read|exact top]|
      rewrite <- (declared_row_top c side known) at 1; now rewrite degree]].
  all: try solve [rewrite (declared_row_above c i side known ltac:(lia)); unfold semantic_piece_row;
    rewrite (nu_truncate _ _ _ (proj2_sig (snd x)) i side above); reflexivity].
  - cbn [levels sub_ty tr_ty] in below. lia.
  - cbn [levels sub_ty tr_ty] in below. lia.
  - destruct kind; [|contradiction].
    change (D c = cell To gap (sub_ty (kappa st) B) (sub (kappa st) l) (sub (kappa st) r)) in shape.
    destruct (pasting_directed_endpoints _ _ c gap (sub_ty (kappa st) B) _ _ (Logic.proj2 contracted) known shape)
      as (a & b & left & right & known_a & known_b & type_a & type_b).
    assert (cell_shape : D c = cell To gap (sub_ty (kappa st) B) (var a) (var b)).
    { now rewrite shape, left, right. }
    change (piece_lower_boundary Γ U S target cut g bound
      (cell To gap (sub_ty arg B) (sub arg l) (sub arg r)) x) in lower.
    destruct lower as (_ & p & q & vp & vq & lower_p & lower_q & [component_p [component_q [face_p face_q]]]).
    set (n := levels (sub_ty arg B)).
    change (i < Datatypes.S n)%nat in below.
    assert (inner_degree : levels (sub_ty (kappa st) B) = n)
      by (unfold n; now rewrite !CoherenceDimensions.sub_levels).
    assert (read_face : forall (selected : bool), Permutation
        (semantic_piece_row E U S target cut g bound n
          (planar_piece_face E U S target cut g bound (Datatypes.S n) n selected x) i side)
        (diagram_rows (if selected then b else a) i side)).
    { intros []; cbn [fst snd].
      - transitivity (semantic_piece_row E U S target cut g bound n q i side).
        + apply semantic_rows_respect_piece_equal. split; [exact component_q|exact face_q].
        + apply (IH b S cut g bound q known_b type_b lower_q). now apply aligned_endpoint_top with (t := r).
      - transitivity (semantic_piece_row E U S target cut g bound n p i side).
        + apply semantic_rows_respect_piece_equal. split; [exact component_p|exact face_p].
        + apply (IH a S cut g bound p known_a type_a lower_p). now apply aligned_endpoint_top with (t := l). }
    destruct (Nat.lt_ge_cases i n) as [before | later].
    + specialize (read_face false). rewrite planar_piece_face_row in read_face.
      rewrite (declared_face_reads c gap _ a b i side false known cell_shape) in read_face.
      rewrite inner_degree, (Logic.proj2 (Nat.compare_lt_iff _ _) before) in read_face.
      exact read_face.
    + assert (same : i = n) by lia. subst i.
      specialize (read_face side). rewrite planar_piece_face_row in read_face.
      rewrite (declared_face_reads c gap _ a b n side side known cell_shape) in read_face.
      now rewrite inner_degree, Nat.compare_refl in read_face.
Qed.
Local Lemma represented_argument_rows_from_top c t A z
    (represented : represented_term_value Γ U target t A z) :
  A = sub_ty arg (tyat Θ c) -> In c xs -> Permutation z (v c) ->
  represented_value_rows Γ U target t A z represented (diagram_rows c).
Proof.
  destruct represented as [X declared object|t ins out f value|t h B l r S cut bound' x profile certificate
    |t h B l r S cut bound' n x y identity]; intros actual_type known top.
  - assert (source : D c = star).
    { unfold now. destruct (tyat Θ c); try discriminate. reflexivity. }
    apply represented_object_rows. intros [|i] side. cbn [point_rows].
    + change (Permutation [GE X] (diagram_rows c 0 side)).
      rewrite <- (declared_row_top c side known) in top. now rewrite source in top.
    + rewrite (declared_row_above c (Datatypes.S i) side known); [reflexivity|rewrite source; apply Nat.lt_0_succ].
  - assert (source : levels (D c) = 0).
    { unfold now. destruct (tyat Θ c); try discriminate. reflexivity. }
    apply represented_map_rows. intros [|i] side.
    + cbn [point_rows]. rewrite <- (declared_row_top c side known) in top. now rewrite source in top.
    + cbn [point_rows]. rewrite (declared_row_above c (Datatypes.S i) side known); [reflexivity|rewrite source; apply Nat.lt_0_succ].
  - apply represented_directed_rows. destruct certificate as [_ lower].
    revert x lower top. rewrite actual_type. intros x lower top.
    exact (assigned_argument_piece_rows (tyat Θ c) c S cut h bound' x known eq_refl lower top).
  - assert (source : exists g C a b, D c = cell Eq g C a b).
    { unfold now. destruct (tyat Θ c) as [|? ?|[|] ? ? ? ?]; try discriminate. do 4 eexists. reflexivity. }
    destruct source as (g & C & a & b & source).
    destruct (pasting_lookup_classification D xs (Logic.proj2 contracted) c known)
      as [impossible|(? & ? & _ & directed)].
    + congruence.
    + rewrite source in directed. destruct directed as [impossible _]. discriminate.
Qed.

Theorem represented_argument_reads_diagram c z
    (represented : represented_term_value Γ U target (arg c) (sub_ty arg (tyat Θ c)) z) :
  In c xs -> represented_value_rows Γ U target (arg c) (sub_ty arg (tyat Θ c)) z represented (diagram_rows c).
Proof.
  intro known.
  pose proof (contracts_rest_in_range Θ st (Logic.proj1 contracted) c known) as bound.
  apply represented_argument_rows_from_top; [reflexivity|exact known|].
  exact (typed_operation_free_value_unique Σ Γ (arg c) _ E ys z (v c) checked (arg_term c bound)
    (TypedPlanarMapValues.typed_free_argument Σ Γ Θ s c substitution free_args bound)
    (represented_term_kernel_value Γ U target _ _ _ represented) (evaluated c known)).
Qed.

Theorem represented_argument_top_from_rows c t A z (represented : represented_term_value Γ U target t A z) :
  A = sub_ty arg (tyat Θ c) -> In c xs ->
  represented_value_rows Γ U target t A z represented (diagram_rows c) -> Permutation z (v c).
Proof.
  intros actual known reads.
  assert (degree : levels A = levels (D c)).
  { rewrite actual. apply (Logic.proj1 (contracted_argument_degree_gap Θ s st c)). }
  pose proof (declared_row_top c false known) as top.
  assert (no_eq : forall h B l r, sub_ty arg (tyat Θ c) <> cell Eq h B l r).
  { intros h B l r actual_type.
    assert (source : exists g' C a b, D c = cell Eq g' C a b)
      by (unfold now; destruct (tyat Θ c) as [|? ?|[|] ? ? ? ?]; try discriminate; do 4 eexists; reflexivity).
    destruct source as (g' & C & a & b & source).
    destruct (pasting_lookup_classification D xs (Logic.proj2 contracted) c known)
      as [impossible|(? & ? & _ & directed)]; [congruence|].
    rewrite source in directed. destruct directed as [impossible _]. discriminate. }
  revert actual degree top.
  destruct reads; intros actual degree top.
  - change (0 = levels (D c)) in degree. rewrite <- degree in top.
    now rewrite <- top; exact (H 0 false).
  - change (0 = levels (D c)) in degree. rewrite <- degree in top.
    now rewrite <- top; exact (H 0 false).
  - rewrite <- degree in top.
    rewrite <- top. match type of degree with ?n = _ => exact (H n false) end.
  - exfalso. eapply no_eq. symmetry. exact actual.
  - exfalso. eapply no_eq. symmetry. exact actual.
Qed.
End Rows.

Local Lemma declaration_rows_renaming rho A c ins i side :
  declaration_rows (ren_ty rho A) (rho c) (map rho ins) i side =
  map (rename_generator rho) (declaration_rows A c ins i side).
Proof.
  revert c i side.
  induction A as [|args out|k g B IH l r]; intros c i side.
  - now destruct i.
  - destruct i; [|reflexivity].
    cbn [ren_ty tr_ty declaration_rows point_rows map rename_generator]. now rewrite !map_map.
  - destruct l, r; cbn [ren_ty tr_ty ren tr_tm declaration_rows]; try reflexivity.
    rewrite CoherenceValueRenaming.rename_levels.
    destruct (Nat.compare i (Datatypes.S (levels B))).
    + cbn [map rename_generator]. now rewrite !map_map.
    + destruct side; apply IH.
    + reflexivity.
Qed.

Theorem assignment_diagram_rows_under_renaming D E K xs ys zs rho sigma v :
  pasting D xs -> NoDup xs ->
  (forall c, In c xs -> E (rho c) = ren_ty rho (D c)) ->
  Permutation (map rho xs) ys ->
  planar_assignment E K ys zs sigma v ->
  forall c, In c xs -> forall i side,
  Permutation
    (assignment_diagram_rows D (fun a => sigma (rho a))
      (compose_image_assignment v (planar_renaming_values D rho)) c i side)
    (assignment_diagram_rows E sigma v (rho c) i side).
Proof.
  intros pasted distinct lookup domain second c known i side.
  assert (known' : In (rho c) ys) by (apply (Permutation_in _ domain); now apply in_map).
  destruct (pasting_lookup_classification D xs pasted c known) as [object | (ins & out & base & directed)].
  - unfold assignment_diagram_rows. rewrite lookup by exact known. now rewrite object.
  - assert (base' : base_of (view (E (rho c))) = Some (map var (map rho ins), var (rho out))).
    { rewrite lookup by exact known. rewrite CoherenceValueRenaming.rename_view.
      cbn [base_of]. rewrite base. cbn [option_map]. now rewrite CoherenceValueRenaming.rename_var_list. }
    rewrite (assignment_diagram_rows_at_base D _ _ c ins out) by exact base.
    rewrite (assignment_diagram_rows_at_base E _ _ (rho c) (map rho ins) (rho out)) by exact base'.
    rewrite lookup by exact known. rewrite declaration_rows_renaming.
    destruct pasted as (T & ambient & declared).
    destruct (planar_declaration_atom D T ambient xs declared distinct c ins out known base)
      as (S & cut & g & bound & profile & output & a & x & _ & _ & exact_rows).
    pose proof (semantic_piece_row_is_formed D T S ambient cut xs declared distinct g bound _ x i side) as shape.
    rewrite exact_rows, profile, output in shape.
    pose proof (planar_renaming_assignment D E xs ys rho ltac:(now exists T) distinct lookup domain) as first.
    pose proof (image_compose_piece_chain D E K xs ys zs rho sigma _ v ins out _
      ltac:(now exists T)
      (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ first))
      (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ second)) shape) as composed.
    now rewrite (planar_renaming_image_chain D xs rho ins out _ shape) in composed.
Qed.

Corollary represented_argument_reads_compact_diagram D E Γ xs ys rho sigma v U
    (target : planar (tyat Γ) U) c t A z (represented : represented_term_value Γ U target t A z) :
  pasting D xs -> NoDup xs ->
  (forall i, In i xs -> E (rho i) = ren_ty rho (D i)) ->
  Permutation (map rho xs) ys ->
  planar_assignment E (tyat Γ) ys (seq 0 (length Γ)) sigma v -> In c xs ->
  represented_value_rows Γ U target t A z represented (assignment_diagram_rows E sigma v (rho c)) ->
  represented_value_rows Γ U target t A z represented
    (assignment_diagram_rows D (fun i => sigma (rho i)) (compose_image_assignment v (planar_renaming_values D rho)) c).
Proof.
  intros pasted distinct lookup domain assignment known reads.
  eapply represented_value_rows_trans; [exact reads|].
  intros i side. symmetry.
  exact (assignment_diagram_rows_under_renaming D E (tyat Γ) xs ys (seq 0 (length Γ))
    rho sigma v pasted distinct lookup domain assignment c known i side).
Qed.
