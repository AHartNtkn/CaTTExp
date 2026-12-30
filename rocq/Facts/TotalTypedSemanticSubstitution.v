(* Total transport of the full representatives of typed term values. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram CoherenceEvalRank CompleteSubstitution
  ContractedArgumentShape ContractedSemanticValues ContractionValueAlignment ContractionValueExistence
  ContractionReflexivityTyping OperationFreeTyping PlanarDiagramExtension PlanarMapSubstitution PlanarMapValues
  PlanarImageFunctor PlanarSemanticAction PlanarStructureCorollaSeeds PlanarStructureMaps PlanarUniformAction
  Presupposition ResultTypeFormation SemanticValueSubstitution
  SubstitutionInduction SubstitutionJudgment TypedEqualityTowers TypedPieceCertificate TypedPieceFrames
  TypedPlanarAssignment TypedPlanarMapValues TypedPlanarStructureMap TypedSemanticSubstitution ValueImageSubstitution.
Import ListNotations.

(* An equality over an object uses the edge on that object; all other
   equality towers retain the profile of their lowest type. *)
Local Fixpoint piece_profile (A : ty) (C : tree) : Prop :=
  match A with
  | star => False
  | maps ins out => ins = map var (tree_inputs C) /\ out = var (root C)
  | cell _ _ B l _ =>
      match B with
      | star => exists X, l = var X /\ C = Edge X
      | _ => piece_profile B C
      end
  end.

Local Lemma named_base_profile A C :
  base_of (view A) = Some (map var (tree_inputs C), var (root C)) -> piece_profile A C.
Proof.
  induction A as [|ins out|k g B IH l r]; intro shape.
  - discriminate.
  - cbn [view base_of] in shape. injection shape as -> ->. now split.
  - destruct B; [discriminate|apply IH, shape|apply IH, shape].
Qed.

Local Lemma equality_values_profile Γ T (ambient : planar (tyat Γ) T) C
    (cut : connected_subtree C T) g bound A l r n x y :
  equality_piece_values Γ T C ambient cut g bound A l r n x y -> piece_profile A C.
Proof.
  induction 1 as [|B a b l r x y shape|X l r edge same|B a b l r n x y prev IH].
  - now split.
  - destruct B; [discriminate|apply named_base_profile, shape|apply named_base_profile, shape].
  - exists X. now split.
  - destruct B; [contradiction|exact IH|exact IH].
Qed.

Local Lemma equality_values_gap Γ T (ambient : planar (tyat Γ) T) C
    (cut : connected_subtree C T) g bound A l r n x y :
  equality_piece_values Γ T C ambient cut g bound A l r n x y ->
  A <> star /\ side_holds (s_gap Eq g A).
Proof.
  destruct 1 as [|B a b l r x y shape [gap _]| |].
  all: split; [discriminate|].
  all: split; [discriminate|].
  - now rewrite length_map.
  - now symmetry.
  - reflexivity.
  - reflexivity.
Qed.

Section Typed.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm)
  (T U : tree) (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation f := (at_ s).
Local Abbreviation rho := (coherence_object_images s).
Context (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys).
Local Abbreviation distinct' := (seq_NoDup (length Γ) 0).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target en rho).
Local Abbreviation maps_of := (structure_map_maps D E T U ambient target en rho).
Local Abbreviation pieces := (structure_map_pieces D E T U ambient target en rho).
Local Abbreviation extends v := (extends_planar_diagram D E T U ambient target en rho (assignment_diagram_rows D rho v)).

Context (checked : definitions_ok Σ) (typed : derivable Σ (j_sub Γ s Θ))
  (free_s : Forall operation_free s).

Local Lemma source_pasting : pasting D xs.
Proof. now exists T. Qed.

Local Lemma source_context_free : Forall operation_free_ty Θ.
Proof. exact (TypedPlanarAssignment.pasting_context_operation_free Θ source_pasting). Qed.

Local Lemma free_argument x : operation_free (f x).
Proof. now apply ContractionValueAlignment.operation_free_declared_arguments. Qed.

Local Lemma substitute_object_name X :
  X < length Θ -> D X = star -> f X = var (rho X).
Proof.
  intros declared object.
  destruct (complete_substitution_action Σ Θ Γ s typed) as (_ & _ & each).
  assert (typed_X : derivable Σ (j_tm Γ (f X) star)).
  { change (derivable Σ (j_tm Γ (f X) (sub_ty f star))).
    rewrite <- object. unfold tyat. destruct (nth_error Θ X) as [A|] eqn:lookup.
    - exact (each X A lookup).
    - now apply nth_error_Some in declared. }
  destruct (operation_free_object_variable Σ Γ (f X) typed_X (free_argument X)) as (Y & image_X).
  assert (inside : X < length s) by now rewrite (substitution_length Σ Γ s Θ typed).
  unfold at_ in image_X |- *.
  rewrite (nth_indep _ (var (X - length s)) (var 0) inside) in image_X |- *.
  unfold coherence_object_images. now rewrite image_X.
Qed.

Local Lemma substitute_named_base A ins out :
  derivable Σ (j_ty Θ A) -> operation_free_ty A ->
  base_of (view A) = Some (map var ins, var out) ->
  base_of (view (sub_ty f A)) = Some (map var (map rho ins), var (rho out)).
Proof.
  intros formed free shape.
  destruct (operation_free_base_variables Σ Θ A _ _ formed free shape)
    as (ins' & out' & same_i & same_o & declared).
  apply PlanarMapSubstitution.map_var_names_injective in same_i.
  injection same_o as <-. subst ins'.
  rewrite ContractedArgumentShape.substituted_lookup_base, shape.
  change (Some (map (sub f) (map var ins), f out) =
    Some (map var (map rho ins), var (rho out))).
  rewrite (substitute_object_name out) by apply (Forall_inv declared).
  f_equal. f_equal. rewrite !map_map. apply map_ext_in.
  intros X occurs. change (f X = var (rho X)).
  pose proof (Logic.proj1 (Forall_forall _ _) (Forall_inv_tail declared) X occurs) as [inside object].
  now apply substitute_object_name.
Qed.

Local Lemma substituted_piece_profile A C V :
  derivable Σ (j_ty Θ A) -> operation_free_ty A ->
  piece_profile A C -> piece_profile (sub_ty f A) V ->
  tree_inputs V = map rho (tree_inputs C) /\ root V = rho (root C).
Proof.
  induction A as [|ins out|k g B IH l r]; intros formed free left right.
  - contradiction.
  - destruct left as [-> ->]. destruct right as [inputs output].
    assert (base : base_of (view (maps (map var (tree_inputs C)) (var (root C)))) =
      Some (map var (tree_inputs C), var (root C))) by reflexivity.
    pose proof (substitute_named_base _ _ _ formed free base) as renamed.
    change (map (sub f) (map var (tree_inputs C)) = map var (tree_inputs V)) in inputs.
    change (f (root C) = var (root V)) in output.
    change (Some (map (sub f) (map var (tree_inputs C)), f (root C)) =
      Some (map var (map rho (tree_inputs C)), var (rho (root C)))) in renamed.
    rewrite inputs, output in renamed.
    injection renamed as same_i same_o.
    apply PlanarMapSubstitution.map_var_names_injective in same_i. now split.
  - destruct B as [|ins out|k' h B a b].
    + cbn [piece_profile] in left. destruct left as (X & -> & ->).
      cbn [piece_profile sub_ty tr_ty] in right. destruct right as (Y & image_X & ->).
      destruct (typed_cell_endpoints Σ Θ k g star (var X) r formed) as [typed_X _].
      destruct (typed_variable_lookup Σ Θ X star typed_X) as [inside object].
      change (f X = var Y) in image_X.
      rewrite (substitute_object_name X inside object) in image_X.
      injection image_X as <-. now split.
    + apply IH; try assumption.
      * exact (OperationFreeTyping.cell_type_base_formed Σ Θ k g _ l r formed).
      * now inversion free.
    + apply IH; try assumption.
      * exact (OperationFreeTyping.cell_type_base_formed Σ Θ k g _ l r formed).
      * now inversion free.
Qed.

Definition represents_substitution_totally_on_objects : Prop :=
  forall X, In X xs -> D X = star ->
    represented_term_value Γ U target (sub f (var X)) star [GE (rho X)].

Definition represents_substitution_totally_on_maps (F : structure_map) : Prop :=
  forall ins out (x : planar_map D T ins out) t,
    derivable Σ (j_tm Θ t (maps (map var ins) (var out))) -> operation_free t ->
    value_of D xs t (planar_map_chain D T ins out x) ->
    exists y, maps_of F ins out x y /\
      represented_term_value Γ U target (sub f t) (sub_ty f (maps (map var ins) (var out)))
        (planar_map_chain E U (map rho ins) (rho out) y).

Definition represents_substitution_totally_on_directed (F : structure_map) : Prop :=
  forall S cut g bound B l r t
    (x : connected_piece_cells D T ambient S cut g bound (levels (cell To g B l r))),
    derivable Σ (j_tm Θ t (cell To g B l r)) -> operation_free t ->
    base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
    certified_piece_value Θ T S ambient cut g bound (cell To g B l r) t x ->
    exists V (cut' : connected_subtree V U) bound'
      (y : connected_piece_cells E U target V cut' g bound' (levels (sub_ty f (cell To g B l r)))),
      planar_cut_image U S V rho /\
      certified_piece_value Γ U V target cut' g bound' (sub_ty f (cell To g B l r)) (sub f t) y /\
      pieces F S V cut cut' g bound bound' _ x
        (reindex_piece E U V target cut' g bound' _ _ (CoherenceEvalRank.sub_levels f (cell To g B l r)) y).

Definition transports_equality_piece_values (F : structure_map) S cut g bound A l r n
    (x y : connected_piece_cells D T ambient S cut g bound n) : Prop :=
  exists V (cut' : connected_subtree V U) bound' n'
    (x' y' : connected_piece_cells E U target V cut' g bound' n')
    (dimension : n' = n),
    planar_cut_image U S V rho /\
    equality_piece_values Γ U V target cut' g bound' (sub_ty f A) (sub f l) (sub f r) n' x' y' /\
    pieces F S V cut cut' g bound bound' n x
      (reindex_piece E U V target cut' g bound' n' n dimension x') /\
    pieces F S V cut cut' g bound bound' n y
      (reindex_piece E U V target cut' g bound' n' n dimension y').

Definition represents_substitution_totally_on_equality_pieces (F : structure_map) : Prop :=
  forall S cut g bound A l r n
    (x y : connected_piece_cells D T ambient S cut g bound n),
    derivable Σ (j_tm Θ l A) -> derivable Σ (j_tm Θ r A) ->
    operation_free l -> operation_free r ->
    equality_piece_values Θ T S ambient cut g bound A l r n x y ->
    transports_equality_piece_values F S cut g bound A l r n x y.

Definition represents_substitution_totally_on_equality_terms (F : structure_map) : Prop :=
  forall S cut h bound B l r t n
    (x y : connected_piece_cells D T ambient S cut h bound n),
    derivable Σ (j_tm Θ t (cell Eq h B l r)) -> operation_free t ->
    equality_piece_values Θ T S ambient cut h bound (cell Eq h B l r) t t n x y ->
    transports_equality_piece_values F S cut h bound (cell Eq h B l r) t t n x y /\
    represented_term_value Γ U target (sub f t) (sub_ty f (cell Eq h B l r)) [].

Local Lemma directed_preservation_total F :
  represents_substitution_on_pieces Σ Θ Γ s T U ambient target names' F ->
  represents_substitution_totally_on_directed F.
Proof.
  intros preserves S cut g bound B l r t x term free profile value.
  set (A := cell To g B l r) in *.
  pose proof (ContractedSemanticValues.operation_free_typed_type Σ Θ t A source_context_free term free) as free_A.
  pose proof (substitute_complete_term Σ checked Θ Γ s t A typed term) as image_term.
  pose proof (ContractionValueExistence.operation_free_term_substitution f t free_argument free) as image_free.
  pose proof (ContractionValueExistence.operation_free_type_substitution f A free_argument free_A) as image_type_free.
  destruct (typed_operation_free_represented_value Γ U target Σ _ _
    checked names' image_term image_free image_type_free) as (z & represented).
  unfold A in *. change (represented_term_value Γ U target (sub f t)
    (cell To g (sub_ty f B) (sub f l) (sub f r)) z) in represented.
  inversion represented as [| |u h C a b V cut' bound' y image_profile image_value|]; subst.
  assert (formed_B : derivable Σ (j_ty Θ B)).
  { apply (OperationFreeTyping.cell_type_base_formed Σ Θ To g B l r).
    exact (Logic.proj2 (term_presupposition Σ Θ t _ checked term)). }
  assert (free_B : operation_free_ty B) by now inversion free_A.
  rewrite (substitute_named_base B _ _ formed_B free_B profile) in image_profile.
  injection image_profile as inputs output.
  apply PlanarMapSubstitution.map_var_names_injective in inputs.
  exists V, cut', bound', y. split; [now repeat split|]. split; [exact image_value|].
  exact (preserves S V cut cut' g bound bound' (cell To g B l r) t x y term free free_A value image_value).
Qed.

Local Lemma equality_preservation_total F :
  represents_substitution_on_equality_pieces Σ Θ Γ s T U ambient target names' F ->
  represents_substitution_totally_on_equality_pieces F.
Proof.
  intros preserves S cut g bound A l r n x y typed_l typed_r free_l free_r values.
  pose proof (Logic.proj2 (term_presupposition Σ Θ l A checked typed_l)) as formed.
  pose proof (ContractedSemanticValues.operation_free_typed_type Σ Θ l A source_context_free typed_l free_l) as free_A.
  destruct (equality_values_gap Θ T ambient S cut g bound A l r n x y values) as [nonobject gap].
  assert (formed_eq : derivable Σ (j_ty Θ (cell Eq g A l r)))
    by now apply reflexivity_cell_formation.
  pose proof (substitute_complete_type Σ checked Θ Γ s (cell Eq g A l r) typed formed_eq) as image_formed.
  assert (image_free : operation_free_ty (cell Eq g (sub_ty f A) (sub f l) (sub f r))).
  { change (operation_free_ty (sub_ty f (cell Eq g A l r))).
    apply ContractionValueExistence.operation_free_type_substitution; [exact free_argument|now constructor]. }
  assert (image_nonobject : sub_ty f A <> star).
  { destruct A; [exfalso; exact (nonobject eq_refl)|discriminate|discriminate]. }
  destruct (typed_equality_tower_piece_values Σ Γ U target names' checked (sub_ty f A)
    image_nonobject g (sub f l) (sub f r) image_formed image_free)
    as (V & cut' & bound' & n' & x' & y' & image_values & _).
  pose proof (equality_values_profile Θ T ambient S cut g bound A l r n x y values) as profile.
  pose proof (equality_values_profile Γ U target V cut' g bound' _ _ _ _ _ _ image_values) as image_profile.
  destruct (substituted_piece_profile A S V formed free_A profile image_profile) as [inputs output].
  destruct (preserves S V cut cut' g bound bound' A l r n x y n' x' y' inputs values
    typed_l typed_r free_l free_r free_A image_values) as [dimension actions].
  exists V, cut', bound', n', x', y', dimension. split; [now repeat split|now split].
Qed.

Local Lemma equality_term_preservation_total F :
  represents_substitution_totally_on_equality_pieces F ->
  represents_substitution_totally_on_equality_terms F.
Proof.
  intros preserves S cut h bound B l r t n x y term free values.
  pose proof (preserves S cut h bound (cell Eq h B l r) t t n x y term term free free values) as acted.
  split; [exact acted|].
  destruct acted as (V & cut' & bound' & n' & x' & y' & _ & _ & target_values & _).
  exact (represented_equality Γ U target (sub f t) h (sub_ty f B) (sub f l) (sub f r)
    V cut' bound' n' x' y' target_values).
Qed.

Theorem typed_substitution_totally_preserves_represented_values :
  exists v (F : structure_map),
    (forall c, In c xs -> assigned_value_of E ys (f c) (v c)) /\
    planar_assignment D E xs ys rho v /\
    extends v F /\
    (forall G, extends v G -> diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F G) /\
    (forall ins out x y, maps_of F ins out x y <-> planar_map_action D E T U rho v ins out x y) /\
    (forall S V cut cut' g bound bound' n x y,
      pieces F S V cut cut' g bound bound' n x y <->
      planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y) /\
    (forall t z, assigned_value_of D xs t z ->
      exists w, assigned_value_of E ys (sub f t) w /\ Permutation (flat_map (image v) z) w) /\
    represents_substitution_totally_on_objects /\
    represents_substitution_totally_on_maps F /\
    represents_substitution_totally_on_directed F /\
    represents_substitution_totally_on_equality_pieces F /\
    represents_substitution_totally_on_equality_terms F.
Proof.
  destruct (typed_substitution_induces_unique_planar_map Σ Θ Γ s T U ambient target names names'
    checked typed free_s) as (v & F & arguments & certified & extension & unique & map_action & piece_action & raw).
  destruct (planar_assignment_preserves_represented_values Σ Θ Γ s T U ambient target names names'
    v F checked typed free_s arguments certified map_action piece_action) as (_ & map_transport & directed & equality).
  pose proof (equality_preservation_total F equality) as eq_transport.
  exists v, F. split; [exact arguments|]. split; [exact certified|].
  split; [exact extension|]. split; [exact unique|].
  split; [exact map_action|]. split; [exact piece_action|]. split; [exact raw|].
  split.
  - intros X declared object.
    change (represented_term_value Γ U target (f X) star [GE (rho X)]).
    rewrite (substitute_object_name X) by (try exact object; apply in_seq in declared; lia).
    destruct (structure_map_objects D E T U ambient target en rho F X
      (Permutation_in _ (Permutation_sym names) declared) object) as [known type].
    apply represented_object; [exact (Permutation_in _ names' known)|exact type].
  - split.
    + intros ins out x t term free source_value.
      destruct (map_transport ins out x t term free source_value) as (y & action & target_value).
      exists y. split; [exact action|].
      pose proof (Logic.proj2 (term_presupposition Σ Θ t _ checked term)) as formed.
      pose proof (ContractedSemanticValues.operation_free_typed_type Σ Θ t _ source_context_free term free) as free_A.
      pose proof (substitute_named_base _ ins out formed free_A eq_refl) as profile.
      change (Some (map (sub f) (map var ins), f out) =
        Some (map var (map rho ins), var (rho out))) in profile.
      injection profile as inputs output.
      change (represented_term_value Γ U target (sub f t) (maps (map (sub f) (map var ins)) (f out))
        (planar_map_chain E U (map rho ins) (rho out) y)).
      rewrite inputs, output. exact (represented_map Γ U target (sub f t) _ _ y target_value).
    + split; [now apply directed_preservation_total|].
      split; [exact eq_transport|now apply equality_term_preservation_total].
Qed.
End Typed.
