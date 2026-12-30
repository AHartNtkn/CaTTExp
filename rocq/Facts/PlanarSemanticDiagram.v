(* A diagram chooses objects, maps and cells with the already chosen faces. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Facts Require Export PlanarDiagramDefinitions.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import PastingOrder TreeEnumeration SimultaneousWhiskValueVariables PlanarMapSubstitution CompositeEvaluation MapPreservingImageAssignment PlanarCellImage AssignedCoherenceArguments PlanarMapValues PlanarImageRows
  PlanarImageFunctor PlanarSemanticAction.
Import ListNotations.

Section Diagram.
Context (D E : look) (xs ys : list nat) (U : tree) (target : planar E U).
Context (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell).

Context (pasted : pasting D xs) (names : Permutation (tree_vars U) ys) (distinct : NoDup ys).

Theorem semantic_diagram_certifies_assignment :
  planar_semantic_diagram D E xs ys U target rho rows -> planar_assignment D E xs ys rho (diagram_top D rows).
Proof.
  intros diagram.
  assert (objects : forall X, In X xs -> D X = star ->
    In (rho X) ys /\ E (rho X) = star /\ diagram_top D rows X = [GE (rho X)]).
  { intros X declared type.
    destruct (diagram_object D E xs ys U target rho rows diagram X declared type) as (known & object & value).
    split; [exact known|]. split; [exact object|].
    unfold diagram_top. rewrite type. apply value. }
  assert (map_values : forall c ins out, In c xs -> D c = maps (map var ins) (var out) ->
    is_map E ys (map rho ins) (rho out) (diagram_top D rows c)).
  { intros c ins out declared type.
    destruct (diagram_map D E xs ys U target rho rows diagram c ins out declared type) as (f & value).
    unfold diagram_top. rewrite type. cbn [levels]. rewrite value.
    exact (planar_map_chain_sound E U target ys names _ _ f). }
  assert (cell_values : forall c g A a b ins out, In c xs ->
    D c = cell To g A (var a) (var b) -> base_of (view A) = Some (map var ins, var out) ->
    is_cell E ys g (map rho ins) (rho out) (S (levels A))
      (diagram_top D rows a) (diagram_top D rows b) (diagram_top D rows c)).
  { intros c g A a b ins out declared type base.
    destruct (pasting_directed_endpoints D xs c g A (var a) (var b) pasted declared type)
      as (a' & b' & same_a & same_b & _ & _ & type_a & type_b).
    injection same_a as ->. injection same_b as ->.
    destruct (diagram_cell D E xs ys U target rho rows diagram c g A a' b' ins out declared type base)
      as (V & cut & bound & <- & <- & x & read & source & target_row).
    pose proof (semantic_piece_row_cell E U V target cut ys names distinct g bound
      (S (levels A)) x (levels A) false) as formed.
    pose proof (source (levels A) false) as left.
    pose proof (target_row (levels A) false) as right.
    rewrite planar_piece_face_row, Nat.compare_refl in left, right.
    unfold diagram_top. rewrite type, type_a, type_b. cbn [levels]. rewrite read.
    destruct formed as (inputs & output & shape & balance).
    split; [exact inputs|]. split; [exact output|]. split; [exact shape|].
    etransitivity; [apply Permutation_app_head; exact left|].
    etransitivity; [exact balance|].
    apply Permutation_app_head. symmetry. exact right. }
  destruct (map_preserving_assignment_from_cells D E xs ys rho (diagram_top D rows)
    pasted objects map_values cell_values) as (maps & boundary).
  now constructor.
Qed.
End Diagram.

Lemma planar_declaration_input_objects D xs c ins out :
  pasting D xs -> In c xs -> base_of (view (D c)) = Some (map var ins, var out) ->
  forall X, In X ins -> In X xs /\ D X = star.
Proof.
  intros (T & typed & order) declared base X occurs.
  pose proof (Permutation_in c (Permutation_sym order) declared) as original.
  destruct (planar_declaration_site D T c typed original)
    as [object|(P & g & Y & Ts & vertex & globe & present & _)].
  - rewrite object in base. discriminate.
  - destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T (Vertex P g Y Ts) typed vertex) as [retained labels].
    inversion retained as [|? ? ? ? target_object gap local children]; subst.
    pose proof (proj1 (globe_bases D g) _ P globe c present) as known_base.
    rewrite base in known_base. cbn [view base_of] in known_base.
    replace (map (fun U => var (root U)) Ts) with (map var (map root Ts)) in known_base
      by now rewrite map_map.
    injection known_base as same _.
    apply PlanarMapSubstitution.map_var_names_injective in same. subst ins.
    apply in_map_iff in occurs as (U & <- & branch). split.
    + apply (Permutation_in (root U) order), labels.
      cbn [tree_vars]. right. apply in_or_app. right. apply in_flat_map.
      exists U. split; [exact branch|apply root_declared].
    + apply planar_root. exact (proj1 (Forall_forall _ _) children U branch).
Qed.

Theorem semantic_diagram_generator_value D E xs ys U (target : planar E U)
    rho rows (diagram : planar_semantic_diagram D E xs ys U target rho rows)
    (pasted : pasting D xs) (names : Permutation (tree_vars U) ys) (distinct : NoDup ys)
    c ins out :
  In c xs -> base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
  image (diagram_top D rows) (GN c (map GE ins)) = diagram_top D rows c.
Proof.
  intros declared base directed.
  pose proof (planar_declaration_input_objects D xs c ins out pasted declared base) as input_objects.
  pose proof (semantic_diagram_certifies_assignment D E xs ys U target rho rows
    pasted names distinct diagram) as certified.
  pose proof (map_preserving_generators D xs E ys rho (diagram_top D rows)
    (planar_assignment_maps D E xs ys rho (diagram_top D rows) certified)) as assignment.
  apply (image_on_fixed_inputs E ys (diagram_top D rows) rho ins c (rho out)).
  - intros X occurs. destruct (input_objects X occurs) as (known & object).
    destruct (generator_object_image D xs E ys rho (diagram_top D rows) assignment X known object)
      as (_ & _ & value). exact value.
  - pose proof (generator_chain_image D xs E ys rho (diagram_top D rows)
      assignment c ins out declared base directed) as forms.
    eapply Forall_impl; [|exact forms]. now intros G [formed _].
Qed.

Theorem semantic_diagram_action D E T U S (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) xs ys (names : Permutation (tree_vars T) xs)
    (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys)
    rho rows (diagram : planar_semantic_diagram D E xs ys U target rho rows)
    g bound n (x : connected_piece_cells D T ambient S cut g bound n) :
  exists V (cut' : connected_subtree V U) (bound' : g <= length (tree_inputs V)),
    tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S) /\
    exists y, planar_piece_action D E T U S V ambient target cut cut' g bound bound'
      (diagram_top D rows) n x y.
Proof.
  apply (certified_assignment_acts D E T U S ambient target cut xs ys names names'
    distinct distinct' rho (diagram_top D rows)).
  apply (semantic_diagram_certifies_assignment D E xs ys U target rho rows).
  - exists T. now split.
  - exact names'.
  - exact distinct'.
  - exact diagram.
Qed.
