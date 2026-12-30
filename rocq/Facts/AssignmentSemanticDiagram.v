(* A certified declaration assignment supplies a well-typed semantic diagram. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import KernelPieces AssignedCoherenceArguments CompositeEvaluation GeneratorChecks
  MapPreservingImageAssignment PastingOrder PlanarCellImage PlanarMapValues PlanarImageRows
  PlanarImageFunctor PlanarSemanticAction PlanarSemanticDiagram PlanarDeclarationRows PlanarDeclarationAtom TreeEnumeration.
Import ListNotations.

Definition assignment_diagram_rows (D : look) (rho : nat -> nat) (v : nat -> list gcell)
    (c i : nat) (side : bool) : list gcell :=
  match D c with
  | star => point_rows [GE (rho c)] i side
  | _ =>
      match base_of (view (D c)) with
      | Some (args, _) =>
          match Decide.names args with
          | Some ins => flat_map (image v) (declaration_rows (D c) c ins i side)
          | None => []
          end
      | None => []
      end
  end.

Lemma assignment_diagram_rows_at_base D rho v c ins out i side :
  base_of (view (D c)) = Some (map var ins, var out) ->
  assignment_diagram_rows D rho v c i side =
  flat_map (image v) (declaration_rows (D c) c ins i side).
Proof.
  intro base. unfold assignment_diagram_rows.
  destruct (D c) eqn:type; try discriminate.
  all: now rewrite base, names_vars.
Qed.

Section Certified.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Local Abbreviation rows := (assignment_diagram_rows D rho v).
Local Abbreviation maps := (planar_assignment_maps D E xs ys rho v certified).
Local Abbreviation generators := (map_preserving_generators D xs E ys rho v maps).

Local Lemma source_pasting : pasting D xs.
Proof. exists T. now split. Qed.

Lemma assignment_on_declaration_generator c ins out :
  In c xs -> base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
  image v (GN c (map GE ins)) = v c.
Proof.
  intros present base directed.
  apply (image_on_fixed_inputs E ys v rho ins c (rho out)).
  - intros X occurs.
    destruct (planar_declaration_input_objects D xs c ins out source_pasting present base X occurs)
      as [known object].
    exact (proj2 (proj2 (generator_object_image D xs E ys rho v generators X known object))).
  - pose proof (generator_chain_image D xs E ys rho v generators c ins out present base directed) as formed.
    eapply Forall_impl; [|exact formed]. now intros G [shape _].
Qed.

Local Lemma assignment_declared_prime c g A a b ins out :
  In c xs -> D c = cell To g A (var a) (var b) ->
  base_of (view A) = Some (map var ins, var out) ->
  exists S (cut : connected_subtree S T) (bound : g <= length (tree_inputs S)),
    tree_inputs S = ins /\ root S = out /\
    exists x : connected_piece_cells D T ambient S cut g bound (Datatypes.S (levels A)),
      forall i side, semantic_piece_row D T S ambient cut g bound _ x i side =
        declaration_rows (D c) c ins i side.
Proof.
  intros declared type base.
  destruct (planar_declaration_site D T c ambient
    (Permutation_in c (Permutation_sym names) declared))
    as [object|(P & gap & Y & Ts & vertex & globe & local & _)].
  { congruence. }
  replace (map (fun U => var (root U)) Ts) with (map var (map root Ts)) in globe by apply map_map.
  pose proof (PlanarDeclarationAtom.local_base D P gap Y (map root Ts) globe c local) as profile.
  rewrite type in profile. cbn [view base_of] in profile. rewrite base in profile.
  injection profile as same_i same_o. apply PlanarMapSubstitution.map_var_names_injective in same_i.
  subst ins out.
  destruct (PastingOrder.globe_cell_order D gap _ _ P c To g A (var a) (var b) globe local type)
    as (a0 & b0 & _ & _ & -> & _).
  set (S := PlanarDeclarationAtom.source_vertex P gap Y (map root Ts)).
  assert (cut : connected_subtree S T).
  { unfold S, PlanarDeclarationAtom.source_vertex. rewrite map_map.
    apply (PlanarMapValues.vertex_cut_occurs _ (Vertex P gap Y Ts) T vertex),
      cut_vertex, PlanarMapValues.cut_children_at_roots. }
  pose proof (local_declaration_atom D T ambient xs names distinct P gap Y (map root Ts) globe cut c local)
    as (k & x & _ & _ & exact_rows).
  exists S, cut, (PlanarDeclarationAtom.source_gap D T ambient P gap Y (map root Ts) cut).
  split; [apply PlanarDeclarationAtom.source_inputs|]. split; [reflexivity|].
  revert x exact_rows. rewrite type. intros x exact_rows. now exists x.
Qed.

Local Lemma declaration_above A c ins i side :
  levels A < i -> declaration_rows A c ins i side = [].
Proof.
  intros above. destruct A as [|? ?|? ? B t u]; cbn [levels] in above.
  - destruct i; [lia|reflexivity].
  - destruct i; [lia|reflexivity].
  - destruct t, u; cbn [declaration_rows]; try reflexivity.
    now rewrite (proj2 (Nat.compare_gt_iff i (S (levels B))) above).
Qed.

Local Lemma declaration_face c g A a b ins i (side selected : bool) :
  D c = cell To g A (var a) (var b) ->
  declaration_rows A (if selected then b else a) ins i side =
    match Nat.compare i (levels A) with
    | Lt => declaration_rows (D c) c ins i side
    | Datatypes.Eq => declaration_rows (D c) c ins (levels A) selected
    | Gt => []
    end.
Proof.
  intro type. rewrite type. cbn [declaration_rows].
  destruct (Nat.compare i (levels A)) eqn:order.
  - apply Nat.compare_eq_iff in order. subst i.
    rewrite (proj2 (Nat.compare_lt_iff (levels A) (S (levels A))) ltac:(lia)).
    destruct A as [|? ?|? ? B lt rt]; cbn [declaration_rows levels]; [reflexivity|reflexivity|].
    destruct lt, rt; cbn [declaration_rows]; try reflexivity. now rewrite Nat.compare_refl.
  - apply Nat.compare_lt_iff in order.
    rewrite (proj2 (Nat.compare_lt_iff i (S (levels A))) ltac:(lia)).
    now apply PlanarDeclarationAtom.declaration_rows_below_name.
  - now apply declaration_above, Nat.compare_gt_iff.
Qed.

Theorem assignment_gives_semantic_diagram :
  planar_semantic_diagram D E xs ys U target rho rows.
Proof.
  constructor.
  - intros X present object.
    destruct (generator_object_image D xs E ys rho v generators X present object)
      as (known & typed & _).
    split; [exact known|]. split; [exact typed|].
    intros i side. unfold assignment_diagram_rows. now rewrite object.
  - intros c ins out present type.
    destruct (planar_map_chain_complete E U target ys names' distinct' _ _ _
      (generator_map_image D xs E ys rho v maps c ins out present type)) as (f & chosen).
    exists f. intros [|i] side.
    + assert (base : base_of (view (D c)) = Some (map var ins, var out)) by now rewrite type.
      rewrite (assignment_diagram_rows_at_base D rho v c ins out 0 side base).
      rewrite type. cbn [declaration_rows point_rows flat_map].
      rewrite app_nil_r, assignment_on_declaration_generator with (out := out) by
        (try assumption; now rewrite type).
      symmetry. exact chosen.
    + unfold assignment_diagram_rows. rewrite type. cbn [view base_of].
      now rewrite names_vars.
  - intros c g A a b ins out present type base.
    destruct (assignment_declared_prime c g A a b ins out present type base)
      as (S & cut & bound & profile & root_S & x & source_rows).
    destruct (image_piece_cell_exists D E T U S ambient target cut xs ys names names' distinct distinct'
      g bound rho v maps (planar_assignment_boundary D E xs ys rho v certified) _ x)
      as (V & cut' & bound' & inputs & output & y & im_rows).
    exists V, cut', bound'. rewrite profile in inputs. rewrite root_S in output.
    split; [exact inputs|]. split; [exact output|]. exists y.
    assert (base_c : base_of (view (D c)) = Some (map var ins, var out)) by now rewrite type.
    assert (read_y : forall i side, semantic_piece_row E U V target cut' g bound' (Datatypes.S (levels A)) y i side =
        rows c i side).
    { intros i side. rewrite im_rows. unfold image_piece_row. rewrite source_rows.
      symmetry. now apply assignment_diagram_rows_at_base with (out := out). }
    split; [intros i side; symmetry; apply read_y|].
    destruct (pasting_directed_endpoints D xs c g A (var a) (var b) source_pasting present type)
      as (a' & b' & sa & sb & _ & _ & ta & tb).
    injection sa as ->. injection sb as ->.
    assert (face : forall (selected : bool) i side,
      rows (if selected then b' else a') i side =
      semantic_piece_row E U V target cut' g bound' (levels A)
        (planar_piece_face E U V target cut' g bound' _ (levels A) selected y) i side).
    { intros selected i side. rewrite planar_piece_face_row.
      assert (chosen_type : D (if selected then b' else a') = A) by now destruct selected.
      assert (chosen_base : base_of (view (D (if selected then b' else a'))) =
        Some (map var ins, var out)) by now rewrite chosen_type.
      rewrite (assignment_diagram_rows_at_base D rho v _ ins out _ _ chosen_base), chosen_type.
      rewrite (declaration_face c g A a' b' ins i side selected type).
      destruct (Nat.compare i (levels A)); [| |reflexivity].
      all: rewrite read_y; symmetry; now apply assignment_diagram_rows_at_base with (out := out). }
    split; intros i side.
    + rewrite <- (face false i side). reflexivity.
    + rewrite <- (face true i side). reflexivity.
Qed.

Theorem assignment_diagram_preserves_given_values c :
  In c xs -> diagram_top D rows c = v c.
Proof.
  intro declared. unfold diagram_top.
  destruct (pasting_lookup_classification D xs source_pasting c declared)
    as [object|(ins & out & base & directed)].
  - unfold assignment_diagram_rows. rewrite object.
    symmetry. exact (proj2 (proj2 (generator_object_image D xs E ys rho v generators c declared object))).
  - rewrite (assignment_diagram_rows_at_base D rho v c ins out _ _ base).
    assert (top : declaration_rows (D c) c ins (levels (D c)) false = [GN c (map GE ins)]).
    { destruct (D c) as [|args result|k g A t u] eqn:type; [discriminate|reflexivity|].
      destruct directed as [-> _].
      destruct (pasting_directed_endpoints D xs c g A t u source_pasting declared type)
        as (a & b & -> & -> & _).
      cbn [declaration_rows levels]. now rewrite Nat.compare_refl. }
    rewrite top. cbn [flat_map]. rewrite app_nil_r.
    now apply assignment_on_declaration_generator with (out := out).
Qed.
End Certified.
