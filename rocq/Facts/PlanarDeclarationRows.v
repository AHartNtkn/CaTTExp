(* The named generator and its iterated named faces determine its source rows. *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarComplexOrder DirectedComplex Nu.
From CaTTExp.Facts Require Import DirectedVariableValues GeneratorGapUniqueness AssignedCoherenceArguments PlanarMapSubstitution
  PlanarMapValues PlanarImageRows PlanarImageFunctor PlanarSemanticDiagram.
Import ListNotations.

Fixpoint declaration_rows (A : ty) (c : nat) (ins : list nat) (i : nat) (side : bool) :
    list gcell :=
  match A with
  | star => point_rows [GE c] i side
  | maps _ _ => point_rows [GN c (map GE ins)] i side
  | cell _ _ B (var a) (var b) =>
      match Nat.compare i (S (levels B)) with
      | Lt => declaration_rows B (if side then b else a) ins i side
      | Datatypes.Eq => [GN c (map GE ins)]
      | Gt => []
      end
  | cell _ _ _ _ _ => []
  end.

Section Agreement.
Context (D E : look) (xs ys : list nat) (U : tree) (target : planar E U).
Context (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell).
Context (diagram : planar_semantic_diagram D E xs ys U target rho rows).
Context (pasted : pasting D xs) (names : Permutation (tree_vars U) ys) (distinct : NoDup ys).

Theorem semantic_diagram_declaration_rows c ins out :
  In c xs -> base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
  forall i side, Permutation (rows c i side)
    (flat_map (image (diagram_top D rows)) (declaration_rows (D c) c ins i side)).
Proof.
  remember (levels (D c)) as d eqn:depth.
  revert c ins out depth.
  induction d as [d IH] using lt_wf_ind.
  intros c ins out depth declared base directed i side.
  pose proof (semantic_diagram_generator_value D E xs ys U target rho rows diagram
    pasted names distinct c ins out declared base directed) as top_value.
  destruct (D c) as [|inputs output|k g A t u] eqn:type.
  - discriminate.
  - cbn [view base_of] in base. injection base as -> ->.
    destruct (diagram_map _ _ _ _ _ _ _ _ diagram c ins out declared type) as (f & chosen).
    destruct i as [|i].
    + change (Permutation (rows c 0 side) (image (diagram_top D rows) (GN c (map GE ins)) ++ [])).
      rewrite app_nil_r, top_value. unfold diagram_top. rewrite type.
      now rewrite !chosen.
    + rewrite chosen. reflexivity.
  - destruct directed as [-> directed].
    destruct (pasting_directed_endpoints D xs c g A t u pasted declared type)
      as (a & b & -> & -> & declared_a & declared_b & type_a & type_b).
    destruct (diagram_cell _ _ _ _ _ _ _ _ diagram c g A a b ins out declared type base)
      as (V & cut & bound & _ & _ & x & chosen & source & target_row).
    cbn [declaration_rows].
    destruct (Nat.compare i (S (levels A))) eqn:compare.
    + apply Nat.compare_eq_iff in compare. subst i.
      cbn [flat_map]. rewrite app_nil_r, top_value. unfold diagram_top. rewrite type.
      rewrite (chosen _ side), (chosen _ false). cbn [levels].
      change (Permutation
        (semantic_piece_row E U V target cut g bound (S (levels A)) x (S (levels A)) side)
        (semantic_piece_row E U V target cut g bound (S (levels A)) x (S (levels A)) false)).
      destruct side; [|reflexivity].
      unfold semantic_piece_row, GeneratorGapUniqueness.piece_basis_chain.
      apply Permutation_map, (proj1 (DirectedComplex.positive_chain_equiv
        (PlanarComplexOrder.piece_basis_eq_dec E V _ g) _ _)).
      intro test. symmetry. exact (Nu.nu_top _ _ _ (proj2_sig (snd x)) test).
    + assert (under : levels A < d) by (simpl in depth; lia).
      assert (baseA : base_of (view A) = Some (map var ins, var out)) by exact base.
      assert (old : forall i, i <= levels A ->
        semantic_piece_row E U V target cut g bound (S (levels A)) x i side =
        semantic_piece_row E U V target cut g bound (levels A)
          (planar_piece_face E U V target cut g bound (S (levels A)) (levels A) side x) i side).
      { intros j below. rewrite planar_piece_face_row.
        destruct (Nat.compare j (levels A)) eqn:at_degree; try reflexivity.
        - apply Nat.compare_eq_iff in at_degree. now subst j.
        - apply Nat.compare_gt_iff in at_degree. lia. }
      apply Nat.compare_lt_iff in compare.
      rewrite chosen, old by lia.
      destruct side.
      * transitivity (rows b i true); [symmetry; apply target_row|].
        rewrite <- type_b. apply (IH (levels A) under _ ins out); try now rewrite type_b.
        exact declared_b.
      * transitivity (rows a i false); [symmetry; apply source|].
        rewrite <- type_a. apply (IH (levels A) under _ ins out); try now rewrite type_a.
        exact declared_a.
    + apply Nat.compare_gt_iff in compare.
      rewrite chosen. unfold semantic_piece_row.
      rewrite (Nu.nu_truncate _ _ _ (proj2_sig (snd x)) i side compare).
      reflexivity.
Qed.
End Agreement.

Theorem semantic_diagram_agrees_on_declaration_cell D E T U S V
    (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U)
    xs ys (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct' : NoDup ys) rho rows (diagram : planar_semantic_diagram D E xs ys U target rho rows)
    g bound bound' c out
    (x : connected_piece_cells D T ambient S cut g bound (levels (D c)))
    (y : connected_piece_cells E U target V cut' g bound' (levels (D c))) :
  In c xs -> base_of (view (D c)) = Some (map var (tree_inputs S), var out) ->
  all_to (D c) ->
  (forall i side, semantic_piece_row D T S ambient cut g bound _ x i side =
    declaration_rows (D c) c (tree_inputs S) i side) ->
  planar_piece_action D E T U S V ambient target cut cut' g bound
    bound' (diagram_top D rows) _ x y ->
  forall i side, Permutation (semantic_piece_row E U V target cut' g bound' _ y i side) (rows c i side).
Proof.
  intros declared base directed canonical acted i side.
  etransitivity; [apply acted|]. rewrite canonical. symmetry.
  eapply (semantic_diagram_declaration_rows D E xs ys U target rho rows diagram);
    try eassumption.
  exists T. now split.
Qed.

Local Lemma named_value_shape D xs c ins out z :
  base_of (view (D c)) = Some (map var ins, var out) ->
  value_of D xs (var c) z -> z = [GN c (map GE ins)].
Proof.
  intros base found.
  inversion found as [D' xs' X known object | D' xs' c' args res known inputs output canonical directed |];
    subst.
  - rewrite object in base. discriminate.
  - rewrite base in canonical. injection canonical as same _.
    apply PlanarMapSubstitution.map_var_names_injective in same. now subst args.
Qed.

Lemma declaration_directed_chain D xs c g A a b ins out :
  pasting D xs -> In c xs -> D c = cell To g A (var a) (var b) ->
  base_of (view A) = Some (map var ins, var out) ->
  is_cell D xs g ins out (S (levels A)) [GN a (map GE ins)] [GN b (map GE ins)]
    [GN c (map GE ins)].
Proof.
  intros pasted declared type base.
  destruct (pasting_directed_endpoints D xs c g A (var a) (var b) pasted declared type)
    as (a' & b' & same_a & same_b & _ & _ & type_a & type_b).
  injection same_a as ->. injection same_b as ->.
  destruct (directed_pasting_variable_value D xs c g A (var a') (var b') pasted declared type)
    as (ins' & out' & left & right & top & base' & left_value & right_value & top_value & formed).
  rewrite base in base'. injection base' as ins_eq <-.
  apply PlanarMapSubstitution.map_var_names_injective in ins_eq. subst ins'.
  rewrite (named_value_shape D xs a' ins out left), (named_value_shape D xs b' ins out right),
    (named_value_shape D xs c ins out top) in formed; try assumption.
  - now rewrite type.
  - now rewrite type_b.
  - now rewrite type_a.
Qed.
