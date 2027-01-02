(* An ordinal map sends each edge to its position and each generating
   arrow to the actual interval in the target unit-labelled chain. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List Sorting.Permutation Logic.ClassicalEpsilon.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import AssignedCoherenceArguments PlanarMapSubstitution PlanarMapValues
  PlanarAssignments.
From CaTTExp.Soundness Require Import SimplicialSets PlanarUnaryIntervals PlanarUnaryMaps
  PlanarUnaryOrdinalComparison CertifiedPlanarAssignments CertifiedUnaryChainObjects.
Import ListNotations.

Section Ordinal.
  Context {m n : nat} (f : SimplexMap m n).
  Local Abbreviation A := (certified_unary_chain m).
  Local Abbreviation B := (certified_unary_chain n).

  Definition certified_ordinal_edge (x : nat) := 2 * ordinal_chain_positions f x.

  Local Lemma position_bound x : ordinal_chain_positions f x <= n.
  Proof. exact (proj2_sig (simplex_at f
    (exist _ (Nat.min m (Nat.div2 x)) (Nat.le_min_l _ _)))). Qed.

  Local Definition valid_image c v : Prop :=
    In c (planar_object_names A) ->
    (planar_unary_lookup c = star -> v = [GE (certified_ordinal_edge c)]) /\
    (forall ins out, planar_unary_lookup c = maps (map var ins) (var out) ->
      is_map planar_unary_lookup (planar_object_names B)
        (map certified_ordinal_edge ins) (certified_ordinal_edge out) v).

  Local Lemma image_exists c : exists v, valid_image c v.
  Proof.
    destruct (in_dec Nat.eq_dec c (planar_object_names A)) as [inside | outside].
    2: exists []; now intros impossible.
    destruct (certified_unary_chain_declaration m c inside) as
      [[k [bound [-> object]]] | [k [bound [-> arrow]]]].
    - exists [GE (certified_ordinal_edge (2 * k))]. intros _. split; [reflexivity|].
      intros ins out impossible. now rewrite object in impossible.
    - pose (x := ordinal_chain_positions f (2 * k)).
      pose (y := ordinal_chain_positions f (2 * S k)).
      assert (order : x <= y).
      { assert (first : k <= m) by lia.
        change (ordinal_chain_positions f (2 * proj1_sig (exist (fun j => j <= m) k first)) <=
          ordinal_chain_positions f (2 * proj1_sig (exist (fun j => j <= m) (S k) bound))).
        rewrite !ordinal_chain_positions_at. apply simplex_monotone. cbn. lia. }
      assert (last : y <= n) by apply position_bound.
      pose (cell := planar_unary_map_between n x y order last).
      exists (planar_map_chain planar_unary_lookup (planar_unary_interval 0 n) [2*x] (2*y) cell).
      intros _. split; [congruence|]. intros ins out type.
      rewrite arrow in type. injection type as same_inputs same_out.
      destruct ins as [|a [|b rest]]; cbn in same_inputs; try discriminate.
      injection same_inputs as <-. subst out.
      exact (planar_map_chain_sound planar_unary_lookup (planar_unary_interval 0 n)
        (planar_unary_interval_typed 0 n) (planar_object_names B) (Permutation_refl _)
        _ _ cell).
  Qed.

  Local Definition image c := proj1_sig (constructive_indefinite_description (valid_image c) (image_exists c)).

  Local Lemma image_valid c : valid_image c (image c).
  Proof. exact (proj2_sig (constructive_indefinite_description (valid_image c) (image_exists c))). Qed.

  Definition certified_ordinal_assignment : CertifiedPlanarAssignment A B.
  Proof.
    refine (Build_CertifiedPlanarAssignment A B certified_ordinal_edge image _).
    destruct (map_preserving_assignment_from_cells planar_unary_lookup planar_unary_lookup
      (planar_object_names A) (planar_object_names B) certified_ordinal_edge image (planar_object_pasting A)) as [maps boundaries].
    - intros c inside object. repeat split.
      + apply certified_unary_chain_name. unfold certified_ordinal_edge.
        pose proof (position_bound c). lia.
      + apply planar_unary_lookup_edge.
      + exact (proj1 (image_valid c inside) object).
    - intros c ins out inside type. exact (proj2 (image_valid c inside) ins out type).
    - intros c g T a b ins out inside type base.
      destruct (certified_unary_chain_declaration m c inside) as [[k [_ [_ object]]] | [k [_ [_ arrow]]]]; congruence.
    - now constructor.
  Defined.

  Lemma certified_ordinal_assignment_edges (k : SimplexVertex m) :
    assignment_edge certified_ordinal_assignment (2 * proj1_sig k) = 2 * proj1_sig (simplex_at f k).
  Proof. change (2 * ordinal_chain_positions f (2 * proj1_sig k) = 2 * proj1_sig (simplex_at f k)).
    now rewrite ordinal_chain_positions_at.
  Qed.
End Ordinal.
