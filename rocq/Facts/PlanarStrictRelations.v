(* The certified piece action is a total strict relation on semantic cells. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces NuStrictMaps.
From CaTTExp.Facts Require Import PlanarImageFunctor PlanarSemanticAction.

Section Action.
Context (D E : look) (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U)
  (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V))
  (v : nat -> list gcell).
Context (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys).
Local Abbreviation action := (planar_piece_action D E T U S V ambient target cut cut' g bound bound' v).

Theorem planar_piece_action_strict :
  (forall n x, exists y, action n x y) -> strict_component_relation action.
Proof.
  intro total. constructor.
  - exact total.
  - exact (planar_piece_action_single_valued D E T U S V ambient target cut cut'
      g bound bound' v ys names' distinct').
  - exact (planar_piece_action_extensional D E T U S V ambient target cut cut'
      g bound bound' v).
  - intros n k side x y _ acted.
    exact (planar_piece_action_faces D E T U S V ambient target cut cut'
      g bound bound' v n k side x y acted).
  - exact (planar_piece_action_identities D E T U S V ambient target cut cut' g bound bound' v).
  - intros n k below a x y meet u w first second.
    assert (source_match : planar_piece_matches D T S ambient cut g bound n k (a,x) (a,y))
      by (split; [reflexivity|exact meet]).
    pose proof (planar_piece_action_matching D E T U S V ambient target cut cut'
      g bound bound' v ys names' distinct' n k (a,x) (a,y) u w first second source_match) as target_match.
    exists (proj2 target_match). split; [exact (proj1 target_match)|].
    exact (planar_piece_action_composition D E T U S V ambient target cut cut' g bound bound' v
      n k below (a,x) (a,y) u w source_match target_match first second).
Qed.

Theorem certified_piece_action_strict xs (names : Permutation (tree_vars T) xs) (distinct : NoDup xs)
    rho (assignment : planar_assignment D E xs ys rho v)
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) :
    strict_component_relation action.
Proof.
  apply planar_piece_action_strict.
  exact (certified_action_on_piece D E T U S V ambient target cut cut'
    xs ys names names' distinct distinct' rho v assignment inputs output g bound bound').
Qed.
End Action.
