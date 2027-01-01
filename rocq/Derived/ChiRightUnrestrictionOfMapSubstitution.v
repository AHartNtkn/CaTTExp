(* Ambient substitution for the unrestriction of a right-cone map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationSubstitution PasteSubstitution UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRestrictionEquation ChiRightConePrecomposition
  ChiRightConePrecompositionSubstitution ChiRightUnrestrictionCoordinateCongruence ChiRightUnrestrictionOfMap.

Lemma restricted_chi_right_signature_substitution f variance side E X p T u u' ell V h :
  sub_sg f (restricted_chi_right variance side E X p T u u' ell V h) =
  restricted_chi_right variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u)
    (sub f u') (sub f ell) (sub f V) (sub f h).
Proof.
  unfold restricted_chi_right, ChiRestrictionEquation.restrict, ChiRestrictionEquation.arrow.
  now rewrite rsg_substitution, !subst_thenm, UnaryWhiskeringEquations.pre_lift_cell_substitution.
Qed.

Lemma right_unrestriction_of_map_substitution f variance side E X p T u u' ell V h W t j coord :
  sub f (right_unrestriction_of_map variance side E X p T u u' ell V h W t j coord) =
  right_unrestriction_of_map variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u')
    (sub f ell) (sub f V) (sub f h) (sub f W) (sub f t) (sub f j) (sub f coord).
Proof.
  unfold right_unrestriction_of_map, ChiRightUnrestrictionOfMap.original_coordinate, precomposed_right_total,
    ChiRightConePrecomposition.pulled.
  rewrite right_unrestriction_at_cone_substitution,
    precomposed_right_first_substitution, precomposed_right_second_substitution,
    precomposed_right_equation_substitution, !subst_thenm.
  assert (generators : forall i,
    sub f (gen (Rsg variance side E X p T u u' ell) i) =
    gen (Rsg variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f ell)) i).
  { intro i. cbn [sub tr_tm]. fold sub_sg.
    now rewrite rsg_substitution. }
  now rewrite !generators.
Qed.
