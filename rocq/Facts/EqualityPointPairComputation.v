(* Computation cells for the exact two fields of equality point transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentEqualityFields EqualityActionComputation
  EqualityPointElimination EqualityPointPairs.
Import ListNotations.

Section Computation.
Context (left : bool) (g : nat) (A : ty) (u : tm) (C : ty) (e : tm) (R : ty) (r : tm) (g0 : nat).
Local Definition id := refl (inverse_hom g A) u.
Local Definition D := eq_point_data g A u.
Local Definition pair := equality_point_pair left g A u C e R r g0 u id.
Local Definition body := equality_point_open_first left g A u C e.

Definition equality_point_pair_first_beta :=
  conb (ordinary_motive (ePt left g A u)) C e.

Definition equality_point_pair_over_center :=
  dependent_equality_center g A u C R body g0 e equality_point_pair_first_beta r.

Definition equality_point_pair_over_beta :=
  dependent_equality_second_beta left g A u C R body g0 e equality_point_pair_first_beta r.

Theorem equality_point_pair_beta_from_typing Sigma Gamma U V :
  derivable Sigma (j_tm Gamma (fst pair) U) ->
  derivable Sigma (j_tm Gamma (snd pair) V) ->
  derivable Sigma (j_tm Gamma equality_point_pair_first_beta
    (eqT (C[^ D]) (fst pair) e)) /\
  derivable Sigma (j_tm Gamma equality_point_pair_over_beta
    (eqT (R[^ fst pair :: D]) (snd pair) equality_point_pair_over_center)).
Proof.
  intros typed_first typed_over.
  split.
  - exact (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ typed_first).
  - unfold equality_point_pair_over_beta, dependent_equality_second_beta.
    pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ typed_over) as beta.
    rewrite substitute_dependent_field_instantiation in beta.
    unfold D, eq_point_data in *.
    rewrite EqualityPointPairs.equality_point_open_first_instance in beta.
    exact beta.
Qed.
End Computation.
