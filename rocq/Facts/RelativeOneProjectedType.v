(* The projected comparison and its prescribed base at relative level one. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryPostWhiskSyntax.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalRetractionPasting
  EqualityTelescopeFormation PullbackFormation RelativeZeroBaseComparison ResultTypeFormation.

Local Opaque thenm postc glue pull_sg cone_beta.

Section Boundary.
Context (X B p : tm).
Local Definition D1 := pull X X B p p.
Local Definition d1 := diagonal X B p.
Local Definition D2 := pull X X D1 d1 d1.
Local Definition d2 := diagonal X D1 d1.
Local Definition P := pull_sg X X D2 d2 d2.
Local Definition W := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition z := gen P 3.
Local Definition h := relative_zero_first_path W X D1 d1 a b z.
Local Definition k := relative_zero_second_path W X D1 d1 a b z.
Local Definition lambda := relative_zero_base_comparison W X D1 d1 a b z.

Definition relative_one_projected_hom :=
  diagonal_compared_hom W X B p a b h k lambda.
Definition relative_one_projected_type := ty_of relative_one_projected_hom.
Definition relative_one_projected_base :=
  diagonal_compared_base W X B p a b h k lambda.

Theorem relative_one_projected_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma relative_one_projected_type) /\
  derivable Sigma (j_tm Gamma relative_one_projected_base
    (ty_of (unary_post_result_hom B p relative_one_projected_hom))).
Proof.
  intros checked X_type B_type p_type.
  assert (D1_type : derivable Sigma (j_tm Gamma D1 star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d1_type : derivable Sigma (j_tm Gamma d1 (mapT X D1)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  assert (D2_type : derivable Sigma (j_tm Gamma D2 star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type D1_type d1_type d1_type).
  assert (d2_type : derivable Sigma (j_tm Gamma d2 (mapT X D2)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type D1_type d1_type).
  assert (W_type : derivable Sigma (j_tm Gamma W star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type D2_type d2_type d2_type).
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D2_type d2_type d2_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D2_type d2_type d2_type) as [b_type z_type].
  destruct (relative_zero_base_comparison_typed W X D1 d1 a b z Sigma Gamma
    checked W_type X_type D1_type d1_type a_type b_type z_type) as [h_type [k_type lambda_type]].
  exact (diagonal_compared_fields_typed W X B p a b h k lambda Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type).
Qed.
End Boundary.
