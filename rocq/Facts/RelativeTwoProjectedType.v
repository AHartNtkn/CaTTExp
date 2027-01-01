(* The level-two projected fields on the original carrier. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField ContractionReflexivityTyping OrdinaryProjectedCarrier DiagonalComparedCubes DiagonalComparedFields
  PostUnaryEqComparison ProductProjectionTyping PullbackFormation RelativeOneProjectedType RelativeTruncation RelativeTruncationProjectedFields RelativeZeroInnerTransport
  ReflexivityTemplate UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Boundary.
Context (X B p : tm).
Local Definition D1 := pull X X B p p.
Local Definition d1 := diagonal X B p.
Local Definition W := RelativeOneProjectedType.W X D1 d1.
Local Definition a := RelativeOneProjectedType.a X D1 d1.
Local Definition b := RelativeOneProjectedType.b X D1 d1.
Local Definition l := RelativeOneProjectedType.h X D1 d1.
Local Definition r := RelativeOneProjectedType.k X D1 d1.
Local Definition lambda := RelativeOneProjectedType.lambda X D1 d1.
Local Definition h := DiagonalComparedFields.l W X D1 d1 a b r.
Local Definition k := DiagonalComparedFields.r W X D1 d1 a b r.
Local Definition seed := carrier_fields_base W X D1 d1 a.
Local Definition m := DiagonalComparedFields.e W X D1 d1 a b l r lambda (fst seed) (snd seed).
Local Definition n := DiagonalComparedFields.f W X D1 d1 a b r (fst seed) (snd seed).
Local Definition cube := relative_one_projected_base X D1 d1.

Definition relative_two_projected_hom := diagonal_compared_cube_hom W X B p a b h k m n cube.
Definition relative_two_projected_type := ty_of relative_two_projected_hom.
Definition relative_two_projected_base := diagonal_compared_cube_base W X B p a b h k m n cube.

Theorem relative_two_boundary_data_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma W star) /\
  derivable Sigma (j_tm Gamma a (mapT W X)) /\
  derivable Sigma (j_tm Gamma b (mapT W X)) /\
  derivable Sigma (j_tm Gamma h (eqm W X a b)) /\
  derivable Sigma (j_tm Gamma k (eqm W X a b)) /\
  derivable Sigma (j_tm Gamma m (eqq W X a b h k)) /\
  derivable Sigma (j_tm Gamma n (eqq W X a b h k)) /\
  derivable Sigma (j_tm Gamma cube (eqT (DiagonalComparedCubes.A W X B p a b h k)
    (DiagonalComparedCubes.image W X B p a b h k m) (DiagonalComparedCubes.image W X B p a b h k n))).
Proof.
  intros checked Xt Bt pt.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as D1t.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as d1t.
  pose proof (iterated_diagonal_typed Sigma Gamma 3 X B p checked Xt Bt pt) as third.
  change (derivable Sigma (j_tm Gamma (fst (diagonals 3 X B p)) star) /\
      derivable Sigma (j_tm Gamma (snd (diagonals 3 X B p)) (mapT X (fst (diagonals 3 X B p))))) in third.
  destruct third as [D3t d3t].
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt D3t d3t d3t) as Wt.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked Xt Xt D3t d3t d3t) as at'.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked Xt Xt D3t d3t d3t) as [bt _].
  destruct (relative_one_projected_fields_typed X D1 d1 Sigma Gamma checked Xt D1t d1t)
    as [field_type base_type].
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqq W X a b h k) m n))) in field_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ field_type) as [span [mt [nt _]]].
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ span) as [_ [ht [kt _]]].
  change (derivable Sigma (j_tm Gamma cube
    (ty_of (unary_post_result_hom D1 d1 (with_face (Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,h,k)]) Eq m n))))) in base_type.
  rewrite unary_post_result_type_snoc in base_type.
  change (derivable Sigma (j_tm Gamma cube (eqT (DiagonalComparedCubes.A W X B p a b h k)
    (DiagonalComparedCubes.image W X B p a b h k m) (DiagonalComparedCubes.image W X B p a b h k n)))) in base_type.
  exact (conj Wt (conj at' (conj bt (conj ht (conj kt (conj mt (conj nt base_type))))))).
Qed.

Theorem relative_two_projected_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma relative_two_projected_type) /\
  derivable Sigma (j_tm Gamma relative_two_projected_base
    (ty_of (unary_post_result_hom B p relative_two_projected_hom))).
Proof.
  intros checked Xt Bt pt.
  destruct (relative_two_boundary_data_typed Sigma Gamma checked Xt Bt pt)
    as (Wt & at' & bt & ht & kt & mt & nt & base_type).
  exact (diagonal_compared_cube_fields_typed W X B p a b h k m n cube Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt base_type).
Qed.
End Boundary.

Definition append_relative_two es i B p :=
  append_projected_unary_field es (relative_two_projected_type (var i) B p)
    (relative_two_projected_base (var i) B p).

Theorem append_relative_two_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_relative_two es i B p).
Proof.
  intros checked formed placement projection.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_type [B_type p_type]].
  destruct (relative_two_projected_fields_typed (var i) B p Sigma (sg_ctx es ++ Gamma)
    checked X_type B_type p_type) as [field_type base_type].
  unfold append_relative_two, relative_two_projected_type.
  eapply (iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p 4 1
    (faces (relative_two_projected_hom (var i) B p))).
  - exact checked.
  - exact formed.
  - exact placement.
  - exact projection.
  - repeat constructor.
  - discriminate.
  - exact field_type.
  - exact base_type.
Qed.
