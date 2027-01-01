(* Read the level-three boundary from the level-two fields on the first diagonal. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedCubes DiagonalComparedFields
  PostUnaryCube PostUnaryEqComparison PullbackFormation RelativeOnePairTransport RelativeTruncationComparisonStep RelativeTwoProjectedType
  RelativeZeroInnerTransport RelativeZeroOverTransport ResultTypeFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Boundary.
Context (X B p : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition W := RelativeTwoProjectedType.W X D d.
Local Definition a := RelativeTwoProjectedType.a X D d.
Local Definition b := RelativeTwoProjectedType.b X D d.
Local Definition h0 := RelativeTwoProjectedType.h X D d.
Local Definition k0 := RelativeTwoProjectedType.k X D d.
Local Definition m0 := RelativeTwoProjectedType.m X D d.
Local Definition n0 := RelativeTwoProjectedType.n X D d.
Local Definition cube0 := RelativeTwoProjectedType.cube X D d.
Local Definition seed := carrier_fields_base W X D d a.
Local Definition y0 := DiagonalComparedCubes.image W X D d a b h0 k0 n0.
Local Definition h := DiagonalComparedFields.l W X D d a b k0.
Local Definition k := DiagonalComparedFields.r W X D d a b k0.
Local Definition m := DiagonalComparedFields.e W X D d a b h0 k0 y0 (fst seed) (snd seed).
Local Definition n := DiagonalComparedFields.f W X D d a b k0 (fst seed) (snd seed).
Local Definition lower_hom := diagonal_compared_seeded_hom W X D d a b h0 k0 y0 (fst seed) (snd seed).
Local Definition first := fst (DiagonalComparedCubes.transported W X D d a b h0 k0 m0 n0 cube0 (fst seed) (snd seed)).
Local Definition last := fst (DiagonalComparedCubes.terminal W X D d a b h0 k0 n0 (fst seed) (snd seed)).
Local Definition raw := cell Eq 1 (eqq W X a b h k) m n.
Local Definition posted := eqT (DiagonalComparedCubes.A W X B p a b h k)
  (DiagonalComparedCubes.image W X B p a b h k m) (DiagonalComparedCubes.image W X B p a b h k n).
Local Definition post t := term (post_unary_cube W X D a b h k m n t d).
Local Definition q := relative_two_projected_base X D d.

Theorem relative_three_boundary_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma first raw) /\
  derivable Sigma (j_tm Gamma last raw) /\
  derivable Sigma (j_tm Gamma q (cell Eq 1 posted (post first) (post last))).
Proof.
  intros checked Xt Bt pt.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  destruct (relative_two_boundary_data_typed X D d Sigma Gamma checked Xt Dt dt)
    as (Wt & at' & bt & _).
  destruct (relative_two_projected_fields_typed X D d Sigma Gamma checked Xt Dt dt)
    as [formed designated].
  assert (shape : relative_two_projected_hom X D d = with_face lower_hom Eq first last).
  { unfold relative_two_projected_hom, diagonal_compared_cube_hom, diagonal_compared_seeded_cube_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    reflexivity. }
  unfold relative_two_projected_type in formed. rewrite shape, ReflexivityTemplate.reflexivity_type_add_face in formed.
  change (derivable Sigma (j_ty Gamma (cell Eq 1 raw first last))) in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as [raw_t [first_t [last_t _]]].
  unfold raw in raw_t.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ raw_t) as [mid [mt [nt _]]].
  change (derivable Sigma (j_ty Gamma (cell Eq 1 (eqm W X a b) h k))) in mid.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ mid) as [_ [ht [kt _]]].
  rewrite shape, unary_post_result_type_snoc in designated.
  change (derivable Sigma (j_tm Gamma q (cell Eq 1 posted (post first) (post last)))) in designated.
  exact (conj Wt (conj at' (conj bt (conj ht (conj kt (conj mt (conj nt (conj first_t (conj last_t designated))))))))).
Qed.
End Boundary.
