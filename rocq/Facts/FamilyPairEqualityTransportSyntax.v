(* Identify the dependent equality eliminator with the kernel's second transport step. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentEqualityFields EqualityPointPairs EqualityPointElimination
  FamilyPairEqualityTransport FullStarChosenArrowVariables RenamingSyntax SourceSubstitution
  StructurePairSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Local Lemma raised_pair_fiber n S_ t :
  wk_ty n (ty_at S_ t) = ty_at (ren_ty (wk_in 1 n) S_) (wk n t).
Proof.
  unfold ty_at, wk_ty. rewrite ren_ty_as_sub, subst_instantiated_type.
  change ((sub_ty (up_sub 1 (fun i => var (n+i))) S_)[^ [sub (fun i => var (n+i)) t]] =
    (ren_ty (wk_in 1 n) S_)[^ [wk n t]]).
  rewrite <- wk_as_sub. f_equal. rewrite ren_ty_as_sub.
  apply sub_ty_ext. intro i. apply up_sub_ren_as_sub.
Qed.

Local Lemma open_first_contraction A g a C p :
  equality_point_open_first true g A a C p =
  con (ordinary_motive (wk_tel2 (ePt true g A a))) (ren_ty (wk_in 2 2) C) (wk 2 p) [var 0;var 1].
Proof.
  unfold equality_point_open_first, EqualityPointPairs.lifted_C, EqualityPointPairs.shift.
  change (wk_tel2 (ePt true g A a)) with (ePt true g (wk_ty 2 A) (wk 2 a)).
  unfold wk_in. rewrite ren_ty_as_sub.
  f_equal. apply sub_ty_ext. intro i. apply up_sub_ren_as_sub.
Qed.

Section ExactStep.
Context (A : ty) (g : nat) (a b h : tm) (P Q Y : pair).
Local Definition C := eq_fst (wk_pair 2 P) Y.
Local Definition R := eq_snd_over (wk_pair 2 P) Y.
Local Definition p := reflT (pT P) (fst_ P).
Local Definition E := ePt true g A a.
Local Definition f := con (ordinary_motive E) C p [h;b].
Local Definition D := eq_point_data g A a.

Lemma exact_family_pair_equality_step :
  sub_pair (at_ D) Y = P ->
  inverse_hom g A = view A ->
  let β := conb (ordinary_motive (path_from (pT P) (fst_ P))) (under1 (pS P)) (snd_ P) in
  let o := con (ordinary_motive (wk_tel2 E)) (ren_ty (wk_in 2 2) C) (wk 2 p) [var 0;var 1] in
  let T := pT P in let S_ := pS P in let t := fst_ P in let z := snd_ P in
  let center := con (ordinary_motive (path_to (eq_fst P P) p))
    (eqT (wk_ty 2 (ty_at S_ t))
       (moved (wk_ty 2 T) (ren_ty (wk_in 1 2) S_) (wk 2 t) (wk 2 z) (wk 2 t) (var 1)) (wk 2 z))
    β [conb (ordinary_motive E) C p; con (ordinary_motive E) C p [refl (view A) a; a]] in
  @family_pair_equality_transport A g a b h P Y =
  (f, con (ordinary_motive E) (eq_snd (wk_pair 2 P) Y o) center [h;b]).
Proof.
  intros point A_inverse β o T S_ t z center.
  destruct (FamilyPairEqualityTransport.family_pair_point_shapes A g a P Y point) as [C0 R0].
  unfold family_pair_equality_transport, equality_point_pair.
  cbv beta iota zeta.
  unfold dependent_equality_second, dependent_equality_center.
  change (FamilyPairEqualityTransport.R P Y) with R.
  lazymatch goal with
  | |- context[sub_ty (at_ [?q]) R] => change (sub_ty (at_ [q]) R) with (ty_at R q)
  end.
  unfold R at 1. rewrite instantiate_eq_snd_at_first.
  unfold DependentEqualityFields.first0, DependentEqualityFields.delta, eq_point_data.
  rewrite EqualityPointPairs.equality_point_open_first_instance.
  unfold DependentEqualityFields.C0, DependentEqualityFields.R0.
  change (FamilyPairEqualityTransport.C P Y) with C.
  fold C R D p.
  change (C[^ D] = eq_fst P P) in C0.
  change (sub_ty (up_sub 1 (at_ D)) R = eq_snd_over P P) in R0.
  change (DependentEqualityFields.delta g A a) with D.
  rewrite C0, R0.
  rewrite open_first_contraction. fold E o β f center.
  unfold equality_point_transport.
  rewrite FullStarChosenArrowVariables.second_pair_variable_type.
  rewrite A_inverse.
  unfold center, path_to, eq_snd.
  rewrite raised_pair_fiber. reflexivity.
Qed.
End ExactStep.
