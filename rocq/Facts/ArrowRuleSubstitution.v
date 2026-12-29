(* Substitution for the arrow term row and the (arrow) contraction data. *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import ArrowMoveSubstitution ArrowTensorSubstitution ConeSubstitution
  NamedTermSubstitution SourceSubstitution StructureSourceSubstitution.
From CaTTExp.Kernel Require Import Rules.
Import ListNotations.

Definition sub_arrow_faces f (bs : list (tm * tm)) :=
  map (fun b => (sub f (fst b), sub f (snd b))) bs.

Lemma arr_hom_substitution f Xs Ys A bs :
  sub_hom f (arr_hom Xs Ys A bs) =
    arr_hom (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs).
Proof.
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  unfold arr_hom, sub_hom. cbn [base_of gap_of faces option_map].
  rewrite subst_args_app, len.
  f_equal.
  unfold sub_arrow_faces. rewrite !map_map. apply map_ext. now intros [t u].
Qed.

Local Lemma arr_end_substitution f n H b :
  base_of H <> None -> sub_hom f (arr_end n H b) = arr_end n (sub_hom f H) b.
Proof.
  intros based. unfold arr_end.
  now rewrite subst_hom_set_gap, end_hom_substitution, subst_the_I.
Qed.

Local Lemma at_end_term_substitution f n H b t :
  base_of H <> None ->
  sub f (term (at_end (the_I n) b (Cel H t))) =
    term (at_end (the_I n) b (Cel (sub_hom f H) (sub f t))).
Proof.
  intros based. pose proof (f_equal term (at_end_substitution f (the_I n) b H t based)) as same.
  now rewrite subst_the_I in same.
Qed.

Local Lemma at_arrow_term_substitution f n H t :
  base_of H <> None ->
  sub f (term (at_arrow (the_I n) (Cel H t))) =
    term (at_arrow (the_I n) (Cel (sub_hom f H) (sub f t))).
Proof.
  intros based. pose proof (f_equal term (at_arrow_substitution f (the_I n) H t based)) as same.
  now rewrite subst_the_I in same.
Qed.

Lemma arr_part_substitution f Xs Ys A bs p q r i c k0 k1 :
  sub_ty f (arr_part Xs Ys A bs p q r i c k0 k1) =
    arr_part (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs)
      (sub f p) (sub f q) (sub f r) i (sub f c) (sub f k0) (sub f k1).
Proof.
  unfold arr_part. cbn zeta.
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  rewrite len, <- arr_hom_substitution.
  set (H := arr_hom Xs Ys A bs).
  assert (based : base_of H <> None) by discriminate.
  destruct i as [|[|[|i]]].
  - symmetry. apply ty_of_substitution.
  - rewrite subst_eqT, <- ty_of_substitution, arr_end_substitution, at_end_term_substitution
      by exact based. reflexivity.
  - rewrite subst_eqT, <- ty_of_substitution, arr_end_substitution, at_end_term_substitution
      by exact based. reflexivity.
  - rewrite subst_eq_, tens_substitution, mv_substitution,
      !at_end_term_substitution, at_arrow_term_substitution by exact based.
    now rewrite subst_the_I.
Qed.

Local Lemma arrow_row_hom_types f n H p q :
  base_of H <> None ->
  sub_ty f (ty_of H) = ty_of (sub_hom f H) /\
  sub_ty f (ty_of (arr_end n H false)) = ty_of (arr_end n (sub_hom f H) false) /\
  sub_ty f (ty_of (arr_end n H true)) = ty_of (arr_end n (sub_hom f H) true) /\
  sub_ty f (ty_of (tens (the_I n) H p q)) =
    ty_of (tens (the_I n) (sub_hom f H) (sub f p) (sub f q)).
Proof.
  intros based. rewrite <- !ty_of_substitution.
  rewrite !arr_end_substitution, tens_substitution by exact based.
  now rewrite subst_the_I.
Qed.

Local Lemma arrow_premises_substitution Γ Δ f Xs Ys A bs p q r :
  let H := arr_hom Xs Ys A bs in let n := length Xs in
  let H' := arr_hom (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) in
  let n' := length (sub_args f Xs) in
  map (substitute_local_judgment Δ f)
    [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
     j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] =
  map Some
    [j_ty Δ (ty_of H'); j_tm Δ (sub f p) (ty_of (arr_end n' H' false));
     j_tm Δ (sub f q) (ty_of (arr_end n' H' true));
     j_tm Δ (sub f r) (ty_of (tens (the_I n') H' (sub f p) (sub f q)))].
Proof.
  cbn zeta. cbn [map substitute_local_judgment].
  assert (len : length (sub_args f Xs) = length Xs) by apply length_map.
  rewrite len, <- arr_hom_substitution.
  destruct (arrow_row_hom_types f (length Xs) (arr_hom Xs Ys A bs) p q ltac:(discriminate))
    as (hom & source & target & tensor).
  now rewrite hom, source, target, tensor.
Qed.

Theorem arrow_row_substitution Σ Γ Δ f Xs Ys A bs p q r i :
  local_row_substitution Σ Γ Δ f (arr Xs Ys A bs p q r i).
Proof.
  unfold local_row_substitution.
  change (sub f (arr Xs Ys A bs p q r i)) with
    (arr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) (sub f p) (sub f q) (sub f r) i).
  intros ps C row. cbn [rule_tm] in row |- *.
  destruct (i <? 4); [|discriminate].
  injection row as <- <-. rewrite arr_part_substitution. eexists. split; [reflexivity|].
  exact (arrow_premises_substitution Γ Δ f Xs Ys A bs p q r).
Qed.

Local Lemma subst_arrow_weakened_faces f n bs :
  sub_arrow_faces (up_sub n f) (wkp n bs) = wkp n (sub_arrow_faces f bs).
Proof.
  unfold sub_arrow_faces, wkp. rewrite !map_map. apply map_ext.
  intros [t u]. cbn [fst snd]. now rewrite !sub_wk_ambient.
Qed.

Local Lemma subst_arrow_local_var f n i :
  i < n -> sub (up_sub n f) (var i) = var i.
Proof.
  intros bound. change (up_sub n f i = var i). unfold up_sub.
  now rewrite (Logic.proj2 (Nat.ltb_lt i n) bound).
Qed.

Local Lemma arrow_telescope_part_substitution f n Xs Ys A bs p q r :
  sub_ty (up_sub n f) (arr_part (wks n Xs) (wks n Ys) (wk n A) (wkp n bs)
    (wk n p) (wk n q) (wk n r) n (var (n - 1)) (var (n - 2)) (var (n - 3))) =
  arr_part (wks n (sub_args f Xs)) (wks n (sub_args f Ys)) (wk n (sub f A))
    (wkp n (sub_arrow_faces f bs)) (wk n (sub f p)) (wk n (sub f q)) (wk n (sub f r)) n
    (var (n - 1)) (var (n - 2)) (var (n - 3)).
Proof.
  rewrite arr_part_substitution, !sub_wk_ambient, subst_arrow_weakened_faces.
  unfold wks. rewrite !subst_wk_args.
  destruct n as [|[|[|n]]]; try reflexivity.
  all: now rewrite ?subst_arrow_local_var by lia.
Qed.

Theorem arrow_contraction_substitution Γ Δ f Xs Ys A bs p q r :
  local_contraction_substitution Γ Δ f (eArr Xs Ys A bs p q r).
Proof.
  unfold local_contraction_substitution.
  change (sub_tel f (eArr Xs Ys A bs p q r)) with
    (eArr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs) (sub f p) (sub f q) (sub f r)).
  cbn [contracts_to option_map premises telescope point_].
  apply (f_equal (@Some _)). apply (f_equal2 (@Datatypes.pair _ _)); [apply (f_equal2 (@Datatypes.pair _ _))|].
  - exact (arrow_premises_substitution Γ Δ f Xs Ys A bs p q r).
  - cbn [sub_ctx map length]. now rewrite !arrow_telescope_part_substitution.
  - unfold sub_args at 1. rewrite map_map. apply map_ext. reflexivity.
Qed.
