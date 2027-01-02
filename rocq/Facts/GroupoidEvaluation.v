(* The universal positive-dimensional evaluation cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  ContractionReflexivityTyping HigherArrowTyping NamedTermSubstitution Presupposition ReflexivityEquality ReflexivityTemplate ResultTypeFormation ConeSubstitution.
Import ListNotations.

Lemma groupoid_evaluation_typed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (term (ev g (S k) C))
    (level_ty g (S k) (cell_object g (S k) C) C (ends g (S k) C))).
Proof.
  intros checked gap Ct.
  pose proof (Logic.proj2 (absolute_cell_prefix_and_top Sigma Gamma g (S k) C
    checked gap Ct)) as eval.
  rewrite AbsolutePositiveDelta.parallel_first_instance in eval
    by apply AbsolutePositiveDelta.gen_prefix_length.
  assert (apex : at_ (absolute_cell_prefix g (S k) C) (2*S k) = cell_object g (S k) C).
  { rewrite AbsolutePositiveDelta.nth_cell_prefix by lia.
    now rewrite Nat.sub_diag. }
  rewrite apex in eval.
  assert (ends_agree : level_ty g (S k) (cell_object g (S k) C) C
    (fun j => (at_ (absolute_cell_prefix g (S k) C) (2*S k-1-2*j),
      at_ (absolute_cell_prefix g (S k) C) (2*S k-2-2*j))) =
    level_ty g (S k) (cell_object g (S k) C) C (ends g (S k) C)).
  { apply absolute_parallel_level_ext. intros j inside.
    now apply AbsolutePositiveDelta.prefix_at_ends. }
  rewrite ends_agree in eval.
  unfold ev. cbn [term].
  replace (2*S k+1) with (S (2*S k)) by lia.
  exact eval.
Qed.

Lemma directed_cell_inverse_shape g A x y z :
  let H := set_gap g (view A) in
  let c := Cel (view (cell To g A x y)) z in
  inverse1 g c = eq_ H x y /\
  forall e, inverse2 g c e = eq_ (with_face H To x y) (arrow_of H x y e) z.
Proof.
  intros H c. unfold inverse1,inverse2,c.
  cbn [hom_of term view base_of gap_of faces]. unfold dim,upto,src,tgt.
  cbn [faces gap_of base_of]. rewrite length_app.
  replace (length (faces (view A)) + length [(To,x,y)] - 1)
    with (length (faces (view A))) by (cbn; lia).
  rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
  rewrite app_nth2,Nat.sub_diag by lia.
  cbn [nth fst snd]. split; [reflexivity|intro e; reflexivity].
Qed.

Lemma directed_cell_inverse_formed Sigma Gamma g A x y z :
  let c := Cel (view (cell To g A x y)) z in
  derivable Sigma (j_ty Gamma (cell To g A x y)) ->
  derivable Sigma (j_ty Gamma (inverse1 g c)).
Proof.
  cbv zeta. intro formed.
  rewrite (Logic.proj1 (directed_cell_inverse_shape g A x y z)).
  unfold eq_. cbn [gap_of set_gap].
  rewrite (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & left & right & gap).
  apply reflexivity_cell_formation; try assumption.
  destruct A; cbn [side_holds] in *; intuition discriminate.
Qed.

Lemma directed_cell_inverse_comparison_formed Sigma Gamma g A x y z e :
  let c := Cel (view (cell To g A x y)) z in
  A <> star ->
  derivable Sigma (j_ty Gamma (cell To g A x y)) ->
  derivable Sigma (j_tm Gamma z (cell To g A x y)) ->
  derivable Sigma (j_tm Gamma e (inverse1 g c)) ->
  derivable Sigma (j_ty Gamma (inverse2 g c e)).
Proof.
  cbv zeta. intros non_object formed typed inv.
  destruct (directed_cell_inverse_shape g A x y z) as [first second].
  rewrite second. rewrite first in inv.
  pose proof (reflexivity_view_at_formed _ _ _ _ _ _ _ formed) as lower.
  unfold eq_ at 1. change (gap_of (with_face (set_gap g (view A)) To x y)) with g.
  rewrite reflexivity_type_add_face, lower.
  change (derivable Sigma (j_ty Gamma
    (cell Eq g (cell To g A x y) (arrow_of (set_gap g (view A)) x y e) z))).
  apply reflexivity_cell_formation; try assumption.
  - assert (native : inverse_hom g A = set_gap g (view A)).
    { destruct A as [|Xs Z|k h B u v]; try reflexivity.
      destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (_ & _ & _ & gap).
      cbn [side_holds] in gap. destruct gap as [_ same]. subst h.
      unfold inverse_hom. cbn [view]. destruct (view B) as [b gap fs].
      now destruct fs. }
    rewrite <- native. apply higher_arrow_typed; try assumption.
    unfold eq_ in inv. cbn [gap_of set_gap] in inv. now rewrite lower in inv.
  - split; [discriminate|reflexivity].
Qed.

Theorem groupoid_inverse_type_formed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_ty Gamma (fst (grpd g (S k) C))).
Proof.
  intros checked gap Ct.
  pose proof (groupoid_evaluation_typed Sigma Gamma g k C checked gap Ct) as typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  exact (directed_cell_inverse_formed Sigma Gamma g
    (level_ty g k (cell_object g (S k) C) C (ends g (S k) C))
    (fst (ends g (S k) C k)) (snd (ends g (S k) C k)) (term (ev g (S k) C)) formed).
Qed.

Theorem groupoid_comparison_type_formed Sigma Gamma g k C e :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma e (fst (grpd g (S k) C))) ->
  derivable Sigma (j_ty Gamma (snd (grpd g (S k) C) e)).
Proof.
  intros checked gap Ct inverse.
  pose proof (groupoid_evaluation_typed Sigma Gamma g k C checked gap Ct) as typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  apply (directed_cell_inverse_comparison_formed Sigma Gamma g
    (level_ty g k (cell_object g (S k) C) C (ends g (S k) C))
    (fst (ends g (S k) C k)) (snd (ends g (S k) C k)) (term (ev g (S k) C)) e);
    try assumption.
  now destruct k.
Qed.

Lemma directed_inverse_pair_substitution rho g A x y z e :
  let c := Cel (view (cell To g A x y)) z in
  sub_ty rho (inverse1 g c) = inverse1 g (sub_cel rho c) /\
  sub_ty rho (inverse2 g c e) = inverse2 g (sub_cel rho c) (sub rho e).
Proof.
  cbv zeta.
  change (sub_cel rho (Cel (view (cell To g A x y)) z)) with
    (Cel (sub_hom rho (view (cell To g A x y))) (sub rho z)).
  rewrite <- view_substitution.
  change (sub_ty rho (cell To g A x y)) with (cell To g (sub_ty rho A) (sub rho x) (sub rho y)).
  destruct (directed_cell_inverse_shape g A x y z) as [first second].
  destruct (directed_cell_inverse_shape g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho z))
    as [first' second'].
  rewrite first, second, first', second', !subst_eq_, subst_arrow_of, subst_hom_with_face,
    !subst_hom_set_gap, !view_substitution.
  now split.
Qed.

Lemma groupoid_inverse_substitution rho g k C :
  sub_ty rho (fst (grpd g (S k) C)) = fst (grpd g (S k) (sub rho C)).
Proof.
  unfold grpd. cbn [fst].
  rewrite <- AbsolutePositiveDelta.absolute_ev_substitution.
  exact (Logic.proj1 (directed_inverse_pair_substitution rho g
    (level_ty g k (cell_object g (S k) C) C (ends g (S k) C))
    (fst (ends g (S k) C k)) (snd (ends g (S k) C k)) (term (ev g (S k) C)) (var 0))).
Qed.

Lemma groupoid_comparison_substitution rho g k C e :
  sub_ty rho (snd (grpd g (S k) C) e) = snd (grpd g (S k) (sub rho C)) (sub rho e).
Proof.
  unfold grpd. cbn [snd].
  rewrite <- AbsolutePositiveDelta.absolute_ev_substitution.
  exact (Logic.proj2 (directed_inverse_pair_substitution rho g
    (level_ty g k (cell_object g (S k) C) C (ends g (S k) C))
    (fst (ends g (S k) C k)) (snd (ends g (S k) C k)) (term (ev g (S k) C)) e)).
Qed.
