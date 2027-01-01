(* The unary source map and supplied arrow of the sliced filler classifier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering FullStarCoreBoundaries FullStarCoreProduct
  InverseResidualSubstitution NamedTermSubstitution PasteSubstitution SelfPullDataSubstitution SourceSubstitution Substitution TypedSliceProjectionSources UnaryArrowTransport.
Import ListNotations.

Theorem full_star_core_filler_generators_typed Σ Γ C X p v s G :
  let Q := gen (full_star_core_fillers C X p v s G) in
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  let W := Q 0 in let q := Q 1 in let h := Q 2 in
  let ha := thenm W (H 0) X h (H 2) in let hb := thenm W (H 0) X h (H 4) in
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ q (mapT W C)) /\
  derivable Σ (j_tm Γ h (mapT W (H 0))) /\
  derivable Σ (j_tm Γ (Q 3) (eqm W C (thenm W (H 0) C h (H 1)) q)) /\
  derivable Σ (j_tm Γ (Q 4) (arrv Cocart s W X ha hb)).
Proof.
  intros Q H W q h ha hb object.
  set (P := full_star_core_fillers C X p v s G) in *.
  assert (size : sg_size P = 8).
  { unfold P, full_star_core_fillers; destruct v; reflexivity. }
  destruct v; repeat split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object;
    try solve [rewrite size; lia].
  all: try (change (mapT W ((wk (length [W]) C)[! [W]]) = mapT W C);
    now rewrite SourceSubstitution.subst_args_cancel_wk).
  all: try (change (mapT W ((wk (length [q;W]) (H 0))[! [q;W]]) = mapT W (H 0));
    now rewrite SourceSubstitution.subst_args_cancel_wk).
  all: try (change ((eqm (var 2) (wk 1 (wk 2 C))
      (thenm (var 2) (wk 1 (wk 2 (H 0))) (wk 1 (wk 2 C)) (var 0) (wk 1 (wk 2 (H 1)))) (var 1))
      [^ [h;q;W]] = eqm W C (thenm W (H 0) C h (H 1)) q);
    unfold eqm, mapT; rewrite !wk_add, subst_eqT, InverseResidualSubstitution.subst_maps, subst_thenm;
    change (eqm W ((wk (length [h;q;W]) C)[! [h;q;W]])
      (thenm W ((wk (length [h;q;W]) (H 0))[! [h;q;W]]) ((wk (length [h;q;W]) C)[! [h;q;W]])
        h ((wk (length [h;q;W]) (H 1))[! [h;q;W]])) q =
      eqm W C (thenm W (H 0) C h (H 1)) q);
    now rewrite !SourceSubstitution.subst_args_cancel_wk).
  all: set (args := [Q 3;h;q;W]).
  all: change ((arrv Cocart s (var 3) (wk 4 X)
      (thenm (var 3) (wk 4 (H 0)) (wk 4 X) (var 1) (wk 4 (H 2)))
      (thenm (var 3) (wk 4 (H 0)) (wk 4 X) (var 1) (wk 4 (H 4))))[^args] =
      arrv Cocart s W X ha hb).
  all: unfold arrv, cellT. change (sub_ty (at_ args) (cell To (gap_at s) (maps [var 3] (wk 4 X))
      (thenm (var 3) (wk 4 (H 0)) (wk 4 X) (var 1) (wk 4 (H 2)))
      (thenm (var 3) (wk 4 (H 0)) (wk 4 X) (var 1) (wk 4 (H 4)))) = cell To (gap_at s) (maps [W] X) ha hb).
  all: cbn [sub_ty tr_ty]; fold sub; rewrite !subst_thenm.
  all: assert (cancel : forall t, (wk 4 t)[!args] = t)
      by exact (SourceSubstitution.subst_args_cancel_wk args).
  all: rewrite !cancel; unfold ha,hb; unfold args; reflexivity.
Qed.

Local Lemma unary_based_substitution f s W C a b w q o :
  sub f (core_unary_based s W C a b w q o) =
  core_unary_based s (sub f W) (sub f C) (sub f a) (sub f b) (sub f w) (sub f q) (sub f o).
Proof. now destruct s. Qed.

Local Lemma projected_core_comparison_substitution f s W X C a b r p u q o :
  let A := thenm W X C a p in let B := thenm W X C b p in
  let T := arrv Cocart s W C A B in
  sub_ty f (eqT T (post_lift_cell Cocart s W X C a b r p)
    (core_unary_based s W C A B u q o)) =
  let W' := sub f W in let X' := sub f X in let C' := sub f C in
  let a' := sub f a in let b' := sub f b in let p' := sub f p in
  let A' := thenm W' X' C' a' p' in let B' := thenm W' X' C' b' p' in
  let T' := arrv Cocart s W' C' A' B' in
  eqT T' (post_lift_cell Cocart s W' X' C' a' b' (sub f r) p')
    (core_unary_based s W' C' A' B' (sub f u) (sub f q) (sub f o)).
Proof.
  cbv zeta. rewrite subst_eqT.
  unfold post_lift_cell.
  change (sub f (term (postc (celv Cocart s W X a b r) C p))) with
    (term (sub_cel f (postc (celv Cocart s W X a b r) C p))).
  rewrite FibrationSubstitution.postc_celv_substitution.
  rewrite unary_based_substitution.
  destruct s; cbn [sub_ty tr_ty]; fold sub; now rewrite !subst_thenm.
Qed.

Local Lemma core_arrow_restricted_substitution f s W H C X h a b p g :
  sub f (full_star_core_arrow_restricted s W H C X h a b p g) =
  full_star_core_arrow_restricted s (sub f W) (sub f H) (sub f C) (sub f X)
    (sub f h) (sub f a) (sub f b) (sub f p) (sub f g).
Proof.
  unfold full_star_core_arrow_restricted. cbv zeta.
  rewrite UnaryArrowTransport.move_unary_arrow_substitution, !SelfPullDataSubstitution.subst_assoc3.
  rewrite !subst_thenm.
  change (sub f (term (pre W h (celv Cocart s H C (thenm H X C a p) (thenm H X C b p) g)))) with
    (term (sub_cel f (pre W h (celv Cocart s H C (thenm H X C a p) (thenm H X C b p) g)))).
  now rewrite pre_celv_substitution, !subst_thenm.
Qed.

Local Lemma core_arrow_substitution f s W C a b q oa ob :
  sub f (full_star_core_arrow s W C a b q oa ob) =
  full_star_core_arrow s (sub f W) (sub f C) (sub f a) (sub f b) (sub f q) (sub f oa) (sub f ob).
Proof. unfold full_star_core_arrow. rewrite NamedTermSubstitution.subst_gencoh. reflexivity. Qed.

Local Lemma core_anchor_substitution f W H C X h a p q qH oa oh :
  sub f (full_star_core_anchor W H C X h a p q qH oa oh) =
  full_star_core_anchor (sub f W) (sub f H) (sub f C) (sub f X)
    (sub f h) (sub f a) (sub f p) (sub f q) (sub f qH) (sub f oa) (sub f oh).
Proof. unfold full_star_core_anchor. rewrite NamedTermSubstitution.subst_gencoh. reflexivity. Qed.

Local Lemma substitute_weakened_tail t x args :
  sub (at_ (x :: args)) (wk 1 t) = sub (at_ args) t.
Proof.
  rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
Qed.

Local Lemma unary_followed_term s W X C p a b :
  term (followed (arrv Cocart s W X a b) C p) =
  post_lift_cell Cocart s (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 b) (var 0) (wk 1 p).
Proof.
  assert (shape : wk_ty 1 (arrv Cocart s W X a b) =
    arrv Cocart s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b)) by (destruct s; reflexivity).
  exact (f_equal (fun A => term (postc (Cel (view A) (var 0)) (wk 1 C) (wk 1 p))) shape).
Qed.

Theorem full_star_core_filler_core_kappa_typed Σ Γ C X p v s G :
  let Q := gen (full_star_core_fillers C X p v s G) in
  let H := gen (full_star_core_arrows C X p (Fam v s G)) in
  let W := Q 0 in let q := Q 1 in let h := Q 2 in let r := Q 4 in
  let M := H 0 in let a := H 2 in let b := H 4 in
  let ha := thenm W M X h a in let hb := thenm W M X h b in
  let aC := thenm M X C a p in let bC := thenm M X C b p in
  let g := full_star_core_arrow s M C aC bC (H 1) (H 3) (H 5) in
  let u := full_star_core_arrow_restricted s W M C X h a b p g in
  let o := full_star_core_anchor W M C X h a p q (H 1) (H 3) (Q 3) in
  let A := thenm W X C ha p in let B := thenm W X C hb p in
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ (Q 5)
    (eqT (arrv Cocart s W C A B)
      (post_lift_cell Cocart s W X C ha hb r p) (core_unary_based s W C A B u q o))).
Proof.
  intros Q H W q h r M a b ha hb aC bC g u o A B object.
  apply TypedSliceProjectionSources.typed_generator_from_typed_object; [exact object| |].
  - destruct v; change (5 < 8); lia.
  - set (args := [r;Q 3;h;q;W]).
    set (f := at_ args).
    set (H4 := gen (wk_sg 4 (full_star_core_arrows C X p (Fam v s G)))).
    set (W4 := var 3). set (q4 := var 2). set (h4 := var 1).
    set (C4 := wk 4 C). set (X4 := wk 4 X). set (p4 := wk 4 p).
    set (a4 := H4 2). set (b4 := H4 4).
    set (g4 := full_star_core_arrow s (H4 0) C4 (thenm (H4 0) X4 C4 a4 p4)
      (thenm (H4 0) X4 C4 b4 p4) (H4 1) (H4 3) (H4 5)).
    set (u4 := full_star_core_arrow_restricted s W4 (H4 0) C4 X4 h4 a4 b4 p4 g4).
    set (o4 := full_star_core_anchor W4 (H4 0) C4 X4 h4 a4 p4 q4 (H4 1) (H4 3) (var 0)).
    set (ha4 := thenm W4 (H4 0) X4 h4 a4).
    set (hb4 := thenm W4 (H4 0) X4 h4 b4).
    set (A4 := arrv Cocart s W4 X4 ha4 hb4).
    set (P4 := followed A4 C4 p4).
    match goal with |- ?actual = _ =>
      replace actual with ((eqT (ty_of (hom_of P4)) (term P4)
        (based (hom_of P4) (wk 1 u4) (wk 1 q4) (wk 1 o4)))[^args])
        by (destruct v; reflexivity)
    end.
    unfold P4, A4.
    rewrite FullStarCoreBoundaries.unary_followed_hom.
    set (a5 := thenm (wk 1 W4) (wk 1 X4) (wk 1 C4) (wk 1 ha4) (wk 1 p4)).
    set (b5 := thenm (wk 1 W4) (wk 1 X4) (wk 1 C4) (wk 1 hb4) (wk 1 p4)).
    change (ty_of (view (arrv Cocart s (wk 1 W4) (wk 1 C4) a5 b5))) with
      (arrv Cocart s (wk 1 W4) (wk 1 C4) a5 b5).
    change (based (view (arrv Cocart s (wk 1 W4) (wk 1 C4) a5 b5))
      (wk 1 u4) (wk 1 q4) (wk 1 o4)) with
      (core_unary_based s (wk 1 W4) (wk 1 C4) a5 b5 (wk 1 u4) (wk 1 q4) (wk 1 o4)).
    rewrite (unary_followed_term s W4 X4 C4 p4 ha4 hb4).
    unfold a5, b5. rewrite projected_core_comparison_substitution.
    unfold f, args.
    rewrite !substitute_weakened_tail.
    unfold u4, o4, g4, ha4, hb4.
    rewrite core_arrow_restricted_substitution, core_anchor_substitution,
      core_arrow_substitution, !subst_thenm.
    unfold a4, b4, H4, W4, q4, h4, C4, X4, p4.
    assert (cancel : forall t, (wk 4 t)[! [Q 3;h;q;W]] = t)
      by exact (SourceSubstitution.subst_args_cancel_wk [Q 3;h;q;W]).
    assert (gen_action : forall k,
      (gen (wk_sg 4 (full_star_core_arrows C X p (Fam v s G))) k)[! [Q 3;h;q;W]] = H k)
      by exact (fun k => SourceSubstitution.subst_args_cancel_wk [Q 3;h;q;W] (H k)).
    rewrite !gen_action, !cancel. reflexivity.
Qed.
