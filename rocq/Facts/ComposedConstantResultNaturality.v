(* Naturality for two composite maps with chosen representatives of their path actions. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConstantResultCongruenceComposition ConstantResultNaturality
  ContractionReflexivityTyping EqualityDifferenceReadback EqualityPathTransport EqualityTargetTransportLaws
  Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Naturality.
Context (g : nat) (A0 B0 C0 D0 : ty) (a a' b b' c c' d d' F H G I eta x y p left_path right_path : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition C := cell Eq g C0 c c'.
Local Definition D := cell Eq g D0 d d'.
Local Definition F0 := compose_open_terms H F.
Local Definition G0 := compose_open_terms I G.
Local Definition f t := F0[! [t]].
Local Definition k t := G0[! [t]].
Local Definition e t := eta[! [t]].
Local Definition path t z := cell Eq g D t z.
Local Definition span := path (f x) (k y).
Local Definition app T U M x y p := square_result_congruence g T U M x y p.
Local Definition action T M N :=
  app T D N (M[! [x]]) (M[! [y]]) (app A T M x y p).
Local Definition lf := action B F H.
Local Definition rg := action C G I.
Local Definition in_left := app A D F0 x y p.
Local Definition in_right := app A D G0 x y p.
Local Definition left t := target_transport g D (f x) (f y) (k y) t (e y).
Local Definition right t := target_transport g D (f x) (k x) (k y) (e x) t.

Theorem composed_constant_result_naturality_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_ty Gamma D) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) H (wk_ty 1 D)) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 C)) ->
  derivable Sigma (j_tm (C :: Gamma) I (wk_ty 1 D)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 D) F0 G0)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma (e x) (path (f x) (k x))) ->
  derivable Sigma (j_tm Gamma (e y) (path (f y) (k y))) ->
  derivable Sigma (j_tm Gamma left_path (path (f x) (f y))) ->
  derivable Sigma (j_tm Gamma right_path (path (k x) (k y))) ->
  forall left_cap right_cap,
    derivable Sigma (j_tm Gamma left_cap (eqT (path (f x) (f y)) left_path lf)) ->
    derivable Sigma (j_tm Gamma right_cap (eqT (path (k x) (k y)) right_path rg)) ->
    exists naturality, derivable Sigma (j_tm Gamma naturality (eqT span (left left_path) (right right_path))).
Proof.
  intros checked At Bt Ct Dt Ft Ht Gt It eta_t xt yt pt ex ey Ltype Rtype lc rc lct rct.
  pose proof (compose_open_terms_typed Sigma Gamma A B D H F checked Ht Ft) as F0t.
  pose proof (compose_open_terms_typed Sigma Gamma A C D I G checked It Gt) as G0t.
  pose proof (constant_result_congruence_composition_typed g A0 B0 D0 a a' b b' d d' H F x Sigma Gamma y p
    checked At Bt Dt xt yt pt Ft Ht) as left_comp.
  pose proof (constant_result_congruence_composition_typed g A0 C0 D0 a a' c c' d d' I G x Sigma Gamma y p
    checked At Ct Dt xt yt pt Gt It) as right_comp.
  pose proof (constant_result_naturality_typed g A0 D0 a a' d d' F0 G0 eta x Sigma Gamma y p
    checked At Dt xt yt pt F0t G0t eta_t) as natural.
  pose proof (constant_body_instance _ _ _ _ _ _ checked F0t xt) as fx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked F0t yt) as fy.
  pose proof (constant_body_instance _ _ _ _ _ _ checked G0t xt) as kx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked G0t yt) as ky.
  assert (shape : forall x y, eqT D x y = path x y)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Dt)).
  assert (typed_action : forall M, derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 D)) ->
    derivable Sigma (j_tm Gamma (app A D M x y p) (path (M[! [x]]) (M[! [y]])))).
  { intros M Mt. rewrite <- shape.
    assert (A_gap : derivable Sigma (j_side (s_gap Eq g A)))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    apply constant_result_congruence_typed; try assumption.
    exact (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z Dt). }
  pose proof (typed_action _ F0t) as in_left_type.
  pose proof (typed_action _ G0t) as in_right_type.
  unfold F0 in in_left_type. unfold G0 in in_right_type.
  assert (D_gap : derivable Sigma (j_side (s_gap Eq g D)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  (* Coerce both composition comparisons to the endpoints of the naturality square. *)
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_composition g A0 B0 D0 a a' b b' d d' H F x y p)
    (eqT (eqT D (H[! [F[! [x]]]]) (H[! [F[! [y]]]])) in_left lf))) in left_comp.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_composition g A0 C0 D0 a a' c c' d d' I G x y p)
    (eqT (eqT D (I[! [G[! [x]]]]) (I[! [G[! [y]]]])) in_right rg))) in right_comp.
  rewrite <- !compose_open_terms_instance in left_comp,right_comp.
  rewrite shape in left_comp,right_comp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Ltype)) as Lspan.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked Rtype)) as Rspan.
  assert (L_shape : forall s t, eqT (path (f x) (f y)) s t = cell Eq g (path (f x) (f y)) s t)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Lspan)).
  assert (R_shape : forall s t, eqT (path (k x) (k y)) s t = cell Eq g (path (k x) (k y)) s t)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Rspan)).
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_composition g A0 B0 D0 a a' b b' d d' H F x y p)
    (eqT (path (f x) (f y)) in_left lf))) in left_comp.
  change (derivable Sigma (j_tm Gamma (constant_result_congruence_composition g A0 C0 D0 a a' c c' d d' I G x y p)
    (eqT (path (k x) (k y)) in_right rg))) in right_comp.
  rewrite L_shape in left_comp,lct. rewrite R_shape in right_comp,rct.
  destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked left_comp))) as [_ lf_type].
  destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked right_comp))) as [_ rg_type].
  assert (Lgap : derivable Sigma (j_side (s_gap Eq g (path (f x) (f y)))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (Rgap : derivable Sigma (j_side (s_gap Eq g (path (k x) (k y)))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_path_rebase_typed Sigma Gamma false g (path (f x) (f y)) _ _ _ _ _
    checked Lspan Lgap in_left_type lf_type Ltype left_comp lct) as from_left.
  pose proof (equality_path_rebase_typed Sigma Gamma false g (path (k x) (k y)) _ _ _ _ _
    checked Rspan Rgap in_right_type rg_type Rtype right_comp rct) as from_right.
  rewrite <- L_shape in from_left. rewrite <- R_shape in from_right.
  pose proof (target_transport_path_change_typed g D (f x) (f y) (k y) (e y) Sigma Gamma
    in_left left_path _ checked Dt D_gap fx fy ky ey in_left_type Ltype from_left) as move_left.
  pose proof (target_transport_witness_change_typed g D (f x) (k x) (k y) (e x) Sigma Gamma
    in_right right_path _ checked Dt D_gap fx kx ky ex in_right_type Rtype from_right) as move_right.
  pose proof (target_transport_typed Sigma Gamma g D _ _ _ _ _ checked Dt D_gap fx fy ky in_left_type ey) as inner_left_type.
  pose proof (target_transport_typed Sigma Gamma g D _ _ _ _ _ checked Dt D_gap fx fy ky Ltype ey) as outer_left_type.
  pose proof (target_transport_typed Sigma Gamma g D _ _ _ _ _ checked Dt D_gap fx kx ky ex in_right_type) as inner_right_type.
  pose proof (target_transport_typed Sigma Gamma g D _ _ _ _ _ checked Dt D_gap fx kx ky ex Rtype) as outer_right_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked outer_left_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (span_shape : forall s t, eqT span s t = cell Eq g span s t)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type)).
  rewrite constant_result_naturality_type_expansion in natural.
  change (derivable Sigma (j_tm Gamma (constant_result_naturality g A0 D0 a a' d d' F0 G0 eta x y p)
    (eqT span (left in_left) (right in_right)))) in natural.
  assert (given_left : exists witness, derivable Sigma (j_tm Gamma witness (eqT span (left in_left) (left left_path)))).
  { eexists. exact move_left. }
  assert (given_right : exists witness, derivable Sigma (j_tm Gamma witness (eqT span (right in_right) (right right_path)))).
  { eexists. exact move_right. }
  destruct given_left as [mL mLt].
  destruct given_right as [mR mRt].
  assert (ide : derivable Sigma (j_tm Gamma (reflT span (left left_path)) (eqT span (left left_path) (left left_path)))).
  { exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type outer_left_type). }
  rewrite span_shape in mLt,mRt,natural,ide |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span _ _ _ _ _
    checked span_type span_gap outer_left_type outer_left_type inner_left_type ide mLt) as back.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span _ _ _ _ _
    checked span_type span_gap outer_left_type inner_left_type inner_right_type back natural) as across.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true g span _ _ _ _ _
    checked span_type span_gap outer_left_type inner_right_type outer_right_type across mRt).
Qed.
End Naturality.
