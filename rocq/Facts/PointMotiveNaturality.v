(* A comparison supplied in an equality-point context closes a naturality
   square when its reflexive instance agrees with the prescribed center. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition EqualityActionComputation EqualityCongruenceTyping
  ContractionReflexivity ContractionReflexivityTyping RenamingInduction EqualityDifferenceReadback EqualityPathTransport EqualityPointElimination EqualityTargetTransportLaws
  EqualityTelescopeFormation EqualityTransportPrefixCancellation Presupposition RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.

Section Naturality.
Context (g : nat) (A0 : ty) (a b M x eta0 eta : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition E := [eq_point_type true g A x; A].
Local Definition shift i := var (2+i).
Local Definition shifted := sub (up_sub 1 shift) M.
Local Definition image t := M[! [t]].
Local Definition open_image := shifted[! [var 1]].
Local Definition opened := eqT (wk_ty 2 A) (var 1) open_image.
Local Definition at_point y p := eta[! [p;y]].
Local Definition id := refl (inverse_hom g A) x.
Local Definition action y p := square_result_congruence g A A M x y p.
Local Definition left y p := target_transport g A x y (image y) p (at_point y p).
Local Definition right y p := target_transport g A x (image x) (image y) eta0 (action y p).
Definition point_motive_naturality_type y p :=
  eqT (cell Eq g A x (image y)) (left y p) (right y p).
Local Definition open_path := square_result_congruence g (wk_ty 2 A) (wk_ty 2 A)
  shifted (wk 2 x) (var 1) (var 0).
Local Definition motive := eqT (cell Eq g (wk_ty 2 A) (wk 2 x) open_image)
  (target_transport g (wk_ty 2 A) (wk 2 x) (var 1) open_image (var 0) eta)
  (target_transport g (wk_ty 2 A) (wk 2 x) (wk 2 (image x)) open_image (wk 2 eta0) open_path).

Local Lemma shifted_at y p : sub (up_sub 1 (at_ [p;y])) shifted = M.
Proof.
  unfold shifted, shift. transitivity (sub (up_sub 1 var) M).
  - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
  - apply sub_tm_identity, up_sub_identity. intros i; reflexivity.
Qed.
Local Lemma motive_at y p : motive[^ [p;y]] = point_motive_naturality_type y p.
Proof.
  unfold motive, point_motive_naturality_type, open_image, open_path, left, right, action, at_point, image.
  rewrite subst_eqT, !target_transport_substitution, constant_result_congruence_substitution, shifted_at.
  change ((cell Eq g (wk_ty 2 A) (wk 2 x) (shifted[! [var 1]]))[^ [p;y]])
    with (cell Eq g ((wk_ty 2 A)[^ [p;y]]) ((wk 2 x)[! [p;y]]) ((shifted[! [var 1]])[! [p;y]])).
  rewrite !subst_instantiated_source. cbn [sub_args map length].
  rewrite shifted_at, !(SourceSubstitution.subst_args_cancel_wk [p;y]).
  pose proof (EqualityCongruenceTyping.cancel_type_weakening A [p;y]) as drop.
  cbn [length] in drop. rewrite !drop. reflexivity.
Qed.

Definition point_motive_naturality_with_center y p center :=
  con (ordinary_motive (ePt true g A x)) motive center [p;y].

Theorem point_motive_naturality_application_typed Sigma Gamma y p center :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x (image x))) ->
  derivable Sigma (j_tm (E ++ Gamma) eta opened) ->
  derivable Sigma (j_tm Gamma center (point_motive_naturality_type x id)) ->
  derivable Sigma (j_tm Gamma (point_motive_naturality_with_center y p center) (point_motive_naturality_type y p)).
Proof.
  intros checked At xt yt pt Mt eta0t et center_t.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma true g A x y p checked At xt gap yt pt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (constant_body_weaken_under_input Sigma Gamma E A A M checked frame Mt) as M'.
  cbn [E length] in M'. fold shift shifted in M'.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked frame xt) as x'.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Mt xt) as imx.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked frame imx) as imx'.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked frame eta0t) as eta0'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true g A x) frame eq_refl) as p'.
  cbn [E length] in x', imx', eta0'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 x)) (var 1)))) in p'.
  rewrite wk_ty_plus, wk_add in p'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x')) as A'.
  assert (A_weak : wk_ty 2 A = cell Eq g (wk_ty 2 A0) (wk 2 a) (wk 2 b)).
  { unfold A,wk_ty. rewrite !ren_ty_as_sub, !wk_as_sub. reflexivity. }
  assert (shape : forall s t, eqT (wk_ty 2 A) s t = cell Eq g (wk_ty 2 A) s t).
  { intros s t. rewrite A_weak in A' |- *. exact (formed_higher_equality_type _ _ _ _ _ _ s t A'). }
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { rewrite A_weak. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (x_im : shifted[! [wk 2 x]] = wk 2 (image x)).
  { unfold shifted, image, shift.
    rewrite (wk_as_sub 2 (M[! [x]])), subst_instantiated_source.
    cbn [sub_args map length]. now rewrite <- (wk_as_sub 2 x). }
  assert (refl_ok : forall t, derivable Sigma (j_tm (E ++ Gamma) t (wk_ty 2 A)) ->
    derivable Sigma (j_tm (E ++ Gamma) (reflT (wk_ty 2 A) t) (eqT (wk_ty 2 A) t t))).
  { rewrite A_weak in A' |- *. intros t tt. exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t A' tt). }
  pose proof (constant_result_congruence_typed Sigma (E ++ Gamma) g (wk_ty 2 A) (wk_ty 2 A) shifted
    (wk 2 x) (var 1) (var 0) checked A' A' gap' refl_ok M' x' y' p') as path_t.
  rewrite x_im, shape in path_t. fold open_image open_path in path_t.
  unfold opened in et. rewrite shape in et.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked et))) as [_ out_t].
  assert (eta0_open : derivable Sigma (j_tm (E ++ Gamma) (wk 2 eta0)
    (cell Eq g (wk_ty 2 A) (wk 2 x) (wk 2 (image x))))).
  { exact eta0'. }
  pose proof (target_transport_typed Sigma (E ++ Gamma) g (wk_ty 2 A) (wk 2 x) (var 1) open_image
    (var 0) eta checked A' gap' x' y' out_t p' et) as from.
  pose proof (target_transport_typed Sigma (E ++ Gamma) g (wk_ty 2 A) (wk 2 x) (wk 2 (image x)) open_image
    (wk 2 eta0) open_path checked A' gap' x' imx' out_t eta0_open path_t) as to.
  assert (M_type : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked from)).
    - exact from.
    - exact to. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (seed : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data g A x]))).
  { unfold eq_point_data. rewrite motive_at. exact center_t. }
  unfold point_motive_naturality_with_center.
  rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma true g A x y p motive center At xt gap M_type guard seed yt pt).
Qed.
Theorem point_motive_naturality_with_center_typed Sigma Gamma y p center :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x (image x))) ->
  derivable Sigma (j_tm (E ++ Gamma) eta opened) ->
  derivable Sigma (j_tm Gamma center (point_motive_naturality_type x id)) ->
  exists result, derivable Sigma (j_tm Gamma result (point_motive_naturality_type y p)).
Proof.
  intros checked At xt yt pt Mt eta0t et center_t.
  exists (point_motive_naturality_with_center y p center).
  exact (point_motive_naturality_application_typed Sigma Gamma y p center checked At xt yt pt Mt eta0t et center_t).
Qed.

Local Definition image_id := refl (inverse_hom g A) (image x).
Local Definition center_span := cell Eq g A x (image x).
Local Definition center_mid := target_transport g A x (image x) (image x) eta0 image_id.
Local Definition center_left beta :=
  equality_path_rebase true g center_span (left x id) (at_point x id) eta0
    (target_transport_reflexivity g A x (image x) (at_point x id)) beta.
Local Definition center_right :=
  equality_path_rebase true g center_span (right x id) center_mid eta0
    (target_transport_witness_change g A x (image x) (image x) eta0 (action x id) image_id
      (constant_result_congruence_beta g A A M x))
    (target_transport_right_identity g A (image x) x eta0).
Definition point_motive_naturality_center beta :=
  equality_path_rebase false g center_span (left x id) eta0 (right x id) (center_left beta) center_right.

Theorem point_motive_naturality_center_typed Sigma Gamma beta :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x (image x))) ->
  derivable Sigma (j_tm Gamma beta (eqT (cell Eq g A x (image x)) (at_point x id) eta0)) ->
  derivable Sigma (j_tm Gamma (point_motive_naturality_center beta) (point_motive_naturality_type x id)).
Proof.
  intros checked At xt Mt eta0t beta_t.
  set (span := cell Eq g A x (image x)).
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (constant_body_instance _ _ _ _ _ _ checked Mt xt) as imx_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eta0t)) as span_t.
  assert (shape : forall s t, eqT span s t = cell Eq g span s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_t). }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  fold span in beta_t.
  pose proof beta_t as beta_edge. rewrite shape in beta_edge.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked beta_edge))) as [moved_t _].
  pose proof (target_transport_reflexivity_typed g A x (image x) (at_point x id)
    Sigma Gamma checked At gap xt imx_t moved_t) as left_beta.
  change (derivable Sigma (j_tm Gamma (target_transport_reflexivity g A x (image x) (at_point x id))
    (eqT span (left x id) (at_point x id)))) in left_beta.
  assert (idt : derivable Sigma (j_tm Gamma id (cell Eq g A x x))).
  { unfold id. apply (ContractionReflexivity.refl_at_typed Sigma Gamma g A x x).
    apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ gap). }
  assert (refl_shape : forall t, reflT A t = refl (inverse_hom g A) t).
  { intro t. unfold reflT, inverse_hom, last_gap, A.
    cbn [view with_face set_gap faces]. now destruct (faces (view A0)). }
  pose proof (constant_result_congruence_typed Sigma Gamma g A A M x x id
    checked At At gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At) Mt xt xt idt) as act.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ act) as ap_beta.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ At imx_t) as im_id.
  assert (A_shape : forall s t, eqT A s t = cell Eq g A s t).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  rewrite A_shape in act, im_id, ap_beta.
  rewrite refl_shape in im_id, ap_beta.
  pose proof (target_transport_witness_change_typed g A x (image x) (image x) eta0 Sigma Gamma
    (action x id) (refl (inverse_hom g A) (image x)) (constant_result_congruence_beta g A A M x)
    checked At gap xt imx_t imx_t eta0t act im_id ap_beta) as right_beta.
  set (mid := target_transport g A x (image x) (image x) eta0 (refl (inverse_hom g A) (image x))).
  pose proof (target_transport_right_identity_typed g A (image x) Sigma Gamma x eta0
    checked At gap xt imx_t eta0t) as step.
  change (derivable Sigma (j_tm Gamma (target_transport_right_identity g A (image x) x eta0)
    (eqT span mid eta0))) in step.
  fold span mid right in right_beta.
  rewrite shape in left_beta, right_beta, step.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked left_beta))) as [left_t _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked right_beta))) as [right_t mid_t].
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (left x id) (at_point x id) eta0 _ beta
    checked span_t span_gap left_t moved_t eta0t left_beta beta_edge) as lf.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (right x id) mid eta0 _ _
    checked span_t span_gap right_t mid_t eta0t right_beta step) as rg.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (left x id) eta0 (right x id) _ _
    checked span_t span_gap left_t eta0t right_t lf rg) as out.
  rewrite <- shape in out. exact out.
Qed.
Theorem point_motive_naturality_center_inhabited Sigma Gamma beta :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x (image x))) ->
  derivable Sigma (j_tm Gamma beta (eqT (cell Eq g A x (image x)) (at_point x id) eta0)) ->
  exists center, derivable Sigma (j_tm Gamma center (point_motive_naturality_type x id)).
Proof.
  intros checked At xt Mt eta0t beta_t.
  exists (point_motive_naturality_center beta).
  exact (point_motive_naturality_center_typed Sigma Gamma beta checked At xt Mt eta0t beta_t).
Qed.
Section Compare.
Context (y p q c d left_nat right_nat : tm).
Local Definition span := cell Eq g A x (image y).
Local Definition cap_right := target_transport_witness_change g A x (image x) (image y) eta0 (action y p) (action y q) c.
Local Definition right_step :=
  equality_path_rebase true g span (left y p) (right y p) (right y q) left_nat cap_right.
Local Definition left_step :=
  equality_path_rebase false g span (left y p) (right y q) (left y q) right_step right_nat.
Local Definition q_align := target_transport_witness_change g A x y (image y) q (at_point y p) (at_point y q) d.
Local Definition final := target_transport g A x y (image y) q (at_point y p).
Local Definition same_suffix :=
  equality_path_rebase false g span (left y p) (left y q) final left_step q_align.
Definition point_motive_path_reflect :=
  target_transport_cancel_prefix g A x y (image y) (at_point y p) p q same_suffix.

Theorem point_motive_path_reflect_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g A x y)) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm Gamma eta0 (cell Eq g A x (image x))) ->
  derivable Sigma (j_tm Gamma c (eqT (cell Eq g A (image x) (image y)) (action y p) (action y q))) ->
  derivable Sigma (j_tm Gamma d (eqT (cell Eq g A y (image y)) (at_point y p) (at_point y q))) ->
  derivable Sigma (j_tm Gamma left_nat (point_motive_naturality_type y p)) ->
  derivable Sigma (j_tm Gamma right_nat (point_motive_naturality_type y q)) ->
  derivable Sigma (j_tm Gamma point_motive_path_reflect (eqT (cell Eq g A x y) p q)).
Proof.
  intros checked At xt yt pt qt Mt eta0t ct dt lp rp.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (constant_body_instance _ _ _ _ _ _ checked Mt xt) as imx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Mt yt) as imy.
  assert (path_t : forall v w, derivable Sigma (j_tm Gamma v A) -> derivable Sigma (j_tm Gamma w A) ->
    derivable Sigma (j_ty Gamma (cell Eq g A v w))).
  { intros v w vt wt. apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ gap). }
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ (path_t _ _ imx imy)) in ct.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ (path_t _ _ yt imy)) in dt.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked ct))) as [ap aq].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked dt))) as [ep eq].
  rewrite <- (formed_higher_equality_type _ _ _ _ _ _ _ _ (path_t _ _ imx imy)) in ct.
  rewrite <- (formed_higher_equality_type _ _ _ _ _ _ _ _ (path_t _ _ yt imy)) in dt.
  pose proof (target_transport_witness_change_typed g A x (image x) (image y) eta0 Sigma Gamma
    (action y p) (action y q) c checked At gap xt imx imy eta0t ap aq ct) as right_c.
  pose proof (target_transport_witness_change_typed g A x y (image y) q Sigma Gamma
    (at_point y p) (at_point y q) d checked At gap xt yt imy qt ep eq dt) as same_c.
  assert (span_type : derivable Sigma (j_ty Gamma span)) by exact (path_t _ _ xt imy).
  assert (shape : forall v w, eqT span v w = cell Eq g span v w).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ span_type). }
  assert (span_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  unfold point_motive_naturality_type in lp,rp. fold span right left in lp,rp.
  fold cap_right right span in right_c. fold q_align final left span in same_c.
  rewrite shape in lp,rp,right_c,same_c.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked lp))) as [lp_t rp_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked rp))) as [lq_t rq_t].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked same_c))) as [end_t _].
  pose proof (equality_path_rebase_typed Sigma Gamma true g span (left y p) (right y p) (right y q)
    left_nat cap_right checked span_type span_gap lp_t rp_t rq_t lp right_c) as step1.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (left y p) (right y q) (left y q)
    right_step right_nat checked span_type span_gap lp_t rq_t lq_t step1 rp) as step2.
  pose proof (equality_path_rebase_typed Sigma Gamma false g span (left y p) (left y q) final
    left_step q_align checked span_type span_gap lp_t lq_t end_t step2 same_c) as step3.
  rewrite <- shape in step3.
  exact (target_transport_cancel_prefix_typed g A x y (image y) (at_point y p) p q same_suffix
    Sigma Gamma checked At gap xt yt imy ep pt qt step3).
Qed.
End Compare.
End Naturality.
