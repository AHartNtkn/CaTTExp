(* Read both inverse witnesses on the exact native post of a vertical arrow. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CellMapBoundarySection CellPostedTopReadout DirectedCellModel
  DirectedLevelPost FibrationUnaryWhiskering GroupoidEvaluation MovedUnaryInverse Presupposition
  RestrictedGroupoidObservation RestrictedGroupoidTransport ResultTypeFormation UnaryArrowTransport
  UnaryPostedBoundaryPaths UnaryPostedTopCenter UnaryPostWhiskSyntax UnaryPostWhiskTemplate
  VerticalCellPullback VerticalGroupoidDatum VerticalRestrictedPair.
Import ListNotations.

Local Lemma restricted_rank0_inverse_type g X W q :
  g <= 1 ->
  fst (restricted_groupoid_datum g 0 X W q) =
    cell Eq g (maps [W] X) (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0)))
      (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0))).
Proof. intro gap. now rewrite restricted_groupoid_inverse_boundary by exact gap. Qed.

Local Lemma rank0_posted_inverse_type g X W q B p :
  g <= 1 ->
  ty_of (unary_post_result_hom B p (view (fst (restricted_groupoid_datum g 0 X W q)))) =
    cell Eq g (maps [W] B)
      (thenm W X B (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0))) p)
      (thenm W X B (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0))) p).
Proof.
  intro gap. rewrite restricted_rank0_inverse_type by exact gap.
  change (view (cell Eq g (maps [W] X)
    (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0)))
    (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0))))) with
    (with_face (Hom (Some ([W],X)) g []) Eq
      (thenm W (cell_object g 1 X) X q (fst (ends g 1 X 0)))
      (thenm W (cell_object g 1 X) X q (snd (ends g 1 X 0)))).
  rewrite unary_post_result_type_snoc.
  destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Definition vertical_native_post g X B p := postc (vertical_pullback_cell g 0 X B p) B p.

Definition vertical_native_inverse_pair g X B p :=
  let W := vertical_cell_pullback g 0 X B p in
  let U := cell_object g 1 X in let V := cell_object g 1 B in
  let q := vertical_cell_projection g 0 X B p in
  let h := cell_post_map g 0 X B p in
  let a := fst (ends g 1 X 0) in let b := snd (ends g 1 X 0) in
  let z := term (ev g 1 X) in let P := cell_sg g 1 B in
  let args := unary_post_top_args g U X B a b z p in
  let first := cell_lift_map_boundary g B U (nth 2 args (var 0)) (nth 1 args (var 0))
    (nth 0 args (var 0)) true in
  let second := cell_lift_map_boundary g B U (nth 2 args (var 0)) (nth 1 args (var 0))
    (nth 0 args (var 0)) false in
  let l := posted_boundary_path W U V X B q h (gen P 1) a p first in
  let r := posted_boundary_path W U V X B q h (gen P 2) b p second in
  let A := thenm W X B (thenm W U X q a) p in let D := thenm W X B (thenm W U X q b) p in
  let A' := thenm W V B (vertical_target_post g 0 X B p) (gen P 1) in
  let D' := thenm W V B (vertical_target_post g 0 X B p) (gen P 2) in
  let z_native := term (vertical_native_post g X B p) in
  let z_target := term (restricted_evaluation g 0 B W (vertical_target_post g 0 X B p)) in
  let moved := unary_move_back_comparison g W B A D A' D' l r z_native z_target
    (cell_post_top_readout g W U X B q a b z p) in
  let '(ei,cmp) := vertical_restricted_pair g 0 X B p in
  (moved_unary_inverse_path g W B A D A' D' l r ei,
   moved_unary_inverse_comparison g W B A D A' D' z_native z_target l r ei moved cmp).

Local Lemma rank1_eval_shape g X :
  let P := cell_sg g 1 X in
  ev g 1 X = Cel (Hom (Some ([gen P 0],X)) g [(To,gen P 1,gen P 2)]) (gen P 3).
Proof.
  intro P. assert (shape : hom_of (ev g 1 X) = Hom (Some ([gen P 0],X)) g [(To,gen P 1,gen P 2)]).
  { rewrite VerticalGroupoidDatum.vertical_ev_shape,DirectedLevelPost.directed_level_hom_snoc. reflexivity. }
  assert (z : term (ev g 1 X) = gen P 3) by reflexivity.
  destruct (ev g 1 X) as [K t].
  change (K = Hom (Some ([gen P 0],X)) g [(To,gen P 1,gen P 2)]) in shape.
  change (t = gen P 3) in z. now subst.
Qed.

Local Lemma restricted_rank1_shape g X W q :
  g <= 1 ->
  let U := cell_object g 1 X in
  let a := thenm W U X q (fst (ends g 1 X 0)) in
  let b := thenm W U X q (snd (ends g 1 X 0)) in
  let c := restricted_evaluation g 0 X W q in
  c = Cel (view (unary_arrow g W X a b)) (term c).
Proof.
  intros gap U a b c.
  assert (H : hom_of (ev g 1 X) = Hom (Some ([U],X)) g [(To,fst (ends g 1 X 0),snd (ends g 1 X 0))]).
  { rewrite VerticalGroupoidDatum.vertical_ev_shape,DirectedLevelPost.directed_level_hom_snoc. reflexivity. }
  unfold c,restricted_evaluation.
  destruct (ev g 1 X) as [K t]. cbn [hom_of] in H. subst K.
  apply UnaryPostedTopCenter.pre_arrow_input_shape; exact gap.
Qed.

Local Lemma vertical_native_post_shape g X B p :
  g <= 1 ->
  let W := vertical_cell_pullback g 0 X B p in let U := cell_object g 1 X in
  let q := vertical_cell_projection g 0 X B p in
  let a := thenm W X B (thenm W U X q (fst (ends g 1 X 0))) p in
  let b := thenm W X B (thenm W U X q (snd (ends g 1 X 0))) p in
  let z := term (vertical_native_post g X B p) in
  vertical_native_post g X B p = Cel (view (unary_arrow g W B a b)) z.
Proof.
  intros gap W U q a b z.
  assert (source : vertical_pullback_cell g 0 X B p =
    Cel (view (unary_arrow g W X (thenm W U X q (fst (ends g 1 X 0)))
      (thenm W U X q (snd (ends g 1 X 0))))) (term (vertical_pullback_cell g 0 X B p))).
  { apply restricted_rank1_shape. exact gap. }
  assert (out_hom : hom_of (vertical_native_post g X B p) = view (unary_arrow g W B a b)).
  { unfold vertical_native_post. rewrite source.
    change (view (unary_arrow g W X (thenm W U X q (fst (ends g 1 X 0)))
      (thenm W U X q (snd (ends g 1 X 0))))) with
      (with_face (Hom (Some ([W],X)) g [])
        To (thenm W U X q (fst (ends g 1 X 0))) (thenm W U X q (snd (ends g 1 X 0)))).
    rewrite unary_post_whisk_hom by discriminate.
    rewrite unary_post_result_hom_snoc.
    destruct g as [|[|g]]; try lia; reflexivity. }
  fold (vertical_native_post g X B p) in z.
  unfold z. rewrite <- out_hom. destruct (vertical_native_post g X B p); reflexivity.
Qed.

Local Lemma vertical_native_post_typed Sigma Gamma g X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let W := vertical_cell_pullback g 0 X B p in let U := cell_object g 1 X in
  let q := vertical_cell_projection g 0 X B p in
  let a := thenm W U X q (fst (ends g 1 X 0)) in
  let b := thenm W U X q (snd (ends g 1 X 0)) in
  derivable Sigma (j_tm Gamma (term (vertical_native_post g X B p))
    (unary_arrow g W B (thenm W X B a p) (thenm W X B b p))).
Proof.
  intros checked gap Xt Bt pt W U q a b.
  set (z := term (vertical_pullback_cell g 0 X B p)).
  pose proof (vertical_cell_pullback_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as Wt.
  destruct (vertical_pullback_cell_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt)
    as [form zt].
  assert (source : vertical_pullback_cell g 0 X B p =
    Cel (view (unary_arrow g W X a b)) z) by (apply restricted_rank1_shape; exact gap).
  fold z in zt. rewrite source in form, zt.
  change (derivable Sigma (j_ty Gamma (unary_arrow g W X a b))) in form.
  change (derivable Sigma (j_tm Gamma z (unary_arrow g W X a b))) in zt.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ form) as [at' bt'].
  set (s := match g with 0 => Before | S _ => After end).
  assert (sg : gap_at s = g) by (destruct g as [|[|g]]; [reflexivity|reflexivity|lia]).
  assert (z't : derivable Sigma (j_tm Gamma z (arrv Cocart s W X a b)))
    by now rewrite (UnaryPostedTopCenter.posted_arrv g s W X a b sg).
  pose proof (post_lift_cell_typed Sigma Gamma Cocart s W X B a b z p
    checked Wt Xt Bt at' bt' z't pt) as posted.
  unfold post_lift_cell in posted.
  rewrite (UnaryPostedTopCenter.posted_celv g s _ _ _ _ _ sg),
    (UnaryPostedTopCenter.posted_arrv g s _ _ _ _ sg) in posted.
  unfold vertical_native_post. rewrite source at 1. exact posted.
Qed.

Local Lemma vertical_native_post_map_boundary_typed Sigma Gamma g X B p (first : bool) :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let W := vertical_cell_pullback g 0 X B p in let U := cell_object g 1 X in
  let V := cell_object g 1 B in let q := vertical_cell_projection g 0 X B p in
  let h := cell_post_map g 0 X B p in
  let f := if first then fst (ends g 1 X 0) else snd (ends g 1 X 0) in
  let j := if first then fst (ends g 1 B 0) else snd (ends g 1 B 0) in
  let args := unary_post_top_args g U X B (fst (ends g 1 X 0)) (snd (ends g 1 X 0)) (term (ev g 1 X)) p in
  let beta := cell_lift_map_boundary g B U (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) first in
  derivable Sigma (j_tm Gamma (posted_boundary_path W U V X B q h j f p beta)
    (eqm W B (thenm W V B (thenm W U V q h) j) (thenm W X B (thenm W U X q f) p))).
Proof.
  intros checked gap Xt Bt pt W U V q h f j args beta.
  set (a := fst (ends g 1 X 0)). set (b := snd (ends g 1 X 0)). set (z := term (ev g 1 X)).
  set (al := thenm U X B a p). set (bl := thenm U X B b p).
  set (zl := nth 0 args (var 0)).
  destruct (universal_directed_face_types Sigma Gamma g 0 X checked gap Xt) as [Ut Xfaces].
  destruct (universal_directed_face_types Sigma Gamma g 0 B checked gap Bt) as [Vt Bfaces].
  cbv zeta in Ut,Vt,Xfaces,Bfaces. fold U V in Ut,Vt,Xfaces,Bfaces.
  destruct (Xfaces 0 ltac:(lia)) as [a_t b_t]. fold a b in a_t,b_t.
  destruct (Bfaces 0 ltac:(lia)) as [j0_t j1_t].
  assert (ft : derivable Sigma (j_tm Gamma f (maps [U] X))) by (unfold f; destruct first; assumption).
  assert (jt : derivable Sigma (j_tm Gamma j (maps [V] B))) by (unfold j; destruct first; assumption).
  pose proof (groupoid_evaluation_typed Sigma Gamma g 0 X checked gap Xt) as zt.
  change (derivable Sigma (j_tm Gamma z (unary_arrow g U X a b))) in zt.
  destruct (CellPostedTopReadout.post_top_source_typed Sigma Gamma g U X B a b z p
    checked gap Ut Xt Bt a_t b_t zt pt) as [al_t [bl_t model]].
  cbv zeta in al_t,bl_t,model. fold al bl in al_t,bl_t.
  assert (chosen : derivable Sigma (j_tm Gamma (if first then al else bl) (maps [U] B)))
    by (destruct first; assumption).
  destruct (cell_map_boundary_section_typed Sigma Gamma g B U al bl zl first
    checked gap Bt Ut chosen model) as [_ [_ beta_t]].
  cbv zeta in beta_t.
  assert (beta_type : derivable Sigma (j_tm Gamma beta (eqm U B (thenm U V B h j) (thenm U X B f p)))).
  { destruct first; exact beta_t. }
  pose proof (vertical_cell_pullback_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as Wt.
  pose proof (vertical_cell_projection_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as qt.
  pose proof (cell_post_map_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as ht.
  exact (posted_boundary_path_typed Sigma Gamma W U V X B q h j f p beta
    checked Wt Ut Vt Xt Bt qt ht jt ft pt beta_type).
Qed.

Theorem vertical_native_inverse_pair_typed Sigma Gamma g X B p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let c := vertical_native_post g X B p in let '(f,s) := vertical_native_inverse_pair g X B p in
  derivable Sigma (j_tm Gamma f (inverse1 g c)) /\
  derivable Sigma (j_tm Gamma s (inverse2 g c f)).
Proof.
  intros checked gap Xt Bt pt c.
  set (W := vertical_cell_pullback g 0 X B p).
  set (U := cell_object g 1 X). set (V := cell_object g 1 B).
  set (q := vertical_cell_projection g 0 X B p). set (h := cell_post_map g 0 X B p).
  set (k := vertical_target_post g 0 X B p).
  set (P := cell_sg g 1 B).
  set (a := fst (ends g 1 X 0)). set (b := snd (ends g 1 X 0)).
  set (z := term (ev g 1 X)).
  set (args := unary_post_top_args g U X B a b z p).
  set (A := thenm W X B (thenm W U X q a) p).
  set (D := thenm W X B (thenm W U X q b) p).
  set (A' := thenm W V B k (gen P 1)).
  set (D' := thenm W V B k (gen P 2)).
  set (z_native := term c).
  set (z_target := term (restricted_evaluation g 0 B W k)).
  set (fa := cell_lift_map_boundary g B U (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) true).
  set (fb := cell_lift_map_boundary g B U (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) false).
  set (la := posted_boundary_path W U V X B q h (gen P 1) a p fa).
  set (lb := posted_boundary_path W U V X B q h (gen P 2) b p fb).
  pose proof (Logic.proj1 (universal_directed_face_types Sigma Gamma g 0 X checked gap Xt)) as Ut.
  pose proof (vertical_cell_pullback_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as Wt.
  pose proof (vertical_cell_projection_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as qt.
  fold U W q in Ut,Wt,qt.
  destruct (Logic.proj2 (universal_directed_face_types Sigma Gamma g 0 X checked gap Xt) 0 ltac:(lia))
    as [atype btype]. fold U a b in atype,btype.
  pose proof (groupoid_evaluation_typed Sigma Gamma g 0 X checked gap Xt) as zt.
  change (derivable Sigma (j_tm Gamma z (unary_arrow g U X a b))) in zt.
  pose proof (cell_post_top_readout_typed Sigma Gamma g W U X B q a b z p
    checked gap Wt Ut Xt Bt qt atype btype zt pt) as move_path.
  assert (post_map : lft P args 0 = h) by reflexivity.
  assert (source_term : UnaryPostedTopCenter.posted_pre_arrow g W U X B q a b z p = z_native).
  { unfold z_native,c,vertical_native_post,vertical_pullback_cell,restricted_evaluation.
    rewrite rank1_eval_shape. reflexivity. }
  assert (target_term : term (pre W k (Cel (Hom (Some ([V],B)) g
      [(To,gen P 1,gen P 2)]) (gen P 3))) = z_target).
  { unfold z_target,restricted_evaluation. now rewrite rank1_eval_shape. }
  unfold cell_post_top_readout_type in move_path. cbv zeta in move_path.
  fold P args V fa fb in move_path. rewrite post_map in move_path.
  unfold unary_posted_top_comparison_type in move_path. cbv zeta in move_path.
  assert (apex : gen P 0 = V) by reflexivity.
  assert (posted_q : thenm W U V q h = k) by reflexivity.
  rewrite apex,posted_q,source_term,target_term in move_path.
  fold la lb A D A' D' in move_path.
  destruct (vertical_restricted_pair g 0 X B p) as [e r] eqn:pair.
  pose proof (vertical_restricted_pair_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as pair_t.
  rewrite pair in pair_t. cbv zeta in pair_t. fold W k in pair_t.
  destruct pair_t as [et rt].
  assert (raw_target : restricted_evaluation g 0 B W k = Cel (view (unary_arrow g W B A' D')) z_target).
  { apply restricted_rank1_shape. exact gap. }
  unfold restricted_groupoid_datum in et,rt. cbn [fst snd] in et,rt.
  fold W k in et,rt. rewrite raw_target in et,rt.
  destruct (directed_cell_inverse_shape g (maps [W] B) A' D' z_target) as [inv_shape cmp_shape].
  unfold unary_arrow in et,rt. rewrite inv_shape in et. rewrite cmp_shape in rt.
  cbn [eq_ set_gap view base_of faces gap_of ty_of base_ty with_face] in et.
  change (derivable Sigma (j_tm Gamma e (cell Eq g (maps [W] B) A' D'))) in et.
  change (derivable Sigma (j_tm Gamma r (unary_arrow_eq g W B A' D'
    (arrow_of (Hom (Some ([W],B)) g []) A' D' e) z_target))) in rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as endpoints.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ endpoints) as [At' Dt'].
  (* Read the endpoints and the original arrow from the same posted model proof. *)
  assert (raw_native : c = Cel (view (unary_arrow g W B A D)) z_native).
  { apply vertical_native_post_shape. exact gap. }
  pose proof (vertical_native_post_typed Sigma Gamma g X B p checked gap Xt Bt pt) as native_t.
  change (derivable Sigma (j_tm Gamma z_native (unary_arrow g W B A D))) in native_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_t)) as ends_native.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ ends_native) as [At Dt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as target_equality.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ target_equality) as [_ target_t].
  assert (la_t : derivable Sigma (j_tm Gamma la (eqm W B A' A))).
  { exact (vertical_native_post_map_boundary_typed Sigma Gamma g X B p true checked gap Xt Bt pt). }
  assert (lb_t : derivable Sigma (j_tm Gamma lb (eqm W B D' D))).
  { exact (vertical_native_post_map_boundary_typed Sigma Gamma g X B p false checked gap Xt Bt pt). }
  pose proof (unary_move_back_comparison_typed Sigma Gamma g W B A D A' D' la lb z_native z_target
    _ gap Wt Bt At Dt At' Dt' native_t target_t la_t lb_t move_path) as back.
  unfold vertical_native_inverse_pair. cbv zeta. fold W U V q h k P a b z args fa fb la lb A D A' D' z_native z_target.
  rewrite pair,raw_native. cbv zeta.
  split.
  - exact (moved_unary_inverse_path_typed Sigma Gamma g W B A D A' D' la lb e checked gap
      Wt Bt At Dt At' Dt' la_t lb_t et).
  - destruct (directed_cell_inverse_shape g (maps [W] B) A D z_native) as [_ shape].
    unfold unary_arrow at 1. rewrite shape.
    exact (moved_unary_inverse_comparison_typed Sigma Gamma g W B A D A' D' z_native z_target la lb e
      (unary_move_back_comparison g W B A D A' D' la lb z_native z_target
        (cell_post_top_readout g W U X B q a b z p)) r
      gap Wt Bt At Dt At' Dt' native_t target_t la_t lb_t et back rt).
Qed.
