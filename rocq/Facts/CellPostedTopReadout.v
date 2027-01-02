(* Compare the source and target whiskerings of the posted cell-model lift. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsolutePositiveDiagonalComparison AbsolutePositiveSectionComparison CellMapBoundarySection
  PasteSubstitution ConeSubstitution ContractionReflexivityTyping DirectedCellModel FibrationUnaryWhiskering
  LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation OrdinaryOpenMorphism
  PlanarPostcompositionTyping Presupposition ResultTypeFormation RenamingSound RuleWidths SubstitutionJudgment SourceSubstitution TypedRenaming
  UnaryArrowTransport UnaryPostedTopCenter UnaryPostedTopCenterTransport VerticalDegeneracyPair.
Import ListNotations.
Local Abbreviation v := var.

Definition unary_post_top_args g U X B a b z p :=
  let H := Hom (Some ([U],X)) g [(To,a,b)] in
  [term (postc (Cel H z) B p);thenm U X B b p;thenm U X B a p;U].

Local Definition open_cell_post_top_type g W U X B q a b z p :=
  let args := unary_post_top_args g U X B a b z p in
  let R := nth 0 args (v 0) in let b' := nth 1 args (v 0) in let a' := nth 2 args (v 0) in
  let l := cell_open_map_boundary g B U a' b' R true in
  let r := cell_open_map_boundary g B U a' b' R false in
  unary_posted_top_comparison_type g (wk 8 W) (wk 8 U) (v 7) (wk 8 X) (wk 8 B)
    (wk 8 q) (v 3) (wk 8 a) (wk 8 b) (wk 8 z) (wk 8 p) (v 6) (v 5) (v 4) l r.

Local Definition cell_post_top_center g W U X B q a b z p :=
  let P := cell_sg g 1 B in
  let args := unary_post_top_args g U X B a b z p in
  let a' := nth 2 args (v 0) in let b' := nth 1 args (v 0) in
  let E := ordinary_motive (eMor P args) in
  let M := morphism_point P args in
  let A := cell_map_boundary_motive B U a' true in
  let B' := cell_map_boundary_motive B U b' false in
  let left := con E A (unit_l U B a') M in
  let right := con E B' (unit_l U B b') M in
  let alpha := conb E A (unit_l U B a') in let beta := conb E B' (unit_l U B b') in
  unary_posted_top_center_transport g W U X B q a b z p left right alpha beta
    (unary_posted_top_center g W U X B q a b z p).

Definition cell_post_top_readout g W U X B q a b z p :=
  let P := cell_sg g 1 B in let args := unary_post_top_args g U X B a b z p in
  con (ordinary_motive (eMor P args)) (open_cell_post_top_type g W U X B q a b z p)
    (cell_post_top_center g W U X B q a b z p) (lifts P args (sg_mor P) ++ gens P).

Definition cell_post_top_readout_type g W U X B q a b z p :=
  let P := cell_sg g 1 B in let args := unary_post_top_args g U X B a b z p in
  let R := nth 0 args (v 0) in let b' := nth 1 args (v 0) in let a' := nth 2 args (v 0) in
  let l := cell_lift_map_boundary g B U a' b' R true in
  let r := cell_lift_map_boundary g B U a' b' R false in
  unary_posted_top_comparison_type g W U (gen P 0) X B
    q (lft P args 0) a b z p (gen P 1) (gen P 2) (gen P 3) l r.

Local Lemma open_cell_post_top_type_instance g W U X B q a b z p inst :
  g <= 1 -> length inst = 8 ->
  let P := cell_sg g 1 B in let args := unary_post_top_args g U X B a b z p in
  let R := nth 0 args (v 0) in let b' := nth 1 args (v 0) in let a' := nth 2 args (v 0) in
  let left := con (ordinary_motive (eMor P args)) (cell_map_boundary_motive B U a' true) (unit_l U B a') inst in
  let right := con (ordinary_motive (eMor P args)) (cell_map_boundary_motive B U b' false) (unit_l U B b') inst in
  (open_cell_post_top_type g W U X B q a b z p)[^inst] =
  unary_posted_top_comparison_type g W U (at_ inst 7) X B q (at_ inst 3)
    a b z p (at_ inst 6) (at_ inst 5) (at_ inst 4) left right.
Proof.
  intros gap width P args R b' a' left right.
  unfold open_cell_post_top_type. cbv zeta. fold P args R b' a'.
  rewrite unary_posted_top_comparison_type_substitution by exact gap.
  rewrite <- width. rewrite !SourceSubstitution.subst_args_cancel_wk.
  unfold cell_open_map_boundary.
  rewrite !ordinary_open_morphism_section_instance by (rewrite width; reflexivity).
  reflexivity.
Qed.

Local Lemma post_top_source_typed Sigma Gamma g U X B a b z p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) -> derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  let a' := thenm U X B a p in let b' := thenm U X B b p in
  let args := unary_post_top_args g U X B a b z p in
  derivable Sigma (j_tm Gamma a' (maps [U] B)) /\
  derivable Sigma (j_tm Gamma b' (maps [U] B)) /\
  derivable Sigma (j_args Gamma args (sg_ctx (entries (cell_sg g 1 B)))).
Proof.
  intros checked gap Ut Xt Bt atype btype zt pt a' b' args.
  assert (a'_t : derivable Sigma (j_tm Gamma a' (maps [U] B))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  assert (b'_t : derivable Sigma (j_tm Gamma b' (maps [U] B))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  set (gside := match g with 0 => Before | S _ => After end).
  assert (selected : gap_at gside = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (ztv : derivable Sigma (j_tm Gamma z (arrv Cocart gside U X a b))).
  { change (derivable Sigma (j_tm Gamma z (unary_arrow (gap_at gside) U X a b))).
    now rewrite selected. }
  pose proof (post_lift_cell_typed Sigma Gamma Cocart gside U X B a b z p
    checked Ut Xt Bt atype btype ztv pt) as z'.
  unfold post_lift_cell,celv,arrv,cellT in z'.
  rewrite selected in z'. fold a' b' in z'.
  repeat split; try assumption.
  rewrite absolute_cell_entries.
  set (ends := fun _ : nat => (a',b')).
  change (derivable Sigma (j_args Gamma
    (term (postc (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z) B p) :: directed_face_args 1 U ends)
    (absolute_parallel_first_ty g 1 B :: sg_ctx (entries (parallel_sg g 1 B))))).
  apply arguments_ext_iff. split.
  - apply directed_face_args_typed_iff. split; [exact Ut|].
    intros j inside. assert (j = 0) by lia. subst j. now split.
  - rewrite directed_face_instance. exact z'.
Qed.

Local Lemma cell_post_open_coordinates_typed Sigma Gamma g U X B a b z p :
  derivable Sigma (j_tm Gamma U star) ->
  let P := cell_sg g 1 B in let args := unary_post_top_args g U X B a b z p in
  let F := morphism_frame P args in let D := F++Gamma in
  derivable Sigma (j_ctx D) ->
  derivable Sigma (j_tm D (v 7) star) /\
  derivable Sigma (j_tm D (v 3) (maps [wk 8 U] (v 7))) /\
  derivable Sigma (j_tm D (v 6) (maps [v 7] (wk 8 B))) /\
  derivable Sigma (j_tm D (v 5) (maps [v 7] (wk 8 B))) /\
  derivable Sigma (j_tm D (v 4) (unary_arrow g (v 7) (wk 8 B) (v 6) (v 5))).
Proof.
  intros Ut P args F D frame.
  assert (width : length F = 8) by reflexivity.
  assert (map_h : nth_error D 3 = Some (maps [wk 4 U] (v 3))).
  { unfold D. rewrite nth_error_app1 by lia.
    exact (AbsolutePositiveSectionComparison.cell_tail_frame_lookup g 1 B args eq_refl). }
  repeat split.
  - exact (variable_derivable Sigma D 7 star frame eq_refl).
  - pose proof (variable_derivable Sigma D 3 _ frame map_h) as bound.
    change (derivable Sigma (j_tm D (v 3) (maps [wk 4 (wk 4 U)] (v 7)))) in bound.
    now rewrite wk_add in bound.
  - pose proof (variable_derivable Sigma D 6 (absolute_parallel_first_ty g 0 B) frame eq_refl) as bound.
    change (derivable Sigma (j_tm D (v 6) (wk_ty 7 (absolute_parallel_first_ty g 0 B)))) in bound.
    rewrite absolute_parallel_first_level in bound.
    change (derivable Sigma (j_tm D (v 6) (maps [v 7] (wk 7 (wk 1 B))))) in bound.
    now rewrite wk_add in bound.
  - pose proof (variable_derivable Sigma D 5 (absolute_parallel_second_ty g 0 B) frame eq_refl) as bound.
    change (derivable Sigma (j_tm D (v 5) (wk_ty 6 (absolute_parallel_second_ty g 0 B)))) in bound.
    rewrite absolute_parallel_second_level,wk_ty_plus,absolute_parallel_first_level in bound.
    change (derivable Sigma (j_tm D (v 5) (maps [v 7] (wk 7 (wk 1 B))))) in bound.
    now rewrite wk_add in bound.
  - pose proof (variable_derivable Sigma D 4 (absolute_parallel_first_ty g 1 B) frame eq_refl) as bound.
    change (derivable Sigma (j_tm D (v 4) (wk_ty 5 (absolute_parallel_first_ty g 1 B)))) in bound.
    rewrite absolute_parallel_first_level in bound.
    change (derivable Sigma (j_tm D (v 4) (cell To g (maps [v 7] (wk 5 (wk 3 B))) (v 6) (v 5)))) in bound.
    now rewrite wk_add in bound.
Qed.

Theorem cell_post_top_readout_typed Sigma Gamma g W U X B q a b z p :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (cell_post_top_readout g W U X B q a b z p)
    (cell_post_top_readout_type g W U X B q a b z p)).
Proof.
  intros checked gap Wt Ut Xt Bt qt atype btype zt pt.
  set (P := cell_sg g 1 B). set (args := unary_post_top_args g U X B a b z p).
  set (F := morphism_frame P args). set (D := F++Gamma).
  set (M := open_cell_post_top_type g W U X B q a b z p).
  set (seed := cell_post_top_center g W U X B q a b z p).
  set (point := morphism_point P args). set (E := ordinary_motive (eMor P args)).
  set (a' := thenm U X B a p). set (b' := thenm U X B b p).
  set (z' := term (postc (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z) B p)).
  assert (args_shape : args = [z';b';a';U]) by reflexivity.
  destruct (post_top_source_typed Sigma Gamma g U X B a b z p checked gap Ut Xt Bt atype btype zt pt)
     as [a'_t [b'_t model]].
  cbv zeta in a'_t,b'_t,model. fold a' b' P args in a'_t,b'_t,model.
  destruct (AbsolutePositiveSectionComparison.absolute_cell_frame Sigma Gamma g 1 B args
    checked gap Bt model) as (contract & frame & pointt & instt).
  cbv zeta in contract,frame,pointt,instt. fold P F D point in contract,frame,pointt,instt.
  assert (model' : derivable Sigma (j_args Gamma [z';b';a';U] (sg_ctx (entries P))))
    by now rewrite <- args_shape.
  destruct (cell_map_boundary_section_typed Sigma Gamma g B U a' b' z' true
    checked gap Bt Ut a'_t model') as [left_frame [left_beta left_at]].
  destruct (cell_map_boundary_section_typed Sigma Gamma g B U a' b' z' false
    checked gap Bt Ut b'_t model') as [right_frame [right_beta right_at]].
  cbv zeta in left_frame,left_beta,right_frame,right_beta.
  rewrite <- args_shape in left_frame,left_beta,right_frame,right_beta.
  fold P F D point E in left_frame,left_beta,right_frame,right_beta.
  set (l := cell_open_map_boundary g B U a' b' z' true).
  set (r := cell_open_map_boundary g B U a' b' z' false).
  set (la := cell_map_boundary_motive B U a' true).
  set (ra := cell_map_boundary_motive B U b' false).
  fold la ra l r in left_frame,right_frame,left_beta,right_beta.
  destruct (cell_post_open_coordinates_typed Sigma Gamma g U X B a b z p Ut frame)
    as (Vt & ht & al & ar & tz).
  cbv zeta in Vt,ht,al,ar,tz. fold P args F D in Vt,ht,al,ar,tz.
  Local Ltac elevate checked frame F proof name :=
    pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame proof) as name;
    change (length F) with 8 in name.
  elevate checked frame F Wt W'. elevate checked frame F Ut U'. elevate checked frame F Xt X'. elevate checked frame F Bt B'.
  elevate checked frame F qt q'. elevate checked frame F atype a_w. elevate checked frame F btype b_w.
  elevate checked frame F zt z_w. elevate checked frame F pt p_w.
  assert (z_weak : derivable Sigma (j_tm D (wk 8 z) (unary_arrow g (wk 8 U) (wk 8 X) (wk 8 a) (wk 8 b)))).
  { unfold unary_arrow. exact z_w. }
  assert (left_open : derivable Sigma (j_tm D l
    (eqm (wk 8 U) (wk 8 B) (thenm (wk 8 U) (v 7) (wk 8 B) (v 3) (v 6))
      (thenm (wk 8 U) (wk 8 X) (wk 8 B) (wk 8 a) (wk 8 p))))).
  { unfold la,cell_map_boundary_motive,cell_map_slot in left_frame.
    unfold a' in left_frame. rewrite !wk_as_sub,subst_thenm, <- !wk_as_sub in left_frame.
    exact left_frame. }
  assert (right_open : derivable Sigma (j_tm D r
    (eqm (wk 8 U) (wk 8 B) (thenm (wk 8 U) (v 7) (wk 8 B) (v 3) (v 5))
      (thenm (wk 8 U) (wk 8 X) (wk 8 B) (wk 8 b) (wk 8 p))))).
  { unfold ra,cell_map_boundary_motive,cell_map_slot in right_frame.
    unfold b' in right_frame. rewrite !wk_as_sub,subst_thenm, <- !wk_as_sub in right_frame.
    exact right_frame. }
  assert (Mt : derivable Sigma (j_ty D M)).
  { unfold M,open_cell_post_top_type. cbv zeta. fold a' b' z' l r.
    exact (unary_posted_top_comparison_formed Sigma D g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      checked gap W' U' Vt X' B' q' ht p_w a_w b_w al ar z_weak tz left_open right_open). }
  assert (natural : displayed_natural P M no_families).
  { apply (VerticalDegeneracyPair.degenerate_fixed_source_motive_natural g B W); reflexivity || exact I. }
  assert (point_M : M[^point] =
    posted_top_at_identity_type g W U X B q a b z p
      (con E la (unit_l U B a') point) (con E ra (unit_l U B b') point)).
  { unfold M. rewrite open_cell_post_top_type_instance by (assumption || reflexivity).
    cbv zeta. fold P args E a' b' z' la ra point.
    assert (apex : at_ point 3 = id_ob U).
    { unfold point,morphism_point. change (dir_of P) with Last.
      pose proof (AbsolutePositiveSectionComparison.absolute_cell_identity_carrier g 1 B args eq_refl) as id.
      fold P in id. change (last args (v 0)) with U in id.
      rewrite AbsolutePositiveDiagonalComparison.at_prefix_component
        by (rewrite one_mor_length; change (3 < 4); lia).
      now rewrite AbsolutePositiveDelta.nth_parallel_last. }
    rewrite apex. reflexivity. }
  assert (seed_t : derivable Sigma (j_tm Gamma seed (M[^point]))).
  { rewrite point_M. unfold seed,cell_post_top_center. cbv zeta. fold P args E point a' b' la ra.
    pose proof (unary_posted_top_center_typed Sigma Gamma g W U X B q a b z p
      gap Wt Ut Xt Bt qt atype btype zt pt) as center.
    set (l0 := con E la (unit_l U B a') point).
    set (r0 := con E ra (unit_l U B b') point).
    set (kl := conb E la (unit_l U B a')).
    set (kr := conb E ra (unit_l U B b')).
    assert (la_t : derivable Sigma (j_tm Gamma kl (UnaryPostedTopCenterTransport.boundary_computation U X B a p l0)))
      by exact left_beta.
    assert (ra_t : derivable Sigma (j_tm Gamma kr (UnaryPostedTopCenterTransport.boundary_computation U X B b p r0)))
      by exact right_beta.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked la_t)) as form_l.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ra_t)) as form_r.
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (UnaryPostedTopCenterTransport.boundary_type U X B a p) l0 (unit_l U B a')))) in form_l.
    change (derivable Sigma (j_ty Gamma (cell Eq 1 (UnaryPostedTopCenterTransport.boundary_type U X B b p) r0 (unit_l U B b')))) in form_r.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ form_l) as [l_t _].
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ form_r) as [r_t _].
    exact (unary_posted_top_center_transport_typed Sigma Gamma g W U X B q a b z p
      l0 r0 kl kr (unary_posted_top_center g W U X B q a b z p)
      checked gap Wt Ut Xt Bt qt atype btype zt pt l_t r_t la_t ra_t center). }
  set (h := lifts P args (sg_mor P)). fold P h in instt.
  pose proof (Logic.proj2 (ordinary_morphism_contraction_rules Sigma Gamma P args M seed
    contract Mt natural seed_t) _ instt) as result.
  unfold cell_post_top_readout,cell_post_top_readout_type. cbv zeta. fold P args E M seed h a' b' z'.
  assert (hw : length h = 4) by (unfold h; rewrite LiftRenaming.lifts_length; reflexivity).
  assert (gw : length (gens P) = 4) by (unfold gens; rewrite length_map,length_rev,length_seq; reflexivity).
  unfold M in result. rewrite open_cell_post_top_type_instance in result by (assumption || now rewrite length_app,hw,gw).
  cbv zeta in result. fold P args E M seed h a' b' z' la ra in result.
  assert (hlookup : at_ (h++gens P) 3 = lft P args 0).
  { rewrite AbsolutePositiveDiagonalComparison.at_prefix_component by lia.
    rewrite AbsolutePositiveDelta.nth_parallel_last by lia.
    unfold h. apply AbsolutePositiveDiagonalComparison.diagonal_lifts_apex. cbn. lia. }
  assert (target_slot : forall i, i < 4 -> at_ (h++gens P) (4+i) = gen P (3-i)).
  { intros i inside. rewrite <- hw at 1.
    rewrite AbsolutePositiveDiagonalComparison.at_shifted_suffix,AbsoluteParallelTyping.nth_gens
      by exact inside. reflexivity. }
  pose proof (target_slot 3 ltac:(lia)) as a7.
  pose proof (target_slot 2 ltac:(lia)) as a6.
  pose proof (target_slot 1 ltac:(lia)) as a5.
  pose proof (target_slot 0 ltac:(lia)) as a4.
  cbn [Nat.add Nat.sub] in a7,a6,a5,a4.
  now rewrite a7,a6,a5,a4,hlookup in result.
Qed.
