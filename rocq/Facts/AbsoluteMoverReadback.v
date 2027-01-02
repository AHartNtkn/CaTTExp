(* Reflect the prescribed carried comparison through the calibrated native mover. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import RecordedSignatureSyntax OrdinaryLastLiftFormation SubstitutionInduction DirectedMoverCoherence TypingScope Presupposition AbsolutePositiveRepeat AbsoluteMoverTower AbsoluteMoverTowerPorts AbsoluteNativeMoverField
  AbsoluteNativeMoverTypes AbsoluteParallelCarriedPrefix AbsoluteParallelConeReadout AbsoluteParallelSampleObservation
  AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta AbsolutePositiveDiagonalComparison
  CertifiedLiftRow CompleteSubstitution ContractionReflexivityTyping DirectedIdentityMover DirectedMoverIdentityPath
  DirectedMoverPathCalibration DirectedMoverSyntax DirectedMoverTransportCalibration EqualityCongruenceTyping
  EqualitySubstitutionPath LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation OrdinaryMoverTower
  RecordedSignatureFormation RenamingSyntax ResultTypeFormation RuleWidths SignatureContextSubstitution
  SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Definition absolute_mover_readback_args g k C s :=
  let P := absolute_mover_outer g (S k) C in lifts P s (sg_mor P) ++ gens P.

Definition absolute_mover_readback_port_seed g k C s first :=
  let n := S k in let P := absolute_mover_outer g n C in
  let t := absolute_native_mover_tower g n k C s in
  let a := absolute_mover_native_port g n k C s first in
  let u := mover_at_identity P s (port_pre a) in let x := port_raw a in
  mover_identity_boundary_seed g k (tower_calibration t) u u x x (port_canonical a).

Definition absolute_mover_readback_port_return g k C s first :=
  let n := S k in let P := absolute_mover_outer g n C in
  let t := absolute_native_mover_tower g n k C s in
  let B := absolute_mover_raw_type g k C (absolute_mover_prefix n k s) in
  let a := absolute_mover_native_port g n k C s first in
  ordinary_mover_port_return P s g k B (tower_args t) a (absolute_mover_readback_port_seed g k C s first).

Definition absolute_mover_readback g k C s q :=
  let n := S k in
  let t := absolute_native_mover_tower g n k C s in
  let a := absolute_mover_native_port g n k C s true in
  let b := absolute_mover_native_port g n k C s false in
  let actual := absolute_mover_readback_args g k C s in
  let args := map (sub (at_ actual)) (tower_args t) in
  reflect_directed_mover g k args (port_raw a) (port_raw b)
    ((port_carried a)[!actual]) ((port_carried b)[!actual])
    (absolute_parallel_carried_comparison g n k C s q)
    ((absolute_mover_readback_port_return g k C s true)[!actual])
    ((absolute_mover_readback_port_return g k C s false)[!actual]).

Local Lemma absolute_mover_readback_port_return_formed Sigma Gamma g k C s first :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let n := S k in let P := absolute_mover_outer g n C in let F := morphism_frame P s in
  derivable Sigma (j_args Gamma s (sg_ctx (entries P))) ->
  let t := absolute_native_mover_tower g n k C s in
  let B := absolute_mover_raw_type g k C (absolute_mover_prefix n k s) in
  let a := absolute_mover_native_port g n k C s first in
  derivable Sigma (j_tm (F++Gamma) (absolute_mover_readback_port_return g k C s first)
    (cell Eq g (wk_ty (length F) B) (DirectedIdentityMover.mover_apply g k (tower_args t) (port_carried a))
      (wk (length F) (port_raw a)))).
Proof.
  intros checked gap Ct n P F model t B a.
  destruct (absolute_native_mover_tower_typed Sigma Gamma g n C s k checked gap Ct model ltac:(unfold n; lia))
    as [tt canonical]. cbv zeta in tt,canonical. fold P t B in tt. fold t in canonical.
  set (A := absolute_mover_native_open_type g n k C s).
  set (A0 := absolute_mover_native_center_type g n k C s).
  fold A A0 in tt.
  pose proof (absolute_mover_native_port_typed Sigma Gamma g n k C s first t
    checked gap ltac:(unfold n; lia) Ct model canonical) as typed_a.
  cbv zeta in typed_a. fold P a A A0 B in typed_a.
  pose proof (arguments_length _ _ _ _ model) as len. rewrite sg_ctx_length in len.
  change (length s = sg_size (parallel_sg g n C)) in len. rewrite AbsoluteParallelTyping.parallel_size in len.
  change (length s = absolute_mover_width n) in len.
  destruct (AbsoluteMoverTower.absolute_native_mover_slot_gaps g n k C s gap ltac:(unfold n; lia) len)
    as (_ & agap & bgap & based).
  cbv zeta in agap,bgap,based. fold A0 B in agap,bgap,based.
  pose proof tt as [_ _ _ path].
  pose proof typed_a as [raw _ _ _ pre _ _ center].
  set (u := mover_at_identity P s (port_pre a)). set (x := port_raw a).
  pose proof (mover_identity_boundary_seed_typed Sigma Gamma g k A0 B
    (tower_center t) (tower_calibration t) (ordinary_mover_center_args P s t) u u x x (port_canonical a)
    checked gap path pre pre raw raw center) as seed_t.
  fold (absolute_mover_readback_port_seed g k C s first) in seed_t.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g n C checked gap Ct) as formed.
  inversion formed as [es place ps]; subst es. pose proof (Forall_inv ps) as ctx.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g n C) as fragment.
  destruct (OrdinaryMoverTower.ordinary_mover_port_return_typed Sigma Gamma Last (entries P) s g k t A A0 B a
    (absolute_mover_readback_port_seed g k C s first) checked gap fragment based ctx model tt typed_a
    agap bgap seed_t) as [result _].
  exact result.
Qed.

Local Lemma absolute_mover_readback_models g k C s :
  let n := S k in let P := absolute_mover_outer g n C in
  let h := lifts P s (sg_mor P) in let tau := gens P in
  length h = absolute_mover_width n /\ length tau = absolute_mover_width n.
Proof.
  intros n P h tau. split.
  - unfold h. rewrite LiftRenaming.lifts_length. unfold P,absolute_mover_outer.
    rewrite AbsoluteParallelConeReadout.parallel_field_total_mor. unfold absolute_mover_width. lia.
  - unfold tau, gens. rewrite length_map,length_rev,length_seq.
    apply AbsoluteParallelTyping.parallel_size.
Qed.

Local Lemma absolute_mover_readback_port_instance g k C s z t first :
  length s = absolute_mover_width k ->
  let n := S k in let source := t::z::s in let P := absolute_mover_outer g n C in
  let a := absolute_mover_native_port g n k C source first in
  (port_carried a)[!absolute_mover_readback_args g k C source] =
    absolute_parallel_carried g n k C source first.
Proof.
  intros width n source P a.
  set (h := lifts P source (sg_mor P)). set (tau := gens P).
  set (tx := absolute_mover_open_target n). set (hx := absolute_mover_open_arrow n).
  set (Cw := wk (absolute_mover_outer_width n) C).
  set (f := at_ (h++tau)).
  assert (source_width : length source = absolute_mover_width n).
  { unfold source,n,absolute_mover_width in *. cbn [length]. lia. }
  destruct (absolute_mover_readback_models g k C source) as [hw tw].
  cbv zeta in hw,tw. fold n P h tau in hw,tw.
  destruct (AbsoluteMoverTowerPorts.absolute_mover_open_models_instance n h tau hw tw) as [target morphism].
  fold tx hx f in target,morphism.
  assert (full_width : length (h++tau) = absolute_mover_outer_width n)
    by (rewrite length_app,hw,tw; reflexivity).
  set (before := absolute_mover_port_prefix n k first source).
  set (xx := absolute_mover_port_value n k first source).
  pose proof (AbsoluteMoverTowerPorts.absolute_mover_before_width n k first source ltac:(unfold n; lia) source_width) as bw.
  fold before in bw.
  assert (fit : length (wks (absolute_mover_outer_width n) before) =
      sg_size (absolute_mover_field_prefix g k Cw first)).
  { unfold wks. rewrite length_map,bw. destruct first.
    - apply eq_sym,AbsoluteParallelTyping.parallel_size.
    - change (S (absolute_mover_width k) = sg_size (cell_sg g k Cw)).
      rewrite AbsolutePositiveRepeat.absolute_cell_size. unfold absolute_mover_width. lia. }
  assert (image : sub f (port_carried a) =
    absolute_mover_carried_field g k C first before (absolute_mover_port_prefix n k first tau)
      (absolute_mover_port_prefix n k first h) xx).
  { unfold a,absolute_mover_native_port. cbn [port_carried].
    fold n P Cw tx hx before xx. unfold absolute_mover_carried_field.
    change (length (wks (absolute_mover_outer_width n) before) =
      sg_size (if first then parallel_sg g k Cw else cell_sg g k Cw)) in fit.
    pose proof (AbsoluteParallelCarriedPrefix.absolute_adjacent_action_substitution f g k Cw first
      (wks (absolute_mover_outer_width n) before) (absolute_mover_port_prefix n k first tx)
      (absolute_mover_port_prefix n k first hx) (wk (absolute_mover_outer_width n) xx) fit) as action.
    cbv zeta in action.
    assert (C0 : sub f Cw = C) by (unfold Cw,f; rewrite <- full_width; apply SourceSubstitution.subst_args_cancel_wk).
    assert (x0 : sub f (wk (absolute_mover_outer_width n) xx) = xx)
      by (unfold f; rewrite <- full_width; apply SourceSubstitution.subst_args_cancel_wk).
    assert (s0 : sub_args f (wks (absolute_mover_outer_width n) before) = before).
    { unfold f,wks. now apply CertifiedLiftRow.instantiate_shifted_arguments. }
    assert (t0 : sub_args f (absolute_mover_port_prefix n k first tx) = absolute_mover_port_prefix n k first tau).
    { unfold sub_args. rewrite <- AbsoluteMoverTowerPorts.absolute_mover_before_map. now rewrite target. }
    assert (h0 : sub_args f (absolute_mover_port_prefix n k first hx) = absolute_mover_port_prefix n k first h).
    { unfold sub_args. rewrite <- AbsoluteMoverTowerPorts.absolute_mover_before_map. now rewrite morphism. }
    rewrite C0,x0,s0,t0,h0 in action.
    destruct first; exact action. }
  change (sub f (port_carried a) = absolute_parallel_carried g n k C source first).
  rewrite image.
  pose proof (AbsoluteParallelCarriedPrefix.adjacent_full_carried_shape g k C s z t first ltac:(now rewrite AbsoluteParallelTyping.parallel_size)) as shape.
  cbv zeta in shape. fold n source in shape. rewrite shape.
  unfold absolute_mover_carried_field,before,xx,absolute_mover_port_prefix,absolute_mover_port_value,absolute_mover_prefix,
    absolute_mover_prefix_drop,n,source,absolute_mover_width in *.
  assert (base : 2 * (S k - k) = 2) by lia.
  assert (whole : 2 * (S k - S k) = 0) by lia.
  rewrite base,whole.
  assert (mh : sg_mor P = S (S (S (2*k)))).
  { unfold P,absolute_mover_outer,n. rewrite AbsoluteParallelConeReadout.parallel_field_total_mor. lia. }
  assert (h1 : tl h = lifts P (t::z::s) (S (S (2*k)))).
  { unfold h. rewrite mh, AbsoluteParallelCarriedPrefix.lift_list_successor. reflexivity. }
  assert (h2 : skipn 2 h = lifts P (t::z::s) (S (2*k))).
  { unfold h. rewrite mh, !AbsoluteParallelCarriedPrefix.lift_list_successor. reflexivity. }
  destruct first.
  - change (AbsoluteParallelCarriedPrefix.short_action g k C s (skipn 2 tau) (skipn 2 h) z =
      AbsoluteParallelCarriedPrefix.short_action g k C s (skipn 2 tau) (lifts P (t::z::s) (S (2*k))) z).
    now rewrite h2.
  - change (AbsoluteParallelCarriedPrefix.long_action g k C (z::s) (tl tau) (tl h) t =
      AbsoluteParallelCarriedPrefix.long_action g k C (z::s) (tl tau) (lifts P (t::z::s) (S (S (2*k)))) t).
    now rewrite h1.
Qed.

Local Lemma absolute_mover_readback_native_type g k C s :
  g<=1 ->
  let n := S k in let P := absolute_mover_outer g n C in
  let actual := absolute_mover_readback_args g k C s in
  (absolute_mover_native_open_type g n k C s)[^actual] =
  ty_of (hom_of (absolute_parallel_precomposed_cell g n k C s true)).
Proof.
  intros gap n P actual.
  set (h := lifts P s (sg_mor P)). set (tau := gens P).
  destruct (absolute_mover_readback_models g k C s) as [hw tw]. cbv zeta in hw,tw. fold n P h tau in hw,tw.
  change ((absolute_mover_native_open_type g n k C s)[^h++tau] = ty_of (hom_of (absolute_parallel_precomposed_cell g n k C s true))).
  rewrite AbsoluteMoverTowerPorts.absolute_mover_native_open_instance by (try assumption; unfold n; lia).
  assert (cut : absolute_mover_prefix n k tau = skipn 2 tau).
  { unfold absolute_mover_prefix,absolute_mover_prefix_drop,n. now replace (2*(S k-k)) with 2 by lia. }
  set (T := absolute_mover_prefix n k tau).
  assert (twidth : length T = 1+2*k) by (apply AbsoluteMoverTowerPorts.absolute_mover_prefix_width; [unfold n; lia|exact tw]).
  assert (shape : absolute_mover_raw_type g k C T =
    level_ty g k (absolute_parallel_apex g n C) C
      (fun i => (absolute_parallel_left g n C i,absolute_parallel_right g n C i))).
  { unfold absolute_mover_raw_type,T. rewrite cut.
    pose proof (parallel_generated_prefix_type g n k C ltac:(unfold n; lia)) as ty.
    replace (2*(n-k)) with 2 in ty by (unfold n; lia). exact ty. }
  assert (last : last h (var 0) = lft P s 0).
  { unfold h. apply AbsoluteParallelConeReadout.lift_prefix_last.
    unfold P,absolute_mover_outer. rewrite AbsoluteParallelConeReadout.parallel_field_total_mor. lia. }
  destruct (absolute_mover_image_matches_native g k C T (List.last s (var 0)) (List.last h (var 0))
    (absolute_parallel_left g n C k) gap twidth) as [native _].
  cbv zeta in native. rewrite shape,last in native.
  fold T. rewrite last. exact (eq_sym native).
Qed.

Theorem absolute_mover_readback_typed Sigma Gamma g k C s z t q :
  definitions_ok Sigma -> g<=1 -> 0<k -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let B := absolute_mover_raw_type g k C s in
  derivable Sigma (j_tm Gamma z B) -> derivable Sigma (j_tm Gamma t B) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g (S k) C k)) ->
  derivable Sigma (j_tm Gamma (absolute_mover_readback g k C (t::z::s) q) (cell Eq g B z t)).
Proof.
  intros checked gap positive Ct model B zt tt qt.
  set (n := S k). set (P := absolute_mover_outer g n C). set (source := t::z::s).
  assert (full : derivable Sigma (j_args Gamma source (sg_ctx (entries P))))
    by (unfold P,absolute_mover_outer,source,n; now apply AbsolutePositiveDelta.pair_arguments).
  pose proof (arguments_length _ _ _ _ model) as width. rewrite sg_ctx_length in width.
  change (length s = sg_size (parallel_sg g k C)) in width. rewrite AbsoluteParallelTyping.parallel_size in width.
  change (length s = absolute_mover_width k) in width.
  set (F := morphism_frame P source).
  set (A := absolute_mover_native_open_type g n k C source).
  set (A0 := absolute_mover_native_center_type g n k C source).
  set (T := absolute_native_mover_tower g n k C source).
  set (g0 := absolute_mover_readback_args g k C source).
  set (h := lifts P source (sg_mor P)). set (tau := gens P).
  set (f := at_ g0).
  set (a := absolute_mover_native_port g n k C source true).
  set (b := absolute_mover_native_port g n k C source false).
  assert (Bshape : absolute_mover_raw_type g k C (absolute_mover_prefix n k source) = B).
  { unfold absolute_mover_prefix,absolute_mover_prefix_drop,n,source.
    replace (2*(S k-k)) with 2 by lia. reflexivity. }
  destruct (absolute_native_mover_tower_typed Sigma Gamma g n C source k checked gap Ct full ltac:(unfold n; lia))
    as [tower _]. cbv zeta in tower. fold P T A A0 in tower. rewrite Bshape in tower.
  destruct tower as [open_args open_source open_target identity]. fold F in open_args,open_target.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g n C checked gap Ct) as formed.
  pose proof (lift_points_formation Sigma Gamma Last (entries P) source checked formed full) as [target morph].
  cbv zeta in target,morph. change (Sg Last (entries P)) with P in target,morph. fold h tau in target,morph.
  inversion formed as [es place ps]; subst es. pose proof (Forall_inv ps) as ctx.
  pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g n C) as fragment.
  destruct (operation_signature_scopes Sigma Gamma Last (entries P) checked fragment ctx) as (placed & scope & display).
  pose proof (morphism_frame_arguments Sigma Gamma Last (entries P) source tau h
    placed scope display full target morph) as actual_t.
  change (derivable Sigma (j_args Gamma g0 F)) in actual_t.
  pose proof (Logic.proj1 (Logic.proj2 (complete_substitution_action _ _ _ _ open_args))) as frame.
  pose proof (relative_argument_action Sigma Gamma F g0 frame actual_t) as action.
  pose proof (CompleteSubstitution.derivable_substitution_aligned Sigma checked _ open_args (F++Gamma) Gamma
    [] f eq_refl action) as inst_args.
  set (args := map (sub f) (tower_args T)).
  change (derivable Sigma (j_sub Gamma (map (sub (up_sub 0 f)) (tower_args T)) (mover_context (directed_mover g k)))) in inst_args.
  assert (arg_rewrite : map (sub (up_sub 0 f)) (tower_args T) = args).
  { unfold args. apply map_ext. intro x. apply SourceSubstitution.sub_agree, SignatureContextSubstitution.up_sub_zero. }
  rewrite arg_rewrite in inst_args.
  destruct (DirectedMoverCoherence.directed_mover_formed Sigma g k checked gap) as [InT OutT].
  pose proof (Logic.proj2 (TypingScope.checked_type_scope Sigma checked _ _ InT)) as InS.
  pose proof (Logic.proj2 (TypingScope.checked_type_scope Sigma checked _ _ OutT)) as OutS.
  pose proof (DirectedMoverIdentityPath.mover_path_args_width Sigma (F++Gamma) g k (tower_args T) open_args) as args_len.
  rewrite <- args_len in InS,OutS.
  pose proof (DirectedMoverPathCalibration.mover_type_substitution f (tower_args T) (mover_source (directed_mover g k)) InS)
    as src. pose proof (DirectedMoverPathCalibration.mover_type_substitution f (tower_args T) (mover_target (directed_mover g k)) OutS)
    as tgt.
  fold args in src,tgt. rewrite open_source in src. rewrite open_target in tgt.
  assert (actual_width : length g0 = length F).
  { destruct (absolute_mover_readback_models g k C source) as [l r].
    cbv zeta in l,r. fold n P h tau in l,r.
    change (length (h++tau) = length F). rewrite length_app,l,r.
    pose proof (AbsoluteMoverTowerPorts.absolute_mover_frame_width g n C source) as lenF.
    fold P F in lenF. exact (eq_sym lenF). }
  unfold f in tgt. rewrite <- actual_width in tgt.
  rewrite EqualityCongruenceTyping.cancel_type_weakening in tgt.
  set (A1 := ty_of (hom_of (absolute_parallel_precomposed_cell g n k C source true))).
  change (A[^g0] = (mover_source (directed_mover g k))[^args]) in src.
  pose proof (absolute_mover_readback_native_type g k C source gap) as native_instance.
  cbv zeta in native_instance. fold n A g0 A1 in native_instance.
  rewrite native_instance in src.
  pose proof (absolute_mover_readback_port_return_formed Sigma Gamma g k C source true checked gap Ct full) as lr.
  pose proof (absolute_mover_readback_port_return_formed Sigma Gamma g k C source false checked gap Ct full) as rr.
  cbv zeta in lr,rr. fold n P F T a b in lr,rr. rewrite Bshape in lr,rr.
  pose proof (AbsoluteMoverTowerPorts.relative_substitute_typed Sigma Gamma F g0 _ _ checked frame actual_t lr) as lret.
  pose proof (AbsoluteMoverTowerPorts.relative_substitute_typed Sigma Gamma F g0 _ _ checked frame actual_t rr) as rret.
  set (u := (port_carried a)[!g0]). set (v := (port_carried b)[!g0]).
  set (l := (absolute_mover_readback_port_return g k C source true)[!g0]).
  set (r := (absolute_mover_readback_port_return g k C source false)[!g0]).
  assert (raw_a : port_raw a = z).
  { unfold a,absolute_mover_native_port,absolute_mover_port_value,absolute_mover_prefix,absolute_mover_prefix_drop.
    cbn [port_raw]. unfold n. rewrite Nat.sub_diag. reflexivity. }
  assert (raw_b : port_raw b = t).
  { unfold b,absolute_mover_native_port,absolute_mover_port_value,absolute_mover_prefix,absolute_mover_prefix_drop.
    cbn [port_raw]. unfold n. rewrite Nat.sub_diag. reflexivity. }
  assert (lw : (wk (length F) (port_raw a))[!g0] = z).
  { now rewrite <- actual_width,SourceSubstitution.subst_args_cancel_wk. }
  assert (rw : (wk (length F) (port_raw b))[!g0] = t).
  { now rewrite <- actual_width,SourceSubstitution.subst_args_cancel_wk. }
  change (derivable Sigma (j_tm Gamma l (cell Eq g ((wk_ty (length F) B)[^g0])
    ((DirectedIdentityMover.mover_apply g k (tower_args T) (port_carried a))[!g0]) ((wk (length F) (port_raw a))[!g0])))) in lret.
  change (derivable Sigma (j_tm Gamma r (cell Eq g ((wk_ty (length F) B)[^g0])
    ((DirectedIdentityMover.mover_apply g k (tower_args T) (port_carried b))[!g0]) ((wk (length F) (port_raw b))[!g0])))) in rret.
  rewrite !OrdinaryFixedCellReturn.mover_apply_substitution,lw in lret.
  rewrite !OrdinaryFixedCellReturn.mover_apply_substitution,rw in rret.
  replace ((wk_ty (length F) B)[^g0]) with B in lret,rret
    by (rewrite <- actual_width; symmetry; apply EqualityCongruenceTyping.cancel_type_weakening).
  fold f args u v in lret,rret.
  pose proof (absolute_parallel_carried_comparison_typed Sigma Gamma g n k C source q
    checked gap positive ltac:(unfold n; lia) Ct full qt) as compare.
  cbv zeta in compare. fold A1 in compare.
  pose proof (absolute_mover_readback_port_instance g k C s z t true width) as us.
  pose proof (absolute_mover_readback_port_instance g k C s z t false width) as vs.
  cbv zeta in us,vs. fold n source a b g0 u v in us,vs.
  rewrite <- us, <- vs in compare.
  assert (Agap_shape : eqT A1 u v = cell Eq g A1 u v).
  { pose proof (absolute_mover_readback_native_type g k C source gap) as inst. fold n g0 A A1 in inst.
    change (A[^h++tau] = A1) in inst. rewrite <- inst.
    destruct (absolute_mover_readback_models g k C source) as [l' r']. cbv zeta in l',r'. fold n P h tau in l',r'.
    unfold A. rewrite AbsoluteMoverTowerPorts.absolute_mover_native_open_instance by (try assumption; unfold n; lia).
    assert (tw0 : length (absolute_mover_prefix n k tau) = 1+2*k)
      by (apply AbsoluteMoverTowerPorts.absolute_mover_prefix_width; [unfold n; lia|exact r']).
    rewrite absolute_mover_image_equality by assumption.
    now destruct k; [lia|]. }
  rewrite Agap_shape in compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked compare)) as eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ eq_type) as [ut vt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as a_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked zt)) as b_type.
  assert (agap : side_holds (s_gap Eq g A1)).
  { exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (reflexivity_cell_premises _ _ _ _ _ _ _ eq_type)))). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lret)) as l_type.
  assert (bgap : side_holds (s_gap Eq g B)).
  { exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (reflexivity_cell_premises _ _ _ _ _ _ _ l_type)))). }
  pose proof (reflect_directed_mover_typed Sigma Gamma g k args z t u v
    (absolute_parallel_carried_comparison g n k C source q) l r checked gap inst_args) as reflect.
  cbv zeta in reflect. rewrite <- src, <- tgt in reflect.
  unfold absolute_mover_readback. fold n source T a b g0 f args u v l r.
  rewrite raw_a,raw_b.
  exact (reflect agap bgap ut vt zt tt compare lret rret).
Qed.
