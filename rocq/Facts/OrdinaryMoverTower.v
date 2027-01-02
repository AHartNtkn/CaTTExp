(* A pair of native observation ports extends a mover and its calibrated identity path. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DependentCellPairContext RuleWidths MorphismTelescopeFormation Presupposition RenamingInduction DirectedIdentityMover DirectedMoverInstanceExtend DirectedMoverIdentityPath
  DirectedMoverPathCalibration DirectedMoverPathValues DirectedMoverSyntax DirectedMoverTransportCalibration
  EqualitySubstitutionPath OrdinaryFixedCellReturn OrdinaryMorphismFormation OrdinaryOpenMorphism
  RecordedSignatureSyntax RenamingSound ResultTypeFormation SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Record mover_observation_port := MoverObservationPort {
  port_raw : tm;
  port_pre : tm;
  port_carried : tm;
  port_comparison : tm;
  port_gap : nat;
  port_canonical : tm
}.

Record ordinary_mover_tower := OrdinaryMoverTower {
  tower_args : list tm;
  tower_center : list tm;
  tower_calibration : list equality_substitution_step
}.

Definition mover_at_identity P s t := sub (at_ (morphism_point P s)) t.

Definition ordinary_mover_center_args P s tower := map (mover_at_identity P s) (tower_args tower).

Definition ordinary_mover_observation_seed P s g d args port q :=
  backward_moved_comparison g (port_gap port) d (map (mover_at_identity P s) args) (port_raw port)
    (mover_at_identity P s (port_pre port)) (mover_at_identity P s (port_carried port))
    (mover_at_identity P s (port_comparison port)) q.

Definition ordinary_mover_port_return P s g d B args port q :=
  ordinary_open_mover_return P s g d B (port_raw port) args (port_carried port)
    (ordinary_mover_observation_seed P s g d args port q).

Definition ordinary_mover_port_return_beta P s g d B args port q :=
  ordinary_mover_return_beta P s g d B (port_raw port) args (port_carried port)
    (ordinary_mover_observation_seed P s g d args port q).

Definition ordinary_mover_port_bridge P s g d B args port q :=
  directed_mover_path_bridge g (port_gap port) d args
    (wk (length (morphism_frame P s)) (port_raw port)) (port_pre port) (port_carried port)
    (port_comparison port) (ordinary_mover_port_return P s g d B args port q).

Definition ordinary_mover_pair_first_seed P s g d tower a b :=
  mover_identity_boundary_seed g d (tower_calibration tower)
    (mover_at_identity P s (port_pre a)) (mover_at_identity P s (port_pre b))
    (port_raw a) (port_raw b) (port_canonical a).

Definition ordinary_mover_pair_first_path P s g d B tower a b :=
  let args := tower_args tower in let q := ordinary_mover_pair_first_seed P s g d tower a b in
  mover_identity_path_with_first g (port_gap a) d (tower_calibration tower) (ordinary_mover_center_args P s tower)
    (mover_at_identity P s (port_pre a)) (mover_at_identity P s (port_pre b))
    (port_raw a) (port_raw b) (port_canonical a)
    (mover_at_identity P s (port_carried a)) (mover_at_identity P s (port_comparison a))
    (mover_at_identity P s (ordinary_mover_port_return P s g d B args a q))
    (ordinary_mover_port_return_beta P s g d B args a q).

Definition ordinary_mover_pair_second_seed P s g d B tower a b :=
  mover_identity_second_seed g d (ordinary_mover_pair_first_path P s g d B tower a b) (port_canonical b).

Definition ordinary_mover_tower_extend P s g d B tower a b :=
  let args := tower_args tower in
  let q := ordinary_mover_pair_first_seed P s g d tower a b in
  let r := ordinary_mover_pair_second_seed P s g d B tower a b in
  let x := ordinary_mover_port_bridge P s g d B args a q in
  let y := ordinary_mover_port_bridge P s g d B args b r in
  let N := length (morphism_frame P s) in let at_pt := mover_at_identity P s in
  OrdinaryMoverTower
    ([y;x;wk N (port_raw b);wk N (port_raw a);port_pre b;port_pre a]++args)
    ([port_canonical b;port_canonical a;port_raw b;port_raw a;at_pt (port_pre b);at_pt (port_pre a)]++tower_center tower)
    (mover_identity_path_successor g (port_gap a) (port_gap b) d (tower_calibration tower)
      (ordinary_mover_center_args P s tower) (at_pt (port_pre a)) (at_pt (port_pre b)) (port_raw a) (port_raw b)
      (port_canonical a) (port_canonical b)
      (at_pt (port_carried a)) (at_pt (port_comparison a))
      (at_pt (ordinary_mover_port_return P s g d B args a q))
      (ordinary_mover_port_return_beta P s g d B args a q)
      (at_pt (port_carried b)) (at_pt (port_comparison b))
      (at_pt (ordinary_mover_port_return P s g d B args b r))
      (ordinary_mover_port_return_beta P s g d B args b r)).

Record ordinary_mover_tower_typed Sigma Gamma P s g d tower A A0 B : Prop := {
  ordinary_mover_open_args : derivable Sigma
    (j_sub (morphism_frame P s ++ Gamma) (tower_args tower) (mover_context (directed_mover g d)));
  ordinary_mover_open_source : (mover_source (directed_mover g d))[^tower_args tower] = A;
  ordinary_mover_open_target : (mover_target (directed_mover g d))[^tower_args tower] =
    wk_ty (length (morphism_frame P s)) B;
  ordinary_mover_identity_path : mover_identity_path_typed Sigma Gamma g d A0 B
    (tower_center tower) (tower_calibration tower) (ordinary_mover_center_args P s tower)
}.

Record ordinary_mover_port_typed Sigma Gamma P s g d tower A A0 B port : Prop := {
  port_raw_typed : derivable Sigma (j_tm Gamma (port_raw port) B);
  port_open_pre_typed : derivable Sigma (j_tm (morphism_frame P s ++ Gamma) (port_pre port) A);
  port_open_carried_typed : derivable Sigma (j_tm (morphism_frame P s ++ Gamma) (port_carried port) A);
  port_open_comparison_typed : derivable Sigma (j_tm (morphism_frame P s ++ Gamma) (port_comparison port)
    (cell Eq (port_gap port) A (port_carried port) (port_pre port)));
  port_center_pre_typed : derivable Sigma (j_tm Gamma (mover_at_identity P s (port_pre port)) A0);
  port_center_carried_typed : derivable Sigma (j_tm Gamma (mover_at_identity P s (port_carried port)) A0);
  port_center_comparison_typed : derivable Sigma (j_tm Gamma (mover_at_identity P s (port_comparison port))
    (cell Eq (port_gap port) A0 (mover_at_identity P s (port_carried port)) (mover_at_identity P s (port_pre port))));
  port_canonical_typed : derivable Sigma (j_tm Gamma (port_canonical port)
    (cell Eq g B (DirectedIdentityMover.mover_apply g d (tower_center tower) (mover_at_identity P s (port_pre port)))
      (port_raw port)))
}.

Local Lemma ordinary_mover_port_return_typed Sigma Gamma d es s g rank tower A A0 B port q :
  definitions_ok Sigma -> g <= 1 -> operation_entries es -> of_maps B ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in let F := morphism_frame P s in let N := length F in
  ordinary_mover_tower_typed Sigma Gamma P s g rank tower A A0 B ->
  ordinary_mover_port_typed Sigma Gamma P s g rank tower A A0 B port ->
  side_holds (s_gap Eq (port_gap port) A0) -> side_holds (s_gap Eq g B) ->
  let args := tower_args tower in let mid := ordinary_mover_center_args P s tower in
  let pt := mover_at_identity P s in
  let x := port_raw port in let u := pt (port_pre port) in let v := pt (port_carried port) in
  derivable Sigma (j_tm Gamma q (cell Eq g B (DirectedIdentityMover.mover_apply g rank mid u) x)) ->
  let rt := ordinary_mover_port_return P s g rank B args port q in
  let R := cell Eq g B (DirectedIdentityMover.mover_apply g rank mid v) x in
  derivable Sigma (j_tm (F++Gamma) rt (cell Eq g (wk_ty N B)
    (DirectedIdentityMover.mover_apply g rank args (port_carried port)) (wk N x))) /\
  derivable Sigma (j_tm Gamma (ordinary_mover_observation_seed P s g rank args port q) R) /\
  derivable Sigma (j_tm Gamma (ordinary_mover_port_return_beta P s g rank B args port q)
    (eqT R (pt rt) (ordinary_mover_observation_seed P s g rank args port q))).
Proof.
  intros checked gap fragment based source model P F N tower_t port_t agap bgap args mid pt x u v qt rt R.
  destruct tower_t as [opened soa tob identity].
  destruct identity as [canon center as0 bs0 as1 bs1 path consA consB].
  destruct port_t as [xt pre carried comparison ut vt pt_t canont].
  fold pt u v x in xt,ut,vt,pt_t,qt.
  fold mid in center,as1,bs1,qt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as Bt.
  rewrite <- as1 in ut,vt,agap,At,pt_t. rewrite <- bs1 in xt,bgap,Bt,qt.
  pose proof (backward_moved_comparison_typed Sigma Gamma g (port_gap port) rank mid x u v
    (pt (port_comparison port)) q checked gap center At Bt agap bgap ut vt xt pt_t qt) as seed.
  rewrite bs1 in seed,xt,bgap,Bt.
  fold (ordinary_mover_observation_seed P s g rank args port q) R in seed.
  pose proof (OrdinaryFixedCellReturn.mover_apply_substitution (at_ (morphism_point P s)) g rank args (port_carried port))
    as value. change ((DirectedIdentityMover.mover_apply g rank args (port_carried port))[!morphism_point P s] =
    DirectedIdentityMover.mover_apply g rank mid v) in value.
  change (derivable Sigma (j_tm Gamma (ordinary_mover_observation_seed P s g rank args port q) R)) in seed.
  pose proof seed as return_seed.
  unfold R in seed. rewrite <- value in seed. fold (port_raw port) in source,xt.
  rewrite <- soa in carried.
  pose proof (ordinary_open_mover_return_typed Sigma Gamma d es s g rank B x args (port_carried port)
    (ordinary_mover_observation_seed P s g rank args port q) checked gap fragment based source model
    Bt bgap xt opened tob carried seed) as built.
  cbv zeta in built. fold P F N pt x in built.
  unfold rt,ordinary_mover_port_return,ordinary_mover_port_return_beta. fold x.
  destruct built as [left right]. split; [exact left|].
  split; [exact return_seed|]. rewrite value in right. exact right.
Qed.

Local Lemma ordinary_mover_port_bridge_typed Sigma Gamma P s g d tower A A0 B port q :
  definitions_ok Sigma -> g <= 1 ->
  ordinary_mover_tower_typed Sigma Gamma P s g d tower A A0 B ->
  ordinary_mover_port_typed Sigma Gamma P s g d tower A A0 B port ->
  side_holds (s_gap Eq (port_gap port) A) -> side_holds (s_gap Eq g B) ->
  let F := morphism_frame P s in let N := length F in let args := tower_args tower in
  derivable Sigma (j_tm (F++Gamma) (ordinary_mover_port_return P s g d B args port q)
    (cell Eq g (wk_ty N B) (DirectedIdentityMover.mover_apply g d args (port_carried port)) (wk N (port_raw port)))) ->
  derivable Sigma (j_tm (F++Gamma) (ordinary_mover_port_bridge P s g d B args port q)
    (cell Eq g (wk_ty N B) (DirectedIdentityMover.mover_apply g d args (port_pre port)) (wk N (port_raw port)))).
Proof.
  intros checked gap [opened soa tob identity] [xt pre carried comparison _ _ _ _] agap bgap F N args rt.
  pose proof (Presupposition.term_context _ _ _ _ pre) as frame. fold F in frame.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame xt) as weak_x.
  assert (weak_gap : side_holds (s_gap Eq g (wk_ty N B))) by (unfold wk_ty; now apply RenamingInduction.rename_gap).
  fold args in soa,tob,opened. fold F N in weak_x,tob.
  rewrite <- soa in agap,pre,carried,comparison.
  rewrite <- tob in weak_gap,weak_x,rt.
  pose proof (directed_mover_path_bridge_typed Sigma (F++Gamma) g (port_gap port) d args
    (wk N (port_raw port)) (port_pre port) (port_carried port) (port_comparison port)
    (ordinary_mover_port_return P s g d B args port q)
    checked gap opened agap weak_gap pre carried weak_x comparison rt) as result.
  now rewrite tob in result.
Qed.

Local Lemma comparison_left_endpoint Sigma Gamma g B x y q l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma r (cell Eq g B x y)) ->
  derivable Sigma (j_tm Gamma q (eqT (cell Eq g B x y) l r)) ->
  derivable Sigma (j_tm Gamma l (cell Eq g B x y)).
Proof.
  intros checked rt qt.
  set (T := cell Eq g B x y).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as formed. fold T in formed.
  destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ l r formed) as [_ shape].
  cbv zeta in shape. fold T in qt. rewrite shape in qt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qt)) as EqT.
  exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ EqT)).
Qed.

Theorem ordinary_mover_tower_extend_typed Sigma Gamma d es s g rank tower A A0 B a b :
  definitions_ok Sigma -> g <= 1 -> operation_entries es -> of_maps B ->
  derivable Sigma (j_ctx (sg_ctx es ++ Gamma)) ->
  derivable Sigma (j_args Gamma s (sg_ctx es)) ->
  let P := Sg d es in
  ordinary_mover_tower_typed Sigma Gamma P s g rank tower A A0 B ->
  ordinary_mover_port_typed Sigma Gamma P s g rank tower A A0 B a ->
  ordinary_mover_port_typed Sigma Gamma P s g rank tower A A0 B b ->
  side_holds (s_gap Eq (port_gap a) A) -> side_holds (s_gap Eq (port_gap b) A) ->
  side_holds (s_gap Eq (port_gap a) A0) -> side_holds (s_gap Eq (port_gap b) A0) ->
  side_holds (s_gap Eq g B) ->
  ordinary_mover_tower_typed Sigma Gamma P s g (S rank) (ordinary_mover_tower_extend P s g rank B tower a b)
    (cell To g A (port_pre a) (port_pre b))
    (cell To g A0 (mover_at_identity P s (port_pre a)) (mover_at_identity P s (port_pre b)))
    (cell To g B (port_raw a) (port_raw b)).
Proof.
  intros checked gap fragment based source model P tower_t at_ bt ag bg a0g b0g gout.
  set (F := morphism_frame P s). set (N := length F). set (pt := mover_at_identity P s).
  set (args := tower_args tower). set (mid := ordinary_mover_center_args P s tower).
  set (ca := tower_center tower). set (route := tower_calibration tower).
  set (q := ordinary_mover_pair_first_seed P s g rank tower a b).
  set (r := ordinary_mover_pair_second_seed P s g rank B tower a b).
  set (ra := ordinary_mover_port_return P s g rank B args a q).
  set (rb := ordinary_mover_port_return P s g rank B args b r).
  pose proof tower_t as [opened soa tob identity].
  pose proof at_ as [ax au av ap au0 av0 ap0 acan].
  pose proof bt as [bx bu bv bp bu0 bv0 bp0 bcan].
  fold F args N ca route mid in opened,soa,tob,identity.
  fold F pt ca in au,av,ap,au0,av0,ap0,acan,bu,bv,bp,bu0,bv0,bp0,bcan.
  pose proof (mover_identity_boundary_seed_typed Sigma Gamma g rank A0 B ca route mid
    (pt (port_pre a)) (pt (port_pre b)) (port_raw a) (port_raw b) (port_canonical a)
    checked gap identity au0 bu0 ax bx acan) as q_t.
  fold q in q_t.
  destruct (ordinary_mover_port_return_typed Sigma Gamma d es s g rank tower A A0 B a q
    checked gap fragment based source model tower_t at_ a0g gout q_t) as [rat [sa abeta]].
  cbv zeta in rat,abeta. fold P F N args pt mid ra in rat,abeta.
  set (ae := ordinary_mover_port_return_beta P s g rank B args a q). fold ae in abeta.
  pose proof (mover_identity_path_with_first_typed Sigma Gamma g (port_gap a) rank A0 B ca route mid
    (pt (port_pre a)) (pt (port_pre b)) (port_raw a) (port_raw b) (port_canonical a)
    (pt (port_carried a)) (pt (port_comparison a)) (pt ra) ae checked gap identity a0g gout
    au0 bu0 ax bx av0 ap0 acan) as path1_rule.
  pose proof (comparison_left_endpoint _ _ _ _ _ _ _ _ _ checked sa abeta) as rat0.

  pose proof (path1_rule rat0 abeta) as path1. cbv zeta in path1.
  set (p1 := ordinary_mover_pair_first_path P s g rank B tower a b).
  fold p1 in path1.
  set (a1 := directed_mover_path_bridge g (port_gap a) rank mid (port_raw a) (pt (port_pre a))
    (pt (port_carried a)) (pt (port_comparison a)) (pt ra)).
  fold a1 in path1.
  destruct (mover_bridge_types_formed Sigma g rank checked gap) as [_ Dt]. cbv zeta in Dt.
  pose proof identity as [can_args mid_args _ stB _ miB _ _ _].
  pose proof (DirectedMoverIdentityPath.mover_path_args_width Sigma Gamma g rank ca can_args) as sw.
  pose proof (DirectedMoverIdentityPath.mover_path_args_width Sigma Gamma g rank mid mid_args) as tw.
  destruct (mover_bridge_types_instance g rank ca (pt (port_pre a)) (pt (port_pre b))
    (port_raw a) (port_raw b) (port_canonical a) sw) as [_ start_eq].
  destruct (mover_bridge_types_instance g rank mid (pt (port_pre a)) (pt (port_pre b))
    (port_raw a) (port_raw b) a1 tw) as [_ end_eq].
  cbv zeta in start_eq,end_eq. rewrite stB in start_eq. rewrite miB in end_eq.
  assert (r_t : derivable Sigma (j_tm Gamma r
    (cell Eq g B (DirectedIdentityMover.mover_apply g rank mid (pt (port_pre b))) (port_raw b)))).
  { unfold r,ordinary_mover_pair_second_seed,mover_identity_second_seed. fold p1.
    rewrite <- end_eq. eapply (equality_substitution_transport_typed _ _ _ _ _ _ _ _ checked path1 Dt); try eassumption.
    - discriminate.
    - change (derivable Sigma (j_tm Gamma (port_canonical b)
        ((mover_second_bridge_type g rank)[^ [port_canonical a;port_raw b;port_raw a;
          pt (port_pre b);pt (port_pre a)] ++ ca]))). now rewrite start_eq. }
  destruct (ordinary_mover_port_return_typed Sigma Gamma d es s g rank tower A A0 B b r
    checked gap fragment based source model tower_t bt b0g gout r_t) as [rbt [sb bbeta]].
  cbv zeta in rbt,bbeta. fold P F N args pt mid rb in rbt,bbeta.
  set (be := ordinary_mover_port_return_beta P s g rank B args b r). fold be in bbeta.
  pose proof (comparison_left_endpoint _ _ _ _ _ _ _ _ _ checked sb bbeta) as rbt0.

  pose proof (mover_identity_path_successor_typed Sigma Gamma g (port_gap a) (port_gap b) rank A0 B
    ca route mid (pt (port_pre a)) (pt (port_pre b)) (port_raw a) (port_raw b) (port_canonical a) (port_canonical b)
    (pt (port_carried a)) (pt (port_comparison a)) (pt ra) ae (pt (port_carried b)) (pt (port_comparison b)) (pt rb) be
    checked gap identity a0g b0g gout au0 bu0 ax bx av0 ap0 bv0 bp0 acan bcan rat0 rbt0 abeta bbeta) as route2.
  cbv zeta in route2.
  pose proof (ordinary_mover_port_bridge_typed Sigma Gamma P s g rank tower A A0 B a q
    checked gap tower_t at_ ag gout rat) as at_bridge.
  pose proof (ordinary_mover_port_bridge_typed Sigma Gamma P s g rank tower A A0 B b r
    checked gap tower_t bt bg gout rbt) as bt_bridge.
  cbv zeta in at_bridge,bt_bridge. fold F N args in at_bridge,bt_bridge.
  set (oa := ordinary_mover_port_bridge P s g rank B args a q).
  set (ob := ordinary_mover_port_bridge P s g rank B args b r).
  fold oa in at_bridge. fold ob in bt_bridge.
  pose proof (term_context _ _ _ _ au) as frame.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame ax) as wax.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame bx) as wbx.
  fold N in wax,wbx. fold F N in tob.
  rewrite <- soa in au,bu. rewrite <- tob in wax,wbx,at_bridge,bt_bridge.
  pose proof (directed_mover_instance_extend Sigma (F++Gamma) g rank args (port_pre a) (port_pre b)
    (wk N (port_raw a)) (wk N (port_raw b)) oa ob checked gap opened au bu wax wbx at_bridge bt_bridge) as extended.
  destruct (directed_mover_instance_types g rank args (port_pre a) (port_pre b)
    (wk N (port_raw a)) (wk N (port_raw b)) oa ob) as [as2 bs2].
  cbv zeta in as2,bs2. rewrite soa in as2. rewrite tob in bs2.
  set (more := ordinary_mover_tower_extend P s g rank B tower a b).
  change (ordinary_mover_tower_typed Sigma Gamma P s g (S rank) more
    (cell To g A (port_pre a) (port_pre b)) (cell To g A0 (pt (port_pre a)) (pt (port_pre b)))
    (cell To g B (port_raw a) (port_raw b))).
  constructor.
  - exact extended.
  - exact as2.
  - exact bs2.
  - assert (width : length (morphism_point P s) = N).
    { unfold N,F,morphism_point. rewrite morphism_frame_width,length_app,one_mor_length.
      pose proof (arguments_length _ _ _ _ model) as len. rewrite sg_ctx_length in len.
      unfold P,sg_size,sg_mor. cbn [entries dir_of]. lia. }
    unfold ordinary_mover_center_args at 1.
    unfold more,ordinary_mover_tower_extend. cbn [tower_args tower_center tower_calibration].
    fold pt q r ra rb oa ob.
    rewrite map_app. cbn [map].
    assert (cancel : forall x, pt (wk N x) = x)
      by (intro x; unfold pt,mover_at_identity; rewrite <- width; apply SourceSubstitution.subst_args_cancel_wk).
    assert (bridge_shape : forall port seed, pt (ordinary_mover_port_bridge P s g rank B args port seed) =
      directed_mover_path_bridge g (port_gap port) rank mid (port_raw port)
        (pt (port_pre port)) (pt (port_carried port)) (pt (port_comparison port))
        (pt (ordinary_mover_port_return P s g rank B args port seed))).
    { intros port seed. unfold pt,mover_at_identity,ordinary_mover_port_bridge. fold F N.
      rewrite (directed_mover_path_bridge_substitution Sigma (F++Gamma)) by assumption.
      fold pt. now rewrite cancel. }
    unfold oa,ob. rewrite !bridge_shape,!cancel.
    exact route2.
Qed.
