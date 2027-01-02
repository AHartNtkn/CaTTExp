(* A calibrated identity path through the arguments of one directed mover. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedMoverTransportCalibration DirectedMoverCoherence DirectedMoverInstanceExtend
  DirectedMoverPathCalibration DirectedMoverPathValues DirectedMoverSyntax EqualitySubstitutionPath
  ReflexivityTemplate RenamingSyntax SubstitutionInduction SubstitutionJudgment.
Import ListNotations.

Record mover_identity_path_typed Sigma Gamma g d A B start route stop : Prop := {
  mover_path_start : derivable Sigma (j_sub Gamma start (mover_context (directed_mover g d)));
  mover_path_stop : derivable Sigma (j_sub Gamma stop (mover_context (directed_mover g d)));
  mover_path_source0 : (mover_source (directed_mover g d))[^start] = A;
  mover_path_target0 : (mover_target (directed_mover g d))[^start] = B;
  mover_path_source1 : (mover_source (directed_mover g d))[^stop] = A;
  mover_path_target1 : (mover_target (directed_mover g d))[^stop] = B;
  mover_path_route : equality_substitution_path_typed Sigma (mover_context (directed_mover g d))
    Gamma (at_ start) route (at_ stop);
  mover_path_constant_source : equality_path_constant (mover_source (directed_mover g d)) A route;
  mover_path_constant_target : equality_path_constant (mover_target (directed_mover g d)) B route
}.

Local Lemma mover_path_args_width Sigma Gamma g d s :
  derivable Sigma (j_sub Gamma s (mover_context (directed_mover g d))) ->
  length s = length (mover_context (directed_mover g d)).
Proof.
  intro typed. apply substitution_iff in typed as [_ args]. exact (arguments_length _ _ _ _ args).
Qed.

Local Lemma mover_path_boundary_typed Sigma Gamma g d A B start route stop a' b' a b :
  definitions_ok Sigma -> g <= 1 -> mover_identity_path_typed Sigma Gamma g d A B start route stop ->
  derivable Sigma (j_tm Gamma a' A) -> derivable Sigma (j_tm Gamma b' A) ->
  derivable Sigma (j_tm Gamma a B) -> derivable Sigma (j_tm Gamma b B) ->
  let more := [b;a;b';a'] in
  equality_substitution_path_typed Sigma (mover_path_boundary_frame g d) Gamma
    (at_ (more++start)) (append_mover_boundary_path a' b' a b route) (at_ (more++stop)).
Proof.
  intros checked gap path at' bt' atype btype more.
  destruct path as [s t sa sb ta tb p ca cb].
  pose proof (typed_append_mover_boundary_path Sigma Gamma g d _ _ _ a' b' a b A B
    checked gap p sa sb ca cb at' bt' atype btype) as extended.
  eapply path_change_end.
  - eapply EqualitySubstitutionPath.path_change_start; [exact extended|].
    intro i. symmetry. apply DirectedMoverPathValues.append_mover_boundary_assignment_at.
  - apply DirectedMoverPathValues.append_mover_boundary_assignment_at.
Qed.

Definition mover_identity_boundary_seed g d route a' b' a b a0 :=
  equality_substitution_transport (append_mover_boundary_path a' b' a b route)
    (mover_first_bridge_type g d) a0.

Lemma mover_identity_boundary_seed_typed Sigma Gamma g d A B start route stop a' b' a b a0 :
  definitions_ok Sigma -> g <= 1 -> mover_identity_path_typed Sigma Gamma g d A B start route stop ->
  derivable Sigma (j_tm Gamma a' A) -> derivable Sigma (j_tm Gamma b' A) ->
  derivable Sigma (j_tm Gamma a B) -> derivable Sigma (j_tm Gamma b B) ->
  derivable Sigma (j_tm Gamma a0 (cell Eq g B (DirectedIdentityMover.mover_apply g d start a') a)) ->
  derivable Sigma (j_tm Gamma (mover_identity_boundary_seed g d route a' b' a b a0)
    (cell Eq g B (DirectedIdentityMover.mover_apply g d stop a') a)).
Proof.
  intros checked gap path at' bt' atype btype seed.
  pose proof (mover_path_boundary_typed Sigma Gamma g d A B start route stop a' b' a b
    checked gap path at' bt' atype btype) as extension. cbv zeta in extension.
  destruct path as [s t sa sb ta tb p ca cb].
  pose proof (mover_path_args_width Sigma Gamma g d start s) as sw.
  pose proof (mover_path_args_width Sigma Gamma g d stop t) as tw.
  destruct (mover_bridge_types_instance g d start a' b' a b a0 sw) as [ss _].
  destruct (mover_bridge_types_instance g d stop a' b' a b a0 tw) as [tt _].
  cbv zeta in ss,tt. rewrite sb in ss. rewrite tb in tt.
  destruct (mover_bridge_types_formed Sigma g d checked gap) as [Ct _].
  cbv zeta in Ct.
  unfold mover_identity_boundary_seed.
  rewrite <- tt.
  eapply equality_substitution_transport_typed; try eassumption.
  - discriminate.
  - now rewrite ss.
Qed.

Definition mover_identity_path_with_first g i d route stop a' b' a b a0 v p r beta :=
  directed_mover_path_coordinate g i d stop a a' v p r (mover_first_bridge_type g d)
    (at_ ([b;a;b';a']++stop)) (append_mover_boundary_path a' b' a b route) a0 beta.

Lemma mover_identity_path_with_first_typed Sigma Gamma g i d A B start route stop a' b' a b a0 v p r beta :
  definitions_ok Sigma -> g <= 1 -> mover_identity_path_typed Sigma Gamma g d A B start route stop ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma a' A) -> derivable Sigma (j_tm Gamma b' A) ->
  derivable Sigma (j_tm Gamma a B) -> derivable Sigma (j_tm Gamma b B) ->
  derivable Sigma (j_tm Gamma v A) -> derivable Sigma (j_tm Gamma p (cell Eq i A v a')) ->
  derivable Sigma (j_tm Gamma a0 (cell Eq g B (DirectedIdentityMover.mover_apply g d start a') a)) ->
  let R := cell Eq g B (DirectedIdentityMover.mover_apply g d stop v) a in
  derivable Sigma (j_tm Gamma r R) ->
  derivable Sigma (j_tm Gamma beta (eqT R r
    (DirectedMoverTransportCalibration.backward_moved_comparison g i d stop a a' v p
      (mover_identity_boundary_seed g d route a' b' a b a0)))) ->
  let L := mover_first_bridge_type g d in
  let frame := L :: mover_path_boundary_frame g d in
  let more := [b;a;b';a'] in
  let a1 := directed_mover_path_bridge g i d stop a a' v p r in
  equality_substitution_path_typed Sigma frame Gamma (at_ (a0::more++start))
    (mover_identity_path_with_first g i d route stop a' b' a b a0 v p r beta)
    (at_ (a1::more++stop)).
Proof.
  intros checked gap path Ag Bg at' bt' atype btype vt pt seed R rt betat L frame more a1.
  pose proof (mover_path_boundary_typed Sigma Gamma g d A B start route stop a' b' a b
    checked gap path at' bt' atype btype) as extension. cbv zeta in extension. fold more in extension.
  destruct path as [s t sa sb ta tb path ac bc].
  pose proof (mover_path_args_width Sigma Gamma g d start s) as sw.
  pose proof (mover_path_args_width Sigma Gamma g d stop t) as tw.
  destruct (mover_bridge_types_instance g d start a' b' a b a0 sw) as [ss _].
  destruct (mover_bridge_types_instance g d stop a' b' a b a0 tw) as [tt _].
  cbv zeta in ss,tt. fold L more in ss,tt.
  assert (cp : derivable Sigma (j_tm Gamma a0 (L[^more++start]))) by now rewrite ss,sb.
  destruct (mover_bridge_types_formed Sigma g d checked gap) as [Lt _].
  cbv zeta in Lt. fold L in Lt.
  assert (kind : exists X x y, L = cell Eq g X x y) by (unfold L,mover_first_bridge_type; do 3 eexists; reflexivity).
  unfold R in rt,betat.
  rewrite <- ta in Ag,at',vt,pt. rewrite <- tb in Bg,atype,rt,betat.
  pose proof (directed_mover_path_coordinate_typed Sigma (mover_path_boundary_frame g d) Gamma
    g i d stop a a' v p r L (at_ (more++start)) (at_ (more++stop))
    (append_mover_boundary_path a' b' a b route) a0 beta checked gap t Ag Bg at' vt atype pt
    extension (equality_substitution_path_end_typed _ _ _ _ _ _ extension) Lt kind cp tt rt betat)
    as calibrated.
  unfold mover_identity_path_with_first. fold L more.
  eapply path_change_end.
  - eapply EqualitySubstitutionPath.path_change_start; [exact calibrated|].
    intros [|j]; reflexivity.
  - intros [|j]; reflexivity.
Qed.

Definition mover_identity_second_seed g d route b0 :=
  equality_substitution_transport route (mover_second_bridge_type g d) b0.

Local Lemma mover_identity_prefix_constant g i d A B route stop a' b' a b a0 v p r beta :
  (mover_source (directed_mover g d))[^stop] = A ->
  (mover_target (directed_mover g d))[^stop] = B ->
  equality_path_constant (mover_source (directed_mover g d)) A route ->
  equality_path_constant (mover_target (directed_mover g d)) B route ->
  let more := mover_identity_path_with_first g i d route stop a' b' a b a0 v p r beta in
  equality_path_constant (wk_ty 1 (mover_boundary_source g d)) (cell To g A a' b') more /\
  equality_path_constant (wk_ty 1 (mover_boundary_target g d)) (cell To g B a b) more.
Proof.
  intros source target ac bc more.
  destruct (append_mover_boundary_constant g d route a' b' a b A B ac bc) as [ac4 bc4].
  pose proof (DirectedMoverPathValues.append_mover_boundary_assignment_at a' b' a b stop) as shape.
  destruct (DirectedMoverPathValues.append_mover_boundary_types g d (at_ stop)
    a' b' a b A B source target) as [s4 t4].
  cbv zeta in ac4,bc4,s4,t4.
  rewrite (sub_ty_ext _ _ _ shape) in s4. rewrite (sub_ty_ext _ _ _ shape) in t4.
  unfold more,mover_identity_path_with_first,directed_mover_path_coordinate.
  split; apply changed_coordinate_keeps_type; assumption.
Qed.

Definition mover_identity_path_successor g i j d route stop a' b' a b a0 b0 v p r e w q h f :=
  let a1 := directed_mover_path_bridge g i d stop a a' v p r in
  let route1 := mover_identity_path_with_first g i d route stop a' b' a b a0 v p r e in
  directed_mover_path_coordinate g j d stop b b' w q h (mover_second_bridge_type g d)
    (at_ ([a1;b;a;b';a']++stop)) route1 b0 f.

Theorem mover_identity_path_successor_typed Sigma Gamma g i j d A B start route stop a' b' a b a0 b0
  v p r e w q h f :
  definitions_ok Sigma -> g <= 1 -> mover_identity_path_typed Sigma Gamma g d A B start route stop ->
  side_holds (s_gap Eq i A) -> side_holds (s_gap Eq j A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma a' A) -> derivable Sigma (j_tm Gamma b' A) ->
  derivable Sigma (j_tm Gamma a B) -> derivable Sigma (j_tm Gamma b B) ->
  derivable Sigma (j_tm Gamma v A) -> derivable Sigma (j_tm Gamma p (cell Eq i A v a')) ->
  derivable Sigma (j_tm Gamma w A) -> derivable Sigma (j_tm Gamma q (cell Eq j A w b')) ->
  derivable Sigma (j_tm Gamma a0 (cell Eq g B (DirectedIdentityMover.mover_apply g d start a') a)) ->
  derivable Sigma (j_tm Gamma b0 (cell Eq g B (DirectedIdentityMover.mover_apply g d start b') b)) ->
  let R := cell Eq g B (DirectedIdentityMover.mover_apply g d stop v) a in
  let S := cell Eq g B (DirectedIdentityMover.mover_apply g d stop w) b in
  derivable Sigma (j_tm Gamma r R) -> derivable Sigma (j_tm Gamma h S) ->
  derivable Sigma (j_tm Gamma e (eqT R r (backward_moved_comparison g i d stop a a' v p
    (mover_identity_boundary_seed g d route a' b' a b a0)))) ->
  let route1 := mover_identity_path_with_first g i d route stop a' b' a b a0 v p r e in
  derivable Sigma (j_tm Gamma f (eqT S h (backward_moved_comparison g j d stop b b' w q
    (mover_identity_second_seed g d route1 b0)))) ->
  let a1 := directed_mover_path_bridge g i d stop a a' v p r in
  let b1 := directed_mover_path_bridge g j d stop b b' w q h in
  mover_identity_path_typed Sigma Gamma g (Datatypes.S d)
    (cell To g A a' b') (cell To g B a b) ([b0;a0;b;a;b';a']++start)
    (mover_identity_path_successor g i j d route stop a' b' a b a0 b0 v p r e w q h f)
    ([b1;a1;b;a;b';a']++stop).
Proof.
  intros checked gap path agap jgap bgap at' bt' atype btype vt pt wt qt a0t b0t R S rt ht et path1 ft a1 b1.
  pose proof (mover_identity_path_with_first_typed Sigma Gamma g i d A B start route stop a' b' a b a0 v p r e
    checked gap path agap bgap at' bt' atype btype vt pt a0t rt et) as route1.
  cbv zeta in route1. fold path1 a1 in route1.
  destruct path as [s t sa sb ta tb path ac bc].
  pose proof (mover_path_args_width Sigma Gamma g d start s) as sw.
  pose proof (mover_path_args_width Sigma Gamma g d stop t) as tw.
  destruct (mover_bridge_types_instance g d start a' b' a b a0 sw) as [_ fs].
  destruct (mover_bridge_types_instance g d stop a' b' a b a1 tw) as [_ fe].
  set (D := mover_second_bridge_type g d). fold D in fs,fe. cbv zeta in fs,fe.
  destruct (mover_bridge_types_formed Sigma g d checked gap) as [_ Dt].
  cbv zeta in Dt. fold D in Dt.
  set (F := mover_first_bridge_type g d :: mover_path_boundary_frame g d).
  fold F in route1,Dt.
  assert (cp : derivable Sigma (j_tm Gamma b0 (D[^ [a0;b;a;b';a']++start]))) by now rewrite fs,sb.
  assert (kind : exists X x y, D = cell Eq g X x y) by (unfold D,mover_second_bridge_type; do 3 eexists; reflexivity).
  unfold R,S in rt,ht,ft.
  rewrite <- ta in jgap,agap,vt,pt,wt,qt,at',bt'.
  rewrite <- tb in bgap,atype,btype,rt,ht,ft.
  pose proof (directed_mover_path_coordinate_typed Sigma F Gamma
    g j d stop b b' w q h D _ _ path1 b0 f checked gap t jgap bgap bt' wt btype qt
    route1 (equality_substitution_path_end_typed _ _ _ _ _ _ route1) Dt kind cp fe ht ft) as finish.
  pose proof (directed_mover_path_bridge_typed Sigma Gamma g i d stop a a' v p r
    checked gap t agap bgap at' vt atype pt rt) as a1t.
  pose proof (directed_mover_path_bridge_typed Sigma Gamma g j d stop b b' w q h
    checked gap t jgap bgap bt' wt btype qt ht) as b1t.
  destruct (directed_mover_instance_types g d start a' b' a b a0 b0) as [source0 target0].
  destruct (directed_mover_instance_types g d stop a' b' a b a1 b1) as [source1 target1].
  cbv zeta in source0,target0,source1,target1.
  assert (sameA : (mover_source (directed_mover g d))[^stop] = (mover_source (directed_mover g d))[^start])
    by now rewrite sa,ta.
  assert (sameB : (mover_target (directed_mover g d))[^stop] = (mover_target (directed_mover g d))[^start])
    by now rewrite sb,tb.
  pose proof (directed_mover_instance_extend Sigma Gamma g d stop a' b' a b a1 b1
    checked gap t at' bt' atype btype a1t b1t) as t1.
  rewrite sameA in at',bt'. rewrite sameB in atype,btype.
  rewrite <- sb in a0t,b0t.
  pose proof (directed_mover_instance_extend Sigma Gamma g d start a' b' a b a0 b0
    checked gap s at' bt' atype btype a0t b0t) as s1.
  destruct (mover_identity_prefix_constant g i d A B route stop a' b' a b a0 v p r e
    ta tb ac bc) as [ac5 bc5].
  cbv zeta in ac5,bc5. fold path1 in ac5,bc5.
  pose proof (DirectedMoverPathValues.append_mover_boundary_assignment_at a' b' a b stop) as same4.
  destruct (DirectedMoverPathValues.append_mover_boundary_types g d (at_ stop) a' b' a b A B ta tb)
    as [s4 t4].
  cbv zeta in s4,t4. rewrite (sub_ty_ext _ _ _ same4) in s4. rewrite (sub_ty_ext _ _ _ same4) in t4.
  assert (s5 : (wk_ty 1 (mover_boundary_source g d))[^ [a1;b;a;b';a']++stop] = cell To g A a' b').
  { change ((wk_ty (length [a1]) (mover_boundary_source g d))[^ [a1]++([b;a;b';a']++stop)] = cell To g A a' b').
    now rewrite ContractionReflexivityTyping.reflexivity_substitute_outer. }
  assert (t5 : (wk_ty 1 (mover_boundary_target g d))[^ [a1;b;a;b';a']++stop] = cell To g B a b).
  { change ((wk_ty (length [a1]) (mover_boundary_target g d))[^ [a1]++([b;a;b';a']++stop)] = cell To g B a b).
    now rewrite ContractionReflexivityTyping.reflexivity_substitute_outer. }
  pose proof (changed_coordinate_keeps_type false path1 g D _
    b0 b1 (calibrated_moved_bridge g j d stop b b' w q (mover_identity_second_seed g d path1 b0) h f)
    _ _ ac5 s5) as ac6.
  pose proof (changed_coordinate_keeps_type false path1 g D _
    b0 b1 (calibrated_moved_bridge g j d stop b b' w q (mover_identity_second_seed g d path1 b0) h f)
    _ _ bc5 t5) as bc6.
  rewrite wk_ty_plus in ac6,bc6.
  rewrite <- DirectedMoverPathValues.mover_boundary_source_final in ac6.
  rewrite <- DirectedMoverPathValues.mover_boundary_target_final in bc6.
  constructor; try assumption.
  - now rewrite sa in source0.
  - now rewrite sb in target0.
  - now rewrite ta in source1.
  - now rewrite tb in target1.
  - unfold mover_identity_path_successor. fold D a1 path1.
    eapply path_change_end.
    + eapply EqualitySubstitutionPath.path_change_start; [exact finish|].
      intros [|n]; reflexivity.
    + intros [|n]; reflexivity.
Qed.
