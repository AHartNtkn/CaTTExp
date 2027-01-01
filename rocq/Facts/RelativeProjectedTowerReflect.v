(* Lift the prescribed comparison in a successor pair and reflect it back exactly. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair ConstantResultCompositeActionComparison ConstantResultComposition
  ConstantResultNativeLiftAction ConstantResultNativeRetractionUnit ConstantResultRetractionOpen ConstantResultRetractionPaths ContractionReflexivityTyping DependentPairEvaluation
  DiagonalComparedFields PasteSubstitution PostcompositionSubstitution Presupposition EqualityPathTransport ProjectedSuccessorFields ProjectedSuccessorReflection ProjectedTelescopeWeakening ProjectedUnaryOverShape
  RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedReflectionWeakening RelativeProjectedTowerPosted RelativeProjectedTowerStep RelativeProjectedTowerSyntax
  RelativeTruncationComparisonStep RenamingSyntax ResultTypeFormation SquareResultCongruence UnaryComparedFieldsCenter
  UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Reflect.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level) (x y q e r : tm).
Local Definition H := relative_raw_hom level.
Local Definition Raw := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition C := RelativeProjectedTowerSyntax.C W X level.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition native := RelativeProjectedTowerSyntax.native D d level.
Local Definition F := UnaryPostCongruence.F W X D d (faces H).
Local Definition ix := native x.
Local Definition iy := native y.
Local Definition Q := cell Eq 1 A ix iy.
Local Definition J := relative_projected_successor_hom W X B p D d level x y q.
Local Definition base := relative_projected_successor_base W X B p D d level x y q.
Local Definition post := relative_projected_successor_native D d level x y.
Local Definition first := RelativeProjectedTowerSyntax.first level.
Local Definition over := RelativeProjectedTowerSyntax.over level.

Local Lemma body_at u :
  H = Hom (Some ([W],X)) 1 (faces H) -> F[! [u]] = native u.
Proof.
  intro shape. unfold F. rewrite UnaryPostCongruence.body_at.
  exact (f_equal (fun K => term (postc (Cel K u) D d)) (eq_sym shape)).
Qed.

Local Definition tail_face := last (faces H) (Eq,var 0,var 0).
Local Definition raw_prefix := Hom (Some ([W],X)) 1 (removelast (faces H)).
Local Definition lower_source := snd (fst tail_face).
Local Definition lower_target := snd tail_face.
Local Definition post_prefix := unary_post_result_hom D d raw_prefix.
Local Definition post_source := term (postc (Cel raw_prefix lower_source) D d).
Local Definition post_target := term (postc (Cel raw_prefix lower_target) D d).

Definition relative_projected_successor_recover G unit :=
  retract_comparison_open 1 (ty_of raw_prefix) (ty_of post_prefix)
    lower_source lower_target post_source post_target F G unit x y.

Local Lemma recover_snoc prefix l u G unit :
  H = with_face (Hom (Some ([W],X)) 1 prefix) Eq l u ->
  relative_projected_successor_recover G unit =
    let K := Hom (Some ([W],X)) 1 prefix in
    retract_comparison_open 1 (ty_of K) (ty_of (unary_post_result_hom D d K)) l u
      (term (postc (Cel K l) D d)) (term (postc (Cel K u) D d)) F G unit x y.
Proof.
  intro H_snoc.
  cbv delta [relative_projected_successor_recover raw_prefix post_prefix lower_source lower_target
    post_source post_target tail_face].
  assert (faces_shape : faces H = prefix ++ [(Eq,l,u)]) by now rewrite H_snoc.
  rewrite faces_shape, removelast_app, last_last by discriminate. rewrite app_nil_r.
  cbn [removelast fst snd app].
  reflexivity.
Qed.

Local Lemma raw_snoc :
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  exists prefix l u, H = with_face (Hom (Some ([W],X)) 1 prefix) Eq l u.
Proof.
  intro typed.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape.
  pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all.
  pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive.
  fold H in H_shape,all,positive.
  destruct (faces H) as [|[[k l] u] prefix] using rev_ind; [contradiction|].
  apply Forall_app in all as [_ tail]. inversion tail as [|? ? same _]. cbn in same. subst k.
  exists prefix,l,u. exact H_shape.
Qed.

Theorem relative_projected_successor_recover_typed G unit :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 Raw)) ->
  derivable Sigma (j_tm (Raw :: Gamma) unit (RelativeProjectedTowerJudgments.returns W X D d level G)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x Raw) ->
  derivable Sigma (j_tm Gamma y Raw) ->
  derivable Sigma (j_tm (Q :: Gamma) (relative_projected_successor_recover G unit)
    (wk_ty 1 (cell Eq 1 Raw x y))).
Proof.
  intros checked typed G_t unit_t Wt Xt Dt dt xt yt.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) as H_shape.
  pose proof (relative_level_raw_formed _ _ _ _ _ _ _ _ _ typed) as Raw_t.
  pose proof (relative_level_posted_formed _ _ _ _ _ _ _ _ _ typed) as A_t.
  pose proof (relative_level_raw_faces _ _ _ _ _ _ _ _ _ typed) as all.
  pose proof (relative_level_raw_nonempty _ _ _ _ _ _ _ _ _ typed) as positive.
  fold H in H_shape,all,positive. change (derivable Sigma (j_ty Gamma Raw)) in Raw_t.
  change (derivable Sigma (j_ty Gamma A)) in A_t.
  assert (F_t : derivable Sigma (j_tm (Raw :: Gamma) F (wk_ty 1 A))).
  { unfold F,Raw,A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite H_shape at 1 3.
    apply unary_post_body_typed; [exact checked|exact all|exact positive|exact Wt|exact Xt|exact Dt|exact dt|].
    unfold UnaryPostCongruence.A,UnaryPostCongruence.H. now rewrite <- H_shape. }
  assert (F_at : forall t, F[! [t]] = native t).
  { intro t. unfold F,native,RelativeProjectedTowerSyntax.native.
    rewrite UnaryPostCongruence.body_at. exact (f_equal (fun K => term (postc (Cel K t) D d)) (eq_sym H_shape)). }
  destruct (raw_snoc typed) as (prefix & l & u & snoc).
  set (K := Hom (Some ([W],X)) 1 prefix).
  fold K in snoc.
  assert (r_shape : Raw = cell Eq 1 (ty_of K) l u).
  { unfold Raw. rewrite snoc,ReflexivityTemplate.reflexivity_type_add_face. reflexivity. }
  assert (a_shape : A = cell Eq 1 (ty_of (unary_post_result_hom D d K))
    (term (postc (Cel K l) D d)) (term (postc (Cel K u) D d))).
  { unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite snoc,unary_post_result_type_snoc. reflexivity. }
  rewrite (recover_snoc prefix l u G unit snoc).
  change (derivable Sigma (j_tm (Raw :: Gamma) unit
    (eqT (wk_ty 1 Raw) (compose_open_terms G F) (var 0)))) in unit_t.
  unfold Q,ix,iy. rewrite <- !F_at.
  rewrite r_shape in Raw_t,F_t,G_t,unit_t,xt,yt |- *.
  rewrite a_shape in A_t,F_t,G_t |- *.
  exact (retract_comparison_open_typed 1 _ _ l u _ _ F G unit x y Sigma Gamma checked
    Raw_t A_t F_t G_t unit_t xt yt).
Qed.

Theorem relative_projected_successor_recover_unit_at G unit t :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 Raw)) ->
  derivable Sigma (j_tm (Raw :: Gamma) unit (RelativeProjectedTowerJudgments.returns W X D d level G)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x Raw) ->
  derivable Sigma (j_tm Gamma y Raw) ->
  derivable Sigma (j_tm Gamma t (cell Eq 1 Raw x y)) ->
  exists w, derivable Sigma (j_tm Gamma w
    (eqT (cell Eq 1 Raw x y) ((relative_projected_successor_recover G unit)[! [post t]]) t)).
Proof.
  intros checked typed G_t unit_t Wt Xt Dt dt xt yt tt.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) as H_shape.
  pose proof (relative_level_raw_formed _ _ _ _ _ _ _ _ _ typed) as Raw_t.
  pose proof (relative_level_posted_formed _ _ _ _ _ _ _ _ _ typed) as A_t.
  pose proof (relative_level_raw_faces _ _ _ _ _ _ _ _ _ typed) as all.
  pose proof (relative_level_raw_nonempty _ _ _ _ _ _ _ _ _ typed) as positive.
  fold H in H_shape,all,positive. change (derivable Sigma (j_ty Gamma Raw)) in Raw_t.
  change (derivable Sigma (j_ty Gamma A)) in A_t.
  assert (F_t : derivable Sigma (j_tm (Raw :: Gamma) F (wk_ty 1 A))).
  { unfold F,Raw,A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite H_shape at 1 3.
    apply unary_post_body_typed; [exact checked|exact all|exact positive|exact Wt|exact Xt|exact Dt|exact dt|].
    unfold UnaryPostCongruence.A,UnaryPostCongruence.H. now rewrite <- H_shape. }
  assert (p_shape : UnaryPostCongruence.native W X D d (faces H) x y t = post t).
  { exact (f_equal (fun K => term (postc (Cel (with_face K Eq x y) t) D d)) (eq_sym H_shape)). }
  pose proof (UnaryPostCongruence.native_typed W X D d (faces H) x Sigma Gamma checked all positive Wt Xt Dt dt
    y t ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact tt)) as native_t.
  pose proof (unary_post_congruence_typed W X D d (faces H) x Sigma Gamma y t
    checked all positive Wt Xt Dt dt ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact xt)
    ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact yt) ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact tt)) as compare_t.
  unfold unary_post_congruence_type in compare_t.
  rewrite p_shape in native_t,compare_t.
  unfold UnaryPostCongruence.action,UnaryPostCongruence.Q,UnaryPostCongruence.image,UnaryPostCongruence.A,UnaryPostCongruence.H in native_t,compare_t.
  rewrite <- H_shape in native_t,compare_t.
  change (derivable Sigma (j_tm Gamma (post t) (cell Eq 1 A (native x) (native y)))) in native_t.
  change (derivable Sigma (j_tm Gamma (unary_post_congruence W X D d (faces H) x y t)
    (eqT (cell Eq 1 A (native x) (native y)) (post t)
      (square_result_congruence 1 Raw A F x y t)))) in compare_t.
  rewrite <- !(body_at _ H_shape) in native_t,compare_t.
  change (derivable Sigma (j_tm (Raw :: Gamma) unit
    (eqT (wk_ty 1 Raw) (compose_open_terms G F) (var 0)))) in unit_t.
  destruct (raw_snoc typed) as (prefix & l & u & snoc).
  set (K := Hom (Some ([W],X)) 1 prefix).
  fold K in snoc.
  assert (r_shape : Raw = cell Eq 1 (ty_of K) l u).
  { unfold Raw. rewrite snoc,ReflexivityTemplate.reflexivity_type_add_face. reflexivity. }
  assert (a_shape : A = cell Eq 1 (ty_of (unary_post_result_hom D d K))
    (term (postc (Cel K l) D d)) (term (postc (Cel K u) D d))).
  { unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite snoc,unary_post_result_type_snoc. reflexivity. }
  rewrite (recover_snoc prefix l u G unit snoc),retract_comparison_open_at.
  rewrite r_shape in Raw_t,F_t,G_t,unit_t,xt,yt,tt,compare_t |- *.
  rewrite a_shape in A_t,F_t,G_t,native_t,compare_t.
  eexists. exact (retract_comparison_native_unit_typed 1 _ _ l u _ _ F G unit x y t (post t) _
    Sigma Gamma checked Raw_t A_t F_t G_t unit_t xt yt tt native_t compare_t).
Qed.

Theorem relative_projected_successor_reflects G unit eta :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 Raw)) ->
  derivable Sigma (j_tm (Raw :: Gamma) unit (RelativeProjectedTowerJudgments.returns W X D d level G)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 (RelativeProjectedTowerJudgments.covers W X D d level G))) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x Raw) ->
  derivable Sigma (j_tm Gamma y Raw) ->
  derivable Sigma (j_tm Gamma q Q) ->
  derivable Sigma (j_tm Gamma e (ty_of J)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p J base e)) ->
  let t := (relative_projected_successor_recover G unit)[! [q]] in
  derivable Sigma (j_tm Gamma t (cell Eq 1 Raw x y)) /\
  exists constraint, derivable Sigma (j_tm Gamma constraint (eqT Q (post t) q)).
Proof.
  intros checked typed G_t unit_t eta_t Wt Xt Bt pt Dt dt xt yt qt et rt.
  pose proof (relative_level_raw_formed Sigma Gamma W X B p D d level typed) as Raw_t.
  pose proof (relative_level_posted_formed Sigma Gamma W X B p D d level typed) as A_t.
  pose proof (relative_level_open_formed Sigma Gamma W X B p D d level typed) as Ct.
  pose proof (relative_level_open_over_formed Sigma Gamma W X B p D d level typed) as Rt.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape.
  pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all.
  pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive.
  change (derivable Sigma (j_ty Gamma Raw)) in Raw_t.
  change (derivable Sigma (j_ty Gamma A)) in A_t.
  change (derivable Sigma (j_ty (A :: Gamma) C)) in Ct.
  change (derivable Sigma (j_ty (C :: A :: Gamma) R)) in Rt.
  change (derivable Sigma (j_tm (Raw :: Gamma) unit
    (eqT (wk_ty 1 Raw) (compose_open_terms G F) (var 0)))) in unit_t.
  change (derivable Sigma (j_tm (R :: C :: A :: Gamma) eta
    (wk_ty 2 (eqT (wk_ty 1 A) (var 0) (compose_open_terms F G))))) in eta_t.
  fold H in H_shape,all,positive.
  assert (F_t : derivable Sigma (j_tm (Raw :: Gamma) F (wk_ty 1 A))).
  { unfold F,Raw,A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H.
    rewrite H_shape at 1 3.
    eapply (unary_post_body_typed W X D d (faces H) Sigma Gamma); try assumption.
    unfold UnaryPostCongruence.A,UnaryPostCongruence.H. now rewrite <- H_shape. }
  assert (F_at : forall u, F[! [u]] = native u).
  { intro u. unfold F,native,RelativeProjectedTowerSyntax.native.
    rewrite UnaryPostCongruence.body_at. exact (f_equal (fun K => term (postc (Cel K u) D d)) (eq_sym H_shape)). }
  pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level x checked typed Wt Xt Dt dt xt) as ix_t.
  pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level y checked typed Wt Xt Dt dt yt) as iy_t.
  fold ix in ix_t. fold iy in iy_t.
  destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level x checked typed xt) as [e0t r0t].
  destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level y checked typed yt) as [e1t r1t].
  change (derivable Sigma (j_tm Gamma (first x) (C[^ [ix]]))) in e0t.
  change (derivable Sigma (j_tm Gamma (over x) (R[^ [first x;ix]]))) in r0t.
  change (derivable Sigma (j_tm Gamma (first y) (C[^ [iy]]))) in e1t.
  change (derivable Sigma (j_tm Gamma (over y) (R[^ [first y;iy]]))) in r1t.
  destruct (raw_snoc typed) as (prefix & l & u & H_snoc).
  set (H0 := Hom (Some ([W],X)) 1 prefix).
  set (A0 := ty_of H0).
  set (B0 := ty_of (unary_post_result_hom D d H0)).
  set (L := term (postc (Cel H0 l) D d)).
  set (U := term (postc (Cel H0 u) D d)).
  assert (Raw_shape : Raw = cell Eq 1 A0 l u).
  { unfold Raw. rewrite H_snoc,ReflexivityTemplate.reflexivity_type_add_face. reflexivity. }
  assert (A_shape : A = cell Eq 1 B0 L U).
  { unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite H_snoc,unary_post_result_type_snoc. reflexivity. }
  set (M := compose_open_terms F G).
  set (candidate := retract_comparison_lift 1 A0 B0 l u L U F G unit x y q).
  set (native_candidate := post candidate).
  set (ap_candidate := square_result_congruence 1 Raw A F x y candidate).
  assert (q_action : derivable Sigma (j_tm Gamma q (cell Eq 1 (cell Eq 1 B0 L U) (F[! [x]]) (F[! [y]])))).
  { rewrite !F_at, <- A_shape. exact qt. }
  rewrite Raw_shape in Raw_t,F_t,G_t,unit_t,xt,yt.
  rewrite A_shape in A_t,F_t,G_t.
  destruct (retract_comparison_lift_typed 1 A0 B0 l u L U F G unit x y q Sigma Gamma
    checked Raw_t A_t F_t G_t unit_t xt yt q_action) as [candidate_t _].
  change (derivable Sigma (j_tm Gamma candidate (cell Eq 1 (cell Eq 1 A0 l u) x y))) in candidate_t.
  rewrite <- Raw_shape in candidate_t.
  assert (shape_post :
    UnaryPostCongruence.native W X D d (faces H) x y candidate = native_candidate).
  { exact (f_equal (fun K => term (postc (Cel (with_face K Eq x y) candidate) D d)) (eq_sym H_shape)). }
  pose proof (UnaryPostCongruence.native_typed W X D d (faces H) x Sigma Gamma checked all positive Wt Xt Dt dt
    y candidate ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact candidate_t)) as native_t.
  pose proof (unary_post_congruence_typed W X D d (faces H) x Sigma Gamma y candidate
    checked all positive Wt Xt Dt dt ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; fold Raw; rewrite Raw_shape; exact xt)
    ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; fold Raw; rewrite Raw_shape; exact yt) ltac:(unfold UnaryPostCongruence.P,UnaryPostCongruence.A,UnaryPostCongruence.H; rewrite <- H_shape; exact candidate_t)) as native_comparison_t.
  rewrite shape_post in native_t.
  unfold UnaryPostCongruence.Q,UnaryPostCongruence.image,UnaryPostCongruence.H in native_t.
  rewrite <- H_shape in native_t.
  change (derivable Sigma (j_tm Gamma native_candidate Q)) in native_t.
  set (post_cap := unary_post_congruence W X D d (faces H) x y candidate).
  fold post_cap in native_comparison_t.
  unfold unary_post_congruence_type in native_comparison_t.
  rewrite shape_post in native_comparison_t.
  cbv beta delta [UnaryPostCongruence.Q UnaryPostCongruence.image UnaryPostCongruence.action UnaryPostCongruence.A UnaryPostCongruence.H] in native_comparison_t.
  rewrite <- H_shape in native_comparison_t.
  change (derivable Sigma (j_tm Gamma post_cap (eqT Q native_candidate ap_candidate))) in native_comparison_t.
  set (observed := retract_comparison_native_lift_action 1 A0 B0 l u L U F G unit x y q native_candidate post_cap).
  assert (native_action : derivable Sigma (j_tm Gamma native_candidate
    (cell Eq 1 (cell Eq 1 B0 L U) (F[! [x]]) (F[! [y]]))))
    by (rewrite !F_at, <- A_shape; exact native_t).
  assert (post_shape : eqT Q native_candidate ap_candidate =
    eqT (cell Eq 1 (cell Eq 1 B0 L U) (F[! [x]]) (F[! [y]])) native_candidate
      (square_result_congruence 1 (cell Eq 1 A0 l u) (cell Eq 1 B0 L U) F x y candidate)).
  { unfold Q,ix,iy,ap_candidate. rewrite Raw_shape,A_shape,!F_at. reflexivity. }
  rewrite post_shape in native_comparison_t.
  destruct (retract_comparison_native_lift_action_typed 1 A0 B0 l u L U F G unit x y q native_candidate post_cap
    Sigma Gamma checked Raw_t A_t F_t G_t unit_t xt yt q_action native_action native_comparison_t) as [_ observed_t].
  pose proof (constant_result_composite_action_comparison_typed 1 B0 A0 B0 L U l u L U F G
    (F[! [x]]) (F[! [y]]) native_candidate q observed Sigma Gamma checked A_t Raw_t A_t G_t F_t
    ltac:(unfold ConstantResultCompositeActionComparison.A; rewrite F_at,<- A_shape; exact ix_t) ltac:(unfold ConstantResultCompositeActionComparison.A; rewrite F_at,<- A_shape; exact iy_t)
    native_action q_action ltac:(unfold ConstantResultCompositeActionComparison.B; rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ Raw_t); exact observed_t)) as composite.
  fold M in composite.
  (* The remaining application uses the two exact higher pairs at these endpoints. *)
  destruct (relative_projected_posted_pair_typed Sigma Gamma W X B p D d x y candidate level
    checked typed Wt Xt Bt pt Dt dt
    ltac:(change (derivable Sigma (j_tm Gamma x Raw)); rewrite Raw_shape; exact xt)
    ltac:(change (derivable Sigma (j_tm Gamma y Raw)); rewrite Raw_shape; exact yt) candidate_t) as [native_first native_over].
  set (pair := relative_projected_posted_pair W X B p D d x y level candidate).
  change (derivable Sigma (j_tm Gamma (fst pair)
    (ty_of (relative_projected_successor_hom W X B p D d level x y native_candidate)))) in native_first.
  change (derivable Sigma (j_tm Gamma (snd pair)
    (diagonal_compared_over B p
      (relative_projected_successor_hom W X B p D d level x y native_candidate)
      (relative_projected_successor_base W X B p D d level x y native_candidate) (fst pair)))) in native_over.
  set (lower := RelativeProjectedTowerSyntax.lower_hom W X D d level y).
  set (base_y := RelativeProjectedTowerSyntax.lower_base D d level y).
  destruct (relative_projected_level_lower_shape W X D d level y) as (low_prefix & low_l & low_r & low_shape).
  fold lower in low_shape.
  assert (C_y : C[^ [iy]] = UnaryComparedFieldsCenter.A W X low_prefix low_l low_r).
  { unfold C,RelativeProjectedTowerSyntax.C. rewrite <- ty_of_substitution.
    change (ty_of lower = UnaryComparedFieldsCenter.A W X low_prefix low_l low_r).
    rewrite low_shape,ReflexivityTemplate.reflexivity_type_add_face. reflexivity. }
  pose proof (relative_projected_level_instance_base_typed Sigma Gamma W X B p D d level iy checked typed iy_t) as base_y_t.
  change (derivable Sigma (j_tm Gamma base_y (ty_of (unary_post_result_hom B p lower)))) in base_y_t.
  rewrite low_shape,unary_post_result_type_snoc in base_y_t.
  assert (R_y : dependent_pair_over_at_point R iy = UnaryComparedFieldsCenter.family W X B p low_prefix low_l low_r base_y).
  { pose proof (relative_projected_level_instance_over W X B p level iy) as over_y.
    change (dependent_pair_over_at_point R iy = diagonal_compared_over (wk 1 B) (wk 1 p)
      (sub_hom (fun i => var (1+i)) lower) (wk 1 base_y) (var 0)) in over_y.
    rewrite over_y,low_shape.
    fold (ProjectedUnaryOverShape.H W X low_prefix low_l low_r).
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked e1t)) as C_y_ty.
    pose proof (reflexivity_context_extend _ _ _ C_y_ty) as frame.
    pose proof (weaken_projected_point Sigma Gamma [C[^ [iy]]] checked frame _
      (Logic.proj2 (term_presupposition _ _ _ _ checked base_y_t))) as result_ty.
    unfold ProjectedTelescopeWeakening.shift,ProjectedTelescopeWeakening.n in result_ty.
    cbn [length] in result_ty. rewrite <- ren_ty_as_sub in result_ty.
    exact (projected_unary_over_family_shape W X B p low_prefix low_l low_r base_y Sigma (C[^ [iy]] :: Gamma) result_ty). }
  assert (low_all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) low_prefix).
  { assert (all_lower : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces lower)).
    { unfold lower,RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom. cbn [with_face faces].
      apply Forall_map,Forall_app. split; [|repeat constructor].
      pose proof (relative_level_open_faces Sigma Gamma W X B p D d level typed) as old.
      eapply Forall_impl; [|exact old]. now intros [[k a] b]. }
    rewrite low_shape in all_lower. cbn [with_face faces] in all_lower.
    now apply Forall_app in all_lower as [all_prefix _]. }
  assert (C_x_shape : exists T s t, C[^ [ix]] = cell Eq 1 T s t).
  { unfold C,RelativeProjectedTowerSyntax.C. rewrite <- ty_of_substitution.
    change (exists T s t, ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level x) = cell Eq 1 T s t).
    destruct (relative_projected_level_lower_shape W X D d level x) as (p0 & z0 & w0 & ->).
    rewrite ReflexivityTemplate.reflexivity_type_add_face. eexists _,_,_. reflexivity. }
  assert (R_x_shape : forall s, exists T u v, R[^ [s;ix]] = cell Eq 1 T u v).
  { intros s. pose proof (relative_projected_level_instance_over_at W X B p level ix s) as over_x.
    change (R[^ [s;ix]] = diagonal_compared_over B p (RelativeProjectedTowerSyntax.lower_hom W X D d level x)
      (RelativeProjectedTowerSyntax.lower_base D d level x) s) in over_x. rewrite over_x.
    change (exists T u v, diagonal_compared_over B p (RelativeProjectedTowerSyntax.lower_hom W X D d level x)
      (RelativeProjectedTowerSyntax.lower_base D d level x) s = cell Eq 1 T u v).
    pose proof (relative_projected_level_instance_base_typed Sigma Gamma W X B p D d level ix checked typed ix_t)
      as x_base_t.
    change (derivable Sigma (j_tm Gamma (RelativeProjectedTowerSyntax.lower_base D d level x)
      (ty_of (unary_post_result_hom B p (RelativeProjectedTowerSyntax.lower_hom W X D d level x))))) in x_base_t.
    destruct (relative_projected_level_lower_shape W X D d level x) as (p1 & z1 & w1 & same).
    rewrite same in x_base_t |- *. unfold diagonal_compared_over.
    rewrite unary_post_result_type_snoc in x_base_t |- *.
    eexists _,_,_.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked x_base_t))). }
  assert (C_cells : C <> star).
  { unfold C,RelativeProjectedTowerSyntax.C,relative_open_hom. rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
  assert (R_cells : R <> star) by (unfold R,RelativeProjectedTowerSyntax.R,diagonal_compared_over,eqT; discriminate).
  assert (M_cap : derivable Sigma (j_tm Gamma
    (constant_result_composite_action_comparison 1 B0 A0 B0 L U l u L U F G
      (F[! [x]]) (F[! [y]]) native_candidate q observed)
    (eqT (cell Eq 1 (cell Eq 1 B0 L U)
      (M[! [F[! [x]]]]) (M[! [F[! [y]]]]))
      (square_result_congruence 1 (cell Eq 1 B0 L U) (cell Eq 1 B0 L U) M (F[! [x]]) (F[! [y]]) native_candidate)
      (square_result_congruence 1 (cell Eq 1 B0 L U) (cell Eq 1 B0 L U) M (F[! [x]]) (F[! [y]]) q)))).
  { unfold ConstantResultCompositeActionComparison.HG,ConstantResultCompositeActionComparison.both in composite.
    change (derivable Sigma (j_tm Gamma
      (constant_result_composite_action_comparison 1 B0 A0 B0 L U l u L U F G
        (F[! [x]]) (F[! [y]]) native_candidate q observed)
      (eqT (eqT (cell Eq 1 B0 L U) (M[! [F[! [x]]]]) (M[! [F[! [y]]]]))
        (square_result_congruence 1 (cell Eq 1 B0 L U) (cell Eq 1 B0 L U) M (F[! [x]]) (F[! [y]]) native_candidate)
        (square_result_congruence 1 (cell Eq 1 B0 L U) (cell Eq 1 B0 L U) M (F[! [x]]) (F[! [y]]) q)))) in composite.
    now rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ A_t) in composite. }
  pose proof (compose_open_terms_typed Sigma Gamma _ _ _ F G checked F_t G_t) as Mt.
  set (cap := constant_result_composite_action_comparison 1 B0 A0 B0 L U l u L U F G
    (F[! [x]]) (F[! [y]]) native_candidate q observed).
  fold cap in M_cap. rewrite !F_at in M_cap.
  rewrite <- !A_shape in Mt,M_cap,A_t.
  rewrite <- dependent_pair_over_at_point_type in r1t.
  assert (native_payload : ProjectedSuccessorReflection.payload W X B p low_prefix low_l low_r base_y B0 C R L U
    ix iy (first x) (over x) (first y) (over y) native_candidate (fst pair) (snd pair) Sigma Gamma).
  { unfold ProjectedSuccessorReflection.payload, ProjectedSuccessorReflection.e,ProjectedSuccessorReflection.r',
      ProjectedSuccessorReflection.moved,ProjectedSuccessorReflection.H,ProjectedSuccessorReflection.Cv.
    unfold relative_projected_successor_hom, relative_projected_successor_first in native_first,native_over.
    unfold relative_projected_successor_base, projected_successor_base, ProjectedSuccessorFields.moved in native_over.
    fold lower base_y ix iy A C R first over in native_first,native_over. rewrite A_shape,low_shape in native_first,native_over.
    unfold RelativeTruncationComparisonStep.relative_comparison_hom in native_first. rewrite !ReflexivityTemplate.reflexivity_type_add_face in native_first.
    exact (conj native_first native_over). }
  assert (exact_payload : ProjectedSuccessorReflection.payload W X B p low_prefix low_l low_r base_y B0 C R L U
    ix iy (first x) (over x) (first y) (over y) q e r Sigma Gamma).
  { unfold ProjectedSuccessorReflection.payload, ProjectedSuccessorReflection.e,ProjectedSuccessorReflection.r',
      ProjectedSuccessorReflection.moved,ProjectedSuccessorReflection.H,ProjectedSuccessorReflection.Cv.
    unfold J,base,relative_projected_successor_hom,relative_projected_successor_first in et,rt.
    unfold base,relative_projected_successor_base,projected_successor_base,ProjectedSuccessorFields.moved in rt.
    fold lower base_y ix iy A C R first over in et,rt. rewrite A_shape,low_shape in et,rt.
    unfold RelativeTruncationComparisonStep.relative_comparison_hom in et. rewrite !ReflexivityTemplate.reflexivity_type_add_face in et.
    exact (conj et rt). }
  pose proof (projected_successor_reflection_typed W X B p low_prefix low_l low_r base_y
    B0 C R L U M ix iy (first x) (over x) (first y) (over y) eta native_candidate q cap (fst pair) (snd pair) e r
    Sigma Gamma checked low_all Wt Xt Bt pt base_y_t
    ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact A_t)
    ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact Ct) ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact Rt) ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact Mt)
    ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact eta_t) ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact ix_t)
    ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact iy_t) ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact native_t) ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact qt)
    e0t r0t e1t r1t C_y R_y C_x_shape R_x_shape C_cells R_cells
    ltac:(cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path ProjectedSuccessorReflection.output]; rewrite <- A_shape; exact M_cap) native_payload exact_payload) as result.
  cbv beta delta [ProjectedSuccessorReflection.A ProjectedSuccessorReflection.path] in result.
  rewrite <- A_shape in result. fold Q in result.
  assert (candidate_shape : (relative_projected_successor_recover G unit)[! [q]] = candidate).
  { rewrite (recover_snoc prefix l u G unit H_snoc),retract_comparison_open_at. reflexivity. }
  cbv zeta. rewrite candidate_shape. split; [exact candidate_t|eexists; exact result].
Qed.
End Reflect.

Lemma relative_projected_successor_recover_substitution Sigma Gamma W X B p D d level x y rho G unit :
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  let moved := relative_projected_level_substitution level rho in
  sub (up_sub 1 rho) (relative_projected_successor_recover W X D d level x y G unit) =
  relative_projected_successor_recover (sub rho W) (sub rho X) (sub rho D) (sub rho d) moved
    (sub rho x) (sub rho y) (sub (up_sub 1 rho) G) (sub (up_sub 1 rho) unit).
Proof.
  intros typed moved.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) as H_shape.
  assert (based : base_of (relative_raw_hom level) <> None)
    by (rewrite H_shape at 1; discriminate).
  destruct (raw_snoc Sigma Gamma W X B p D d level typed) as (prefix & l & u & shape).
  set (K := Hom (Some ([W],X)) 1 prefix).
  assert (moved_shape : relative_raw_hom moved = with_face (sub_hom rho K) Eq (sub rho l) (sub rho u)).
  { unfold moved,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. change (relative_raw_hom level = with_face K Eq l u) in shape.
    now rewrite shape,NamedTermSubstitution.subst_hom_with_face. }
  set (moved_fs := map (fun '(k,z,w) => (k,sub rho z,sub rho w)) prefix).
  assert (moved_K : sub_hom rho K = Hom (Some ([sub rho W],sub rho X)) 1 moved_fs) by reflexivity.
  rewrite moved_K in moved_shape.
  rewrite (recover_snoc W X D d level x y prefix l u G unit shape).
  rewrite (recover_snoc (sub rho W) (sub rho X) (sub rho D) (sub rho d) moved
    (sub rho x) (sub rho y) moved_fs (sub rho l) (sub rho u) _ _ moved_shape).
  rewrite retract_comparison_open_substitution.
  unfold RelativeProjectedTowerReflect.F,RelativeProjectedTowerReflect.H.
  assert (moved_raw_shape : relative_raw_hom moved =
    Hom (Some ([sub rho W],sub rho X)) 1 (faces (relative_raw_hom moved)))
    by (rewrite moved_shape at 1 2; reflexivity).
  rewrite <- (relative_projected_open_native_body W X D d level H_shape).
  rewrite relative_projected_native_open_substitution by exact based.
  rewrite (relative_projected_open_native_body _ _ _ _ _ moved_raw_shape).
  assert (K_result : sub_hom rho (unary_post_result_hom D d K) =
    unary_post_result_hom (sub rho D) (sub rho d) (sub_hom rho K)).
  { destruct prefix.
    - unfold K,unary_post_result_hom,whisk_hom. cbn [base_of faces gap_of inputs left_ins right_ins length].
      reflexivity.
    - apply unary_post_result_hom_substitution; discriminate. }
  assert (K_post : forall t,
    sub rho (term (postc (Cel K t) D d)) =
    term (postc (Cel (sub_hom rho K) (sub rho t)) (sub rho D) (sub rho d))).
  { intro t. change (term (sub_cel rho (postc (Cel K t) D d)) =
      term (postc (Cel (sub_hom rho K) (sub rho t)) (sub rho D) (sub rho d))).
    now rewrite postc_substitution by discriminate. }
  rewrite <- !ty_of_substitution. fold K.
  rewrite K_result, !K_post, moved_K. reflexivity.
Qed.
