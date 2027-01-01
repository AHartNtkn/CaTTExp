(* Native pair formation in the raw equality-point frame. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields
  EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination NamedTermSubstitution PostcompositionSubstitution ProjectedComparisonPairAction
  ProjectedSuccessorOpen RelativeOnePairSubstitution RelativeProjectedTowerCenter RelativeProjectedTowerJudgments
  RelativeProjectedTowerStep RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax RelativeProjectedTowerWeakening
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution Substitution UnaryPostCongruence UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque postc.

Section Posted.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d x y q : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition S := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition E := [eq_point_type true 1 S x;S].
Local Definition id := refl (inverse_hom 1 S) x.
Local Definition native q := relative_projected_successor_native D d level x y q.
Local Definition native_id := relative_projected_successor_native D d level x x (reflT S x).
Local Definition center := RelativeProjectedTowerSyntax.native_center W X B p D d x level.
Local Definition lifted := RelativeProjectedTowerSyntax.native_frame level.
Local Definition comparison_hom := RelativeProjectedTowerSyntax.frame_hom W X B p D d x level.
Local Definition comparison_base := RelativeProjectedTowerSyntax.frame_base W X B p D d x level.
Local Definition comparison_over := diagonal_compared_over (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (sub_hom (fun i => var (1+i)) comparison_hom) (wk 1 comparison_base) (var 0).

Local Lemma raw_frame_cancel t h :
  relative_projected_level_substitution lifted (at_ [h;t]) = level.
Proof.
  unfold lifted,RelativeProjectedTowerSyntax.native_frame,RelativeProjectedTowerSyntax.shift2.
  exact (relative_projected_level_substitution_cancel level [h;t]).
Qed.

Local Lemma native_frame_at t h :
  base_of H <> None ->
  (RelativeProjectedTowerSyntax.frame_native D d x level)[! [h;t]] =
  relative_projected_successor_native D d level x t h.
Proof.
  intros based.
  unfold H in based.
  unfold RelativeProjectedTowerSyntax.frame_native,relative_projected_successor_native.
  fold lifted.
  change (sub (at_ [h;t]) (term ?post)) with (term (sub_cel (at_ [h;t]) post)).
  rewrite postc_substitution.
  - rewrite subst_hom_with_face, !(SourceSubstitution.subst_args_cancel_wk [h;t]).
    change (term (postc (Cel (with_face (relative_raw_hom (relative_projected_level_substitution lifted (at_ [h;t]))) Eq x t) h) D d) =
      term (postc (Cel (with_face H Eq x t) h) D d)).
    now rewrite raw_frame_cancel.
  - unfold lifted,RelativeProjectedTowerSyntax.native_frame,relative_projected_level_substitution,
      RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom].
    destruct (relative_raw_hom level) as [[domain|] gap fs]; [discriminate|contradiction].
Qed.

Local Lemma frame_at t h :
  base_of H <> None ->
  faces H <> [] ->
  sub_hom (at_ [h;t]) comparison_hom =
    relative_projected_successor_hom W X B p D d level x t (relative_projected_successor_native D d level x t h) /\
  sub (at_ [h;t]) comparison_base =
    relative_projected_successor_base W X B p D d level x t (relative_projected_successor_native D d level x t h).
Proof.
  intros based positive. unfold H in based,positive.
  assert (based' : base_of (relative_raw_hom lifted) <> None).
  { unfold lifted,RelativeProjectedTowerSyntax.native_frame,relative_projected_level_substitution,
      RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom].
    destruct (relative_raw_hom level) as [[domain|] gap fs]; [discriminate|contradiction]. }
  assert (positive' : faces (relative_raw_hom lifted) <> []).
  { unfold lifted,RelativeProjectedTowerSyntax.native_frame,relative_projected_level_substitution,
      RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom sub_hom faces].
    intro empty. apply positive. now apply map_eq_nil in empty. }
  unfold comparison_hom,comparison_base,RelativeProjectedTowerSyntax.frame_hom,RelativeProjectedTowerSyntax.frame_base.
  fold lifted.
  destruct (relative_projected_successor_fields_substitution (at_ [h;t]) (wk 2 W) (wk 2 X)
    (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted (wk 2 x) (var 1) (RelativeProjectedTowerSyntax.frame_native D d x level) based' positive') as [Ct bt].
  unfold RelativeProjectedTowerSubstitution.changed in Ct,bt.
  rewrite raw_frame_cancel, native_frame_at, !(SourceSubstitution.subst_args_cancel_wk [h;t]) in Ct,bt by exact based.
  exact (conj Ct bt).
Qed.
Local Lemma frame_over_at t h e :
  base_of H <> None ->
  faces H <> [] ->
  comparison_over[^ [e;h;t]] =
  diagonal_compared_over B p
    (relative_projected_successor_hom W X B p D d level x t (relative_projected_successor_native D d level x t h))
    (relative_projected_successor_base W X B p D d level x t (relative_projected_successor_native D d level x t h)) e.
Proof.
  intros based positive. unfold H in based,positive.
  unfold comparison_over. rewrite diagonal_compared_over_substitution.
  - rewrite wk_add, wk_add.
    rewrite !(SourceSubstitution.subst_args_cancel_wk [e;h;t]).
    assert (drop : forall v, sub (at_ [e;h;t]) (wk 1 v) = sub (at_ [h;t]) v).
    { intro v. rewrite wk_as_sub. apply sub_tm_comp. intros [|[|i]]; [reflexivity|reflexivity|].
      change (sub (at_ [e;h;t]) (var (3+i)) = at_ [h;t] (2+i)). destruct i; reflexivity. }
    rewrite drop.
    rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ (at_ [h;t])).
    + destruct (frame_at t h based positive) as [same_hom same_base].
      now rewrite same_hom,same_base.
    + intro i. exact (drop (var i)).
  - unfold comparison_hom, RelativeProjectedTowerSyntax.frame_hom,relative_projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom,RelativeProjectedTowerSyntax.lower_hom,relative_open_hom.
    discriminate.
  - unfold comparison_hom, RelativeProjectedTowerSyntax.frame_hom,relative_projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    cbn [sub_hom with_face faces]. intro empty. apply map_eq_nil in empty. apply app_eq_nil in empty.
    destruct empty as [_ impossible]. discriminate.
Qed.

Theorem relative_projected_posted_pair_typed :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x S) ->
  derivable Sigma (j_tm Gamma y S) ->
  derivable Sigma (j_tm Gamma q (cell Eq 1 S x y)) ->
  let pair := relative_projected_posted_pair W X B p D d x y level q in
  derivable Sigma (j_tm Gamma (fst pair) (ty_of (relative_projected_successor_hom W X B p D d level x y (native q)))) /\
  derivable Sigma (j_tm Gamma (snd pair) (diagonal_compared_over B p
    (relative_projected_successor_hom W X B p D d level x y (native q))
    (relative_projected_successor_base W X B p D d level x y (native q)) (fst pair))).
Proof.
  intros checked typed Wt Xt Bt pt Dt dt xt yt qt pair.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape. fold H in H_shape.
  pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive. fold H in positive.
  pose proof (relative_level_raw_formed Sigma Gamma W X B p D d level typed) as St. fold H S in St.
  assert (based : base_of H <> None) by (rewrite H_shape at 1; discriminate).
  assert (S_shape : exists T a b, S = cell Eq 1 T a b).
  { pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all. fold H in all.
    unfold S. rewrite H_shape. destruct (faces H) as [|[[k a] b] prefix] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ tail]. inversion tail as [|? ? same _]. cbn in same. subst k.
    change (exists T u v, ty_of (with_face (Hom (Some ([W],X)) 1 prefix) Eq a b) = cell Eq 1 T u v).
    rewrite ReflexivityTemplate.reflexivity_type_add_face. eexists _,_,_. reflexivity. }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 S))).
  { destruct S_shape as (T & a & b & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  destruct (equality_point_argument_action Sigma Gamma true 1 S x y q checked St xt gap yt qt) as [E_t _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in E_t.
  pose proof (relative_projected_level_weaken Sigma Gamma E W X B p D d level checked E_t typed) as lifted_t.
  change (relative_projected_level_typed Sigma (E ++ Gamma)
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted) in lifted_t.
  pose proof (fun t T checked_t => weaken_typed_term_aligned Sigma Gamma E t T checked E_t checked_t) as weak.
  pose proof (TypedRenaming.variable_derivable Sigma (E ++ Gamma) 1 S E_t eq_refl) as yy.
  pose proof (TypedRenaming.variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 S x) E_t eq_refl) as qq.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 S))) in yy.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 S)) (wk 1 (wk 1 x)) (var 1)))) in qq.
  rewrite wk_ty_plus,wk_add in qq.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 S) (wk 2 x) (var 1)))) in qq.
  assert (S_shift : wk_ty 2 S = ty_of (relative_raw_hom lifted)).
  { unfold S,wk_ty,lifted,RelativeProjectedTowerSyntax.native_frame,RelativeProjectedTowerSyntax.shift2.
    now rewrite ren_ty_as_sub, <- ty_of_substitution. }
  rewrite S_shift in yy,qq.
  pose proof (weak _ _ xt) as xx.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 x) (wk_ty 2 S))) in xx. rewrite S_shift in xx.
  pose proof (relative_level_raw_shape Sigma (E ++ Gamma) (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted lifted_t)
    as lifted_shape.
  pose proof (relative_level_raw_faces Sigma (E ++ Gamma) (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted lifted_t)
    as lifted_all.
  pose proof (relative_level_raw_nonempty Sigma (E ++ Gamma) (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted lifted_t)
    as lifted_positive.
  assert (native_frame_t : derivable Sigma (j_tm (E ++ Gamma) (RelativeProjectedTowerSyntax.frame_native D d x level)
    (cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 2 D) (wk 2 d) lifted)
      (RelativeProjectedTowerSyntax.native (wk 2 D) (wk 2 d) lifted (wk 2 x))
      (RelativeProjectedTowerSyntax.native (wk 2 D) (wk 2 d) lifted (var 1))))).
  { unfold RelativeProjectedTowerSyntax.frame_native,relative_projected_successor_native,
      RelativeProjectedTowerSyntax.native,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold lifted.
    rewrite lifted_shape at 1 2 3 4. rewrite lifted_shape in xx,yy,qq.
    exact (UnaryPostCongruence.native_typed (wk 2 W) (wk 2 X) (wk 2 D) (wk 2 d)
      (faces (relative_raw_hom lifted)) (wk 2 x) Sigma (E ++ Gamma)
      checked lifted_all lifted_positive (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Dt) (weak _ _ dt)
      (var 1) (var 0) qq). }
  destruct (relative_projected_successor_point_typed Sigma (E ++ Gamma) (wk 2 W) (wk 2 X)
    (wk 2 B) (wk 2 p) (wk 2 D) (wk 2 d) lifted (wk 2 x) (var 1) (RelativeProjectedTowerSyntax.frame_native D d x level) checked lifted_t
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Dt) (weak _ _ dt) xx yy native_frame_t) as [C_type base_type].
  change (derivable Sigma (j_ty (E ++ Gamma) (ty_of comparison_hom))) in C_type.
  change (derivable Sigma (j_tm (E ++ Gamma) comparison_base
    (ty_of (unary_post_result_hom (wk 2 B) (wk 2 p) comparison_hom)))) in base_type.
  destruct (relative_projected_native_center_typed Sigma Gamma W X B p D d x level
    checked typed Wt Xt Bt pt Dt dt xt) as [f_center r_center].
  change (derivable Sigma (j_tm Gamma (fst center)
    ((ty_of (relative_projected_successor_open_hom W X B p D d x x level))[^ [native_id]]))) in f_center.
  change (derivable Sigma (j_tm Gamma (snd center)
    ((RelativeProjectedTowerSyntax.R2 W X B p D d x level)[^ [fst center;native_id]]))) in r_center.
  assert (id_shape : reflT S x = id).
  { unfold id. destruct S_shape as (T & u & v & same). rewrite same.
    unfold reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces]. now destruct (faces (view T)). }
  pose proof (frame_at x id based positive) as [id_hom id_base].
  assert (first_at : (ty_of comparison_hom)[^ [id;x]] =
    ty_of (relative_projected_successor_hom W X B p D d level x x native_id)).
  { unfold native_id. now rewrite <- ty_of_substitution, id_hom,id_shape. }
  assert (over_at : comparison_over[^ [fst center;id;x]] =
    diagonal_compared_over B p (relative_projected_successor_hom W X B p D d level x x native_id)
      (relative_projected_successor_base W X B p D d level x x native_id) (fst center)).
  { unfold native_id. rewrite frame_over_at by assumption. now rewrite id_shape. }
  pose proof (relative_projected_successor_open_at W X B p D d x x level native_id based positive) as [fst_at snd_at].
  unfold RelativeProjectedTowerSyntax.C2 in f_center.
  rewrite <- ty_of_substitution,fst_at, <- first_at in f_center.
  unfold RelativeProjectedTowerSyntax.R2,RelativeProjectedTowerSyntax.shift1 in r_center.
  rewrite relative_projected_successor_over_at, <- over_at in r_center by assumption.
  (* Apply the one generic equality-point eliminator for both fields. *)
  assert (comparison_shape : comparison_hom =
    Hom (Some ([wk 2 W],wk 2 X)) 1 (faces comparison_hom)).
  { unfold comparison_hom,RelativeProjectedTowerSyntax.frame_hom.
    unfold relative_projected_successor_hom,RelativeTruncationComparisonStep.relative_comparison_hom.
    destruct (relative_projected_level_lower_shape (wk 2 W) (wk 2 X) (wk 2 D) (wk 2 d) lifted (var 1))
      as (prefix & l & r & same). unfold lifted in same. now rewrite same. }
  assert (all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces comparison_hom)).
  { unfold comparison_hom,RelativeProjectedTowerSyntax.frame_hom,relative_projected_successor_hom,RelativeTruncationComparisonStep.relative_comparison_hom.
    cbn [with_face faces]. apply Forall_app. split; [|repeat constructor].
    unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,sub_hom. cbn [with_face faces].
    apply Forall_map,Forall_app. split; [|repeat constructor].
    apply Forall_map.
    eapply Forall_impl; [|exact (relative_level_open_faces Sigma Gamma W X B p D d level typed)].
    now intros [[kind u] v]. }
  assert (nonempty : faces comparison_hom <> []).
  { unfold comparison_hom,RelativeProjectedTowerSyntax.frame_hom,relative_projected_successor_hom,RelativeTruncationComparisonStep.relative_comparison_hom.
    cbn [with_face faces]. intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate. }
  rewrite comparison_shape in C_type,base_type.
  assert (seed_first : derivable Sigma (j_tm Gamma (fst center)
    ((ty_of (Hom (Some ([wk 2 W],wk 2 X)) 1 (faces comparison_hom)))[^ eq_point_data 1 S x]))).
  { rewrite <- comparison_shape. exact f_center. }
  assert (seed_over : derivable Sigma (j_tm Gamma (snd center)
    ((ProjectedComparisonPairAction.R (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (faces comparison_hom) comparison_base)
      [^ fst center :: eq_point_data 1 S x]))).
  { unfold ProjectedComparisonPairAction.R,ProjectedComparisonPairAction.H. rewrite <- comparison_shape. exact r_center. }
  pose proof (projected_comparison_pair_action_typed true S x (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces comparison_hom) comparison_base (fst center) (snd center) Sigma Gamma y q checked nonempty all St xt gap yt qt
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Bt) (weak _ _ pt) C_type base_type seed_first seed_over) as result.
  destruct pair as [f s] eqn:choice.
  unfold pair,relative_projected_posted_pair,RelativeProjectedTowerSyntax.pair_at_native in choice.
  unfold RelativeProjectedTowerSyntax.S,RelativeProjectedTowerSyntax.H in choice. fold H S comparison_hom comparison_base center in choice.
  cbv zeta in result.
  rewrite choice in result.
  unfold ProjectedComparisonPairAction.C,ProjectedComparisonPairAction.R,ProjectedComparisonPairAction.H in result.
  rewrite <- comparison_shape in result.
  fold comparison_over in result.
  destruct (frame_at y q based positive) as [same_hom same_base].
  rewrite <- ty_of_substitution,same_hom,frame_over_at in result by assumption.
  exact result.
Qed.
End Posted.
