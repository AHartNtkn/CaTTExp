(* Canonical center of the next level at the native reflexive path. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DependentPairEvaluation DependentPointPair DiagonalComparedFields
  EqualityPathTransport NamedTermSubstitution Presupposition ProjectedComparisonEvaluation ProjectedNativePairCenter ProjectedPairReflexiveCenter ProjectedTelescopeWeakening
  ProjectedUnaryOverShape RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedTowerOpen
  RelativeProjectedTowerStep RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax RelativeTruncationComparisonStep
  RenamingInduction RenamingSyntax ResultTypeFormation SourceSubstitution UnaryComparedFieldsCenter UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Lemma relative_projected_successor_over_at W X B p D d x y level q e :
  base_of (relative_raw_hom level) <> None ->
  faces (relative_raw_hom level) <> [] ->
  let H := relative_projected_successor_open_hom W X B p D d x y level in
  let base := relative_projected_successor_open_base W X B p D d x y level in
  (diagonal_compared_over (wk 2 B) (wk 2 p)
    (sub_hom (fun i => var (1+i)) H) (wk 1 base) (var 0))[^ [e;q]] =
  diagonal_compared_over B p
    (relative_projected_successor_hom W X B p D d level x y q)
    (relative_projected_successor_base W X B p D d level x y q) e.
Proof.
  intros based positive H base.
  set (next := relative_projected_successor_level W X B p D d x y level).
  assert (open_shape : relative_open_hom W X next = H).
  { unfold H,next. symmetry. apply relative_projected_successor_open_shape. }
  assert (over_shape : diagonal_compared_over (wk 2 B) (wk 2 p)
    (sub_hom (fun i => var (1+i)) H) (wk 1 base) (var 0) =
    RelativeProjectedTowerSyntax.R W X B p next).
  { unfold RelativeProjectedTowerSyntax.R. now rewrite open_shape. }
  rewrite over_shape.
  pose proof (relative_projected_level_instance_over_at W X B p next q e) as at_q.
  change ((RelativeProjectedTowerSyntax.R W X B p next)[^ [e;q]] =
    diagonal_compared_over B p (sub_hom (at_ [q]) (relative_open_hom W X next))
      ((relative_open_base next)[! [q]]) e) in at_q.
  rewrite at_q,open_shape.
  destruct (relative_projected_successor_open_at W X B p D d x y level q based positive) as [first_at over_at].
  unfold H,next,relative_projected_successor_level. cbn [relative_open_base].
  now rewrite first_at,over_at.
Qed.

Section Center.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d x : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition S := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition C := RelativeProjectedTowerSyntax.C W X level.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition z := RelativeProjectedTowerSyntax.native D d level x.
Local Definition first := RelativeProjectedTowerSyntax.first level x.
Local Definition over := RelativeProjectedTowerSyntax.over level x.
Local Definition id := refl (inverse_hom 1 A) z.
Local Definition Q := cell Eq 1 A z z.
Local Definition center := RelativeProjectedTowerSyntax.center W X B p D d x level.
Local Definition next := relative_projected_successor_level W X B p D d x x level.
Local Definition C2 := RelativeProjectedTowerSyntax.C2 W X B p D d x level.
Local Definition R2 := RelativeProjectedTowerSyntax.R2 W X B p D d x level.
Local Definition native_id := RelativeProjectedTowerSyntax.relative_projected_successor_native D d level x x (reflT S x).
Local Definition at_native := RelativeProjectedTowerSyntax.native_center W X B p D d x level.

Theorem relative_projected_native_center_typed :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x S) ->
  derivable Sigma (j_tm Gamma (fst at_native) (C2[^ [native_id]])) /\
  derivable Sigma (j_tm Gamma (snd at_native) (R2[^ [fst at_native;native_id]])).
Proof.
  intros checked typed Wt Xt Bt pt Dt dt xt.
  pose proof (relative_level_posted_formed Sigma Gamma W X B p D d level typed) as At.
  pose proof (relative_level_open_formed Sigma Gamma W X B p D d level typed) as Ct.
  pose proof (relative_level_open_over_formed Sigma Gamma W X B p D d level typed) as Rt.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape.
  pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all_raw.
  pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive.
  assert (based : base_of H <> None).
  { unfold H. rewrite H_shape at 1. discriminate. }
  pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level x checked typed Wt Xt Dt dt xt) as zt.
  change (derivable Sigma (j_ty Gamma A)) in At.
  change (derivable Sigma (j_ty (A :: Gamma) C)) in Ct.
  change (derivable Sigma (j_ty (C :: A :: Gamma) R)) in Rt.
  change (derivable Sigma (j_tm Gamma z A)) in zt.
  fold H in H_shape,all_raw,positive.
  assert (A_shape : exists T u v, A = cell Eq 1 T u v).
  { unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite H_shape.
    destruct (faces H) as [|[[k u] v] prefix] using rev_ind; [contradiction|].
    apply Forall_app in all_raw as [_ tail]. inversion tail as [|? ? same _]. cbn in same. subst k.
    change (exists T l r, ty_of (unary_post_result_hom D d (with_face (Hom (Some ([W],X)) 1 prefix) Eq u v))
      = cell Eq 1 T l r).
    rewrite unary_post_result_type_snoc. eexists _,_,_. reflexivity. }
  assert (A_eq : forall u v, eqT A u v = cell Eq 1 A u v).
  { destruct A_shape as (T & u & v & same). rewrite same in At |- *.
    intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { destruct A_shape as (T & u & v & ->).
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (id_t : derivable Sigma (j_tm Gamma id Q)).
  { unfold id,Q. apply (ContractionReflexivity.refl_at_typed Sigma Gamma 1 A z z). apply reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ A_gap). }
  destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level x checked typed xt) as [ft ot].
  change (derivable Sigma (j_tm Gamma first (C[^ [z]]))) in ft.
  change (derivable Sigma (j_tm Gamma over (R[^ [first;z]]))) in ot.
  pose proof (relative_projected_level_instance_base_typed Sigma Gamma W X B p D d level z checked typed zt) as base_t.
  set (prefix := RelativeProjectedTowerSyntax.center_faces D d x level).
  set (l := sub (at_ [z]) (relative_open_source level)).
  set (r := sub (at_ [z]) (relative_open_target level)).
  set (J := with_face (Hom (Some ([W],X)) 1 prefix) Eq l r).
  assert (J_shape : RelativeProjectedTowerSyntax.lower_hom W X D d level x = J).
  { unfold RelativeProjectedTowerSyntax.lower_hom,relative_open_hom,J,prefix,RelativeProjectedTowerSyntax.center_faces.
    rewrite subst_hom_with_face. unfold sub_hom. cbn [base_of gap_of faces option_map sub_args map].
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [z]). }
  pose proof (relative_projected_level_instance_first W X level z) as C_at.
  change (C[^ [z]] = ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level x)) in C_at.
  rewrite J_shape in C_at. unfold J in C_at. rewrite ReflexivityTemplate.reflexivity_type_add_face in C_at.
  pose proof (relative_projected_level_instance_over W X B p level z) as R_at.
  change (dependent_pair_over_at_point R z = diagonal_compared_over (wk 1 B) (wk 1 p)
    (sub_hom (fun i => var (1+i)) (RelativeProjectedTowerSyntax.lower_hom W X D d level x))
    (wk 1 (RelativeProjectedTowerSyntax.lower_base D d level x)) (var 0)) in R_at.
  rewrite J_shape in R_at.
  change (derivable Sigma (j_tm Gamma (RelativeProjectedTowerSyntax.lower_base D d level x)
    (ty_of (unary_post_result_hom B p (RelativeProjectedTowerSyntax.lower_hom W X D d level x))))) in base_t.
  rewrite J_shape in base_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ft)) as C_z_t.
  pose proof (reflexivity_context_extend _ _ _ C_z_t) as C_z_frame.
  pose proof (weaken_projected_point Sigma Gamma [C[^ [z]]] checked C_z_frame _
    (Logic.proj2 (term_presupposition _ _ _ _ checked base_t))) as result_shifted.
  unfold ProjectedTelescopeWeakening.shift,ProjectedTelescopeWeakening.n in result_shifted.
  cbn [length] in result_shifted. rewrite <- ren_ty_as_sub in result_shifted.
  change (derivable Sigma (j_ty (C[^ [z]] :: Gamma)
    (wk_ty 1 (ty_of (unary_post_result_hom B p J))))) in result_shifted.
  unfold J in result_shifted,R_at. rewrite unary_post_result_type_snoc in result_shifted.
  fold (ProjectedUnaryOverShape.H W X prefix l r) in R_at.
  rewrite (projected_unary_over_family_shape W X B p prefix l r _ Sigma (C[^ [z]] :: Gamma) result_shifted) in R_at.
  assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [z]])))).
  { rewrite C_at. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_eq : forall u v, eqT (C[^ [z]]) u v = cell Eq 1 (C[^ [z]]) u v).
  { intros. rewrite C_at in C_z_t |- *. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ C_z_t). }
  assert (C_cells : C <> star).
  { unfold C,RelativeProjectedTowerSyntax.C,relative_open_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
  assert (R_cells : R <> star) by (unfold R,RelativeProjectedTowerSyntax.R,diagonal_compared_over,eqT; discriminate).
  destruct (dependent_point_pair_typed 1 A C R z first over Sigma Gamma z id checked At Ct Rt zt ft ot zt id_t
    A_gap C_gap C_eq C_cells R_cells) as [e_moved r_moved].
  assert (all_prefix : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) prefix).
  { unfold prefix,RelativeProjectedTowerSyntax.center_faces. apply Forall_map.
    eapply Forall_impl; [|exact (relative_level_open_faces Sigma Gamma W X B p D d level typed)].
    now intros [[k u] v]. }
  unfold J in base_t. rewrite unary_post_result_type_snoc in base_t.
  destruct (projected_pair_reflexive_center_typed W X B p prefix l r (RelativeProjectedTowerSyntax.lower_base D d level x)
    A C R z first over Sigma Gamma checked all_prefix Wt Xt Bt pt base_t C_at R_at
    ltac:(intro t; rewrite <- dependent_pair_over_at_point_type,R_at; apply ProjectedComparisonEvaluation.family_at)
    ft ot e_moved r_moved) as [f_center r_center].
  fold center in f_center,r_center.
  destruct (relative_projected_successor_open_typed Sigma Gamma W X B p D d x x level
    checked typed Wt Xt Bt pt Dt dt xt xt) as [_ [C2_t [_ R2_t]]].
  unfold RelativeProjectedTowerSyntax.R in R2_t.
  rewrite <- relative_projected_successor_open_shape in C2_t,R2_t.
  change (derivable Sigma (j_ty (Q :: Gamma) C2)) in C2_t.
  change (derivable Sigma (j_ty (C2 :: Q :: Gamma) R2)) in R2_t.
  destruct (relative_projected_successor_open_at W X B p D d x x level id based positive) as [first_at over_at].
  (* The two center types are the exact fibres of C2 and R2 at id. *)
  set (moved := dependent_point_pair 1 A C R z first over z id).
  set (Jc := relative_comparison_hom J (fst moved) first).
  set (Pc := relative_comparison_base B p J (RelativeProjectedTowerSyntax.lower_base D d level x)
    (fst moved) first (snd moved) over).
  change (derivable Sigma (j_tm Gamma (fst center) (ty_of Jc))) in f_center.
  change (derivable Sigma (j_tm Gamma (snd center)
    (diagonal_compared_over B p Jc Pc (fst center)))) in r_center.
  unfold Jc,Pc in f_center,r_center.
  rewrite <- J_shape in f_center,r_center.
  change (derivable Sigma (j_tm Gamma (fst center) (ty_of (relative_projected_successor_hom W X B p D d level x x id)))) in f_center.
  change (derivable Sigma (j_tm Gamma (snd center) (diagonal_compared_over B p
    (relative_projected_successor_hom W X B p D d level x x id)
    (relative_projected_successor_base W X B p D d level x x id) (fst center)))) in r_center.
  assert (C2_at : C2[^ [id]] = ty_of (relative_projected_successor_hom W X B p D d level x x id)).
  { unfold C2,RelativeProjectedTowerSyntax.C2. now rewrite <- ty_of_substitution,first_at. }
  assert (R2_at : R2[^ [fst center;id]] =
    diagonal_compared_over B p (relative_projected_successor_hom W X B p D d level x x id)
      (relative_projected_successor_base W X B p D d level x x id) (fst center)).
  { unfold R2,RelativeProjectedTowerSyntax.R2,RelativeProjectedTowerSyntax.shift1.
    now apply relative_projected_successor_over_at. }
  rewrite <- C2_at in f_center. rewrite <- R2_at in r_center.
  assert (C2_cells : C2 <> star).
  { unfold C2,RelativeProjectedTowerSyntax.C2. rewrite relative_projected_successor_open_shape.
    unfold relative_open_hom. rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
  assert (R2_cells : R2 <> star) by (unfold R2,RelativeProjectedTowerSyntax.R2,diagonal_compared_over,eqT; discriminate).
  assert (C2_gap : derivable Sigma (j_side (s_gap Eq 1 (C2[^ [id]])))).
  { rewrite C2_at. unfold relative_projected_successor_hom,relative_comparison_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C2_eq : forall u v, eqT (C2[^ [id]]) u v = cell Eq 1 (C2[^ [id]]) u v).
  { intros. rewrite C2_at in f_center |- *. unfold relative_projected_successor_hom,relative_comparison_hom in f_center |- *.
    rewrite !ReflexivityTemplate.reflexivity_type_add_face in f_center |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked f_center))). }
  assert (id_shape : reflT A z = id).
  { unfold id. destruct A_shape as (T & u & v & same). rewrite same.
    unfold reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces].
    now destruct (faces (view T)). }
  assert (native_id_same : ProjectedNativePairCenter.native W X D d (faces H) x = native_id).
  { unfold ProjectedNativePairCenter.native,ProjectedNativePairCenter.raw,ProjectedNativePairCenter.H,
      native_id,relative_projected_successor_native,S,RelativeProjectedTowerSyntax.H.
    fold H. now rewrite <- H_shape. }
  rewrite <- native_id_same.
  unfold at_native,RelativeProjectedTowerSyntax.native_center.
  apply (projected_native_pair_center_typed W X D d (faces H) x C2 R2 (fst center) (snd center)
    Sigma Gamma checked all_raw positive Wt Xt Dt dt); try assumption.
  - unfold ProjectedNativePairCenter.raw,ProjectedNativePairCenter.H. rewrite <- H_shape. exact xt.
  - unfold ProjectedNativePairCenter.A,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. exact C2_t.
  - unfold ProjectedNativePairCenter.A,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. exact R2_t.
  - unfold ProjectedNativePairCenter.id,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. change (derivable Sigma (j_tm Gamma (fst center) (C2[^ [reflT A z]]))).
    now rewrite id_shape.
  - unfold ProjectedNativePairCenter.id,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. change (derivable Sigma (j_tm Gamma (snd center) (R2[^ [fst center;reflT A z]]))).
    now rewrite id_shape.
  - unfold ProjectedNativePairCenter.id,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. change (derivable Sigma (j_side (s_gap Eq 1 (C2[^ [reflT A z]])))).
    now rewrite id_shape.
  - unfold ProjectedNativePairCenter.id,ProjectedNativePairCenter.posted,ProjectedNativePairCenter.image,
      ProjectedNativePairCenter.H. rewrite <- H_shape. change (forall u v, eqT (C2[^ [reflT A z]]) u v = cell Eq 1 (C2[^ [reflT A z]]) u v).
    now rewrite id_shape.
Qed.
End Center.
