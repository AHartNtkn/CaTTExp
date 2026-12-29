(* The formed context and arguments of the coherence used by [cmp_]. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompositeScope CompositeTemplate CompositionSubstitution
  ConeSubstitution ContractionReflexivityTyping NamedScope NamedTermSubstitution
  ReflexivityTemplate RenamingSyntax SubstitutionJudgment TypedRenaming WhiskScope.
Import ListNotations.

Local Definition composite_face_kind H m := fst (fst (nth m (faces H) dface)).

Lemma composite_typed_face Σ Γ H m :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of (upto m H))) /\
  derivable Σ (j_tm Γ (src H m) (ty_of (upto m H))) /\
  derivable Σ (j_tm Γ (tgt H m) (ty_of (upto m H))) /\
  side_holds (s_gap (composite_face_kind H m) (gap_of H) (ty_of (upto m H))).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - unfold dim. cbn [faces length]. lia.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_type_add_face. intros inside formed.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (prefix & src_typed & tgt_typed & gap).
    unfold dim in inside. cbn [with_face faces] in inside. rewrite length_app in inside.
    destruct (Nat.lt_ge_cases m (length fs)) as [before|last].
    + specialize (IH before prefix).
      unfold upto, src, tgt, composite_face_kind in *. cbn [with_face faces base_of gap_of].
      rewrite firstn_app, app_nth1 by exact before.
      replace (m - length fs) with 0 by lia. now rewrite app_nil_r.
    + replace m with (length fs) by (cbn [length] in inside; lia).
      unfold upto, src, tgt, composite_face_kind. cbn [with_face faces base_of gap_of].
      rewrite firstn_app, firstn_all, Nat.sub_diag, app_nth2 by lia.
      rewrite app_nil_r, Nat.sub_diag. exact (conj prefix (conj src_typed (conj tgt_typed gap))).
Qed.

Local Definition composite_lower_hom n H := sub_hom (fun i => var (n - 1 - i)) H.

Local Lemma composite_lower_ty n H :
  ty_of (composite_lower_hom n H) = lower_ty n (ty_of H).
Proof. unfold composite_lower_hom, lower_ty. now rewrite ty_of_substitution, ren_ty_as_sub. Qed.

Local Lemma composite_lower_prefix n H m :
  ty_of (upto m (composite_lower_hom n H)) = lower_ty n (ty_of (upto m H)).
Proof. unfold composite_lower_hom at 1. rewrite <- subst_hom_upto. apply composite_lower_ty. Qed.

Local Lemma composite_view_hom H : set_gap (gap_of H) (view (ty_of H)) = H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - now destruct base as [[Xs Z]|].
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u) in *.
    rewrite reflexivity_type_add_face. cbn [view with_face gap_of].
    now destruct (view (ty_of (Hom base g fs))) as [base' g' fs']; injection IH as <- <-.
Qed.

Local Lemma composite_shape_args_length H : length (shape_args H) = shape_size H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; unfold shape_args, shape_size, dim, face_args; cbn [base_of faces flat_map];
      repeat rewrite length_app; cbn [app length]; lia.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    now rewrite reflexivity_shape_args_add_face, length_app, reflexivity_generic_size_add_face, IH.
Qed.

Local Definition composite_instance s i := at_ (rev s) (length s - 1 - i).

Local Lemma composite_lower_instance s A :
  (lower_ty (length s) A)[^ rev s] = sub_ty (composite_instance s) A.
Proof.
  unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity.
Qed.

Local Lemma composite_generic_instance Σ Γ H tail :
  derivable Σ (j_ty Γ (ty_of H)) ->
  sub_hom (composite_instance (shape_args H ++ tail)) (generic 0 H) = H.
Proof.
  intros formed.
  assert (same_ty : ty_of (sub_hom (composite_instance (shape_args H ++ tail)) (generic 0 H)) = ty_of H).
  { rewrite ty_of_substitution, <- composite_lower_instance, length_app, composite_shape_args_length.
    rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
    rewrite rev_app_distr.
    replace (length tail) with (length (rev tail)) by apply length_rev.
    rewrite reflexivity_substitute_outer.
    exact (Logic.proj2 (reflexivity_shape_arguments Σ Γ H formed)). }
  pose proof (composite_view_hom (sub_hom (composite_instance (shape_args H ++ tail)) (generic 0 H))) as hom.
  change (gap_of (sub_hom (composite_instance (shape_args H ++ tail)) (generic 0 H))) with (gap_of H) in hom.
  now rewrite same_ty, composite_view_hom in hom.
Qed.

Local Lemma composite_generic_kind Σ Γ H m :
  derivable Σ (j_ty Γ (ty_of H)) -> composite_face_kind (generic 0 H) m = composite_face_kind H m.
Proof.
  intros formed. unfold composite_face_kind.
  rewrite <- (composite_generic_instance Σ Γ H [] formed) at 2.
  symmetry. apply subst_face_kind.
Qed.

Local Lemma composite_lower_selected n H m :
  m < dim H ->
  src (composite_lower_hom n H) m = lower n (src H m) /\
  tgt (composite_lower_hom n H) m = lower n (tgt H m).
Proof.
  intros inside. unfold composite_lower_hom, lower. rewrite !ren_tm_as_sub.
  split.
  - now apply CompositionSubstitution.subst_face_source.
  - now apply subst_face_target.
Qed.

Theorem composite_template_context_formed Σ Γ after m H :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ctx (composite_template_context after m H)).
Proof.
  intros inside formed.
  rewrite composite_template_context_cons.
  set (G := generic 0 H).
  set (o := shape_size H).
  set (D := reflexivity_shape_context H).
  set (A := reflexivity_shape_type H).
  set (B := lower_ty (S o) (ty_of (upto m G))).
  set (L := ty_of (upto m G)).
  assert (scoped_G : scoped_hom o G) by apply generic_hom_scope.
  assert (scoped_L : scoped_ty o L) by (apply ty_of_scope, scoped_upto; exact scoped_G).
  assert (in_G : m < dim G) by (unfold G; now rewrite generic_dimension).
  destruct (reflexivity_shape_formed Σ Γ H formed) as [shape weakened].
  fold A D in weakened.
  pose proof (weakened [] shape) as A_formed. cbn [app length] in A_formed.
  change (derivable Σ (j_ty D (ren_ty (fun i => i) A))) in A_formed.
  rewrite ren_ty_id in A_formed.
  pose proof (reflexivity_context_extend Σ D A A_formed) as first_context.
  assert (full : forall n P, length P = n ->
    derivable Σ (j_ctx (P ++ D)) ->
    derivable Σ (j_ty (P ++ D) (ty_of (composite_lower_hom (o+n) G)))).
  { intros n P len context.
    rewrite composite_lower_ty, reflexivity_lower_ambient by now apply ty_of_scope.
    unfold A, reflexivity_shape_type in weakened. rewrite <- len. exact (weakened P context). }
  pose proof (full 1 [A] eq_refl first_context) as full_one.
  assert (in_one : m < dim (composite_lower_hom (o + 1) G)) by (unfold composite_lower_hom; now rewrite subst_hom_dim).
  destruct (composite_typed_face Σ _ _ m in_one full_one) as [B_formed _].
  rewrite composite_lower_prefix in B_formed.
  replace (o + 1) with (S o) in B_formed by lia. fold L B in B_formed.
  pose proof (reflexivity_context_extend Σ (A :: D) B B_formed) as second_context.
  pose proof (full 2 [B; A] eq_refl second_context) as full_two.
  assert (in_two : m < dim (composite_lower_hom (o + 2) G)) by (unfold composite_lower_hom; now rewrite subst_hom_dim).
  destruct (composite_typed_face Σ _ _ m in_two full_two) as (L_formed & source & target & gap).
  destruct (composite_lower_selected (o + 2) G m in_G) as [lower_source lower_target].
  rewrite composite_lower_prefix in L_formed, source, target, gap.
  rewrite lower_source in source. rewrite lower_target in target.
  change (gap_of (composite_lower_hom (o + 2) G)) with (gap_of H) in gap.
  unfold composite_face_kind, composite_lower_hom in gap.
  rewrite subst_face_kind in gap. fold (composite_face_kind G m) in gap.
  pose proof (composite_generic_kind Σ Γ H m formed) as same_kind.
  fold G in same_kind. rewrite same_kind in gap.
  replace (o + 2) with (S (S o)) in L_formed, source, target, gap by lia.
  assert (new_endpoint : derivable Σ (j_tm (B :: A :: D) (var 0) (lower_ty (S (S o)) L))).
  { replace (S (S o)) with (S o + 1) by lia. rewrite reflexivity_lower_ambient.
    - exact (variable_derivable Σ (B :: A :: D) 0 B second_context eq_refl).
    - apply ty_of_scope, scoped_upto.
      eapply scoped_hom_weaken_depth; [|exact scoped_G]. lia. }
  unfold reflexivity_context. fold D A. fold G o L B.
  apply reflexivity_context_extend.
  unfold composite_partner. fold G o. rewrite reflexivity_type_add_face.
  assert (fresh : lower (S (S o)) (var (S o)) = var 0).
  { unfold lower, ren. cbn [tr_tm]. f_equal. lia. }
  destruct after.
  - change (derivable Σ (j_ty (B :: A :: D)
      (cell (composite_face_kind H m) (gap_of H) (lower_ty (S (S o)) L)
        (lower (S (S o)) (tgt G m)) (lower (S (S o)) (var (S o)))))).
    rewrite fresh. now apply reflexivity_cell_formation.
  - change (derivable Σ (j_ty (B :: A :: D)
      (cell (composite_face_kind H m) (gap_of H) (lower_ty (S (S o)) L)
        (lower (S (S o)) (var (S o))) (lower (S (S o)) (src G m))))).
    rewrite fresh. now apply reflexivity_cell_formation.
Qed.

Definition composite_matched_partner (after : bool) m H v :=
  with_face (upto m H) (composite_face_kind H m)
    (if after then tgt H m else v) (if after then v else src H m).

Local Lemma composite_instance_app s tail i v :
  nth_error tail i = Some v -> composite_instance (s ++ tail) (length s + i) = v.
Proof.
  intros found.
  assert (inside : i < length tail) by (apply nth_error_Some; now rewrite found).
  unfold composite_instance, at_. rewrite rev_nth by (rewrite length_app; lia).
  replace (length (s ++ tail) - S (length (s ++ tail) - 1 - (length s + i)))
    with (length s + i) by (rewrite length_app; lia).
  rewrite app_nth2 by lia. replace (length s + i - length s) with i by lia.
  now apply nth_error_nth.
Qed.

Local Lemma composite_partner_instance Σ Γ after m H t v tail :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  sub_hom (composite_instance (shape_args H ++ t :: v :: tail)) (composite_partner after m H) =
  composite_matched_partner after m H v.
Proof.
  intros inside formed.
  set (G := generic 0 H).
  set (σ := composite_instance (shape_args H ++ t :: v :: tail)).
  assert (in_G : m < dim G) by (unfold G; now rewrite generic_dimension).
  assert (generic_image : sub_hom σ G = H) by exact (composite_generic_instance Σ Γ H _ formed).
  assert (left : sub σ (src G m) = src H m).
  { now rewrite <- (CompositionSubstitution.subst_face_source σ G m in_G), generic_image. }
  assert (right : sub σ (tgt G m) = tgt H m).
  { now rewrite <- (subst_face_target σ G m in_G), generic_image. }
  assert (fresh : sub σ (var (S (shape_size H))) = v).
  { change (σ (S (shape_size H)) = v).
    replace (S (shape_size H)) with (length (shape_args H) + 1)
      by (rewrite composite_shape_args_length; lia).
    now apply composite_instance_app. }
  unfold composite_partner, composite_matched_partner, composite_face_kind. fold G.
  rewrite subst_hom_with_face, subst_hom_upto, generic_image.
  destruct after; now rewrite fresh, ?left, ?right.
Qed.

Theorem composite_template_arguments_typed Σ Γ after m H t v f :
  m < dim H ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ v (ty_of (upto m H))) ->
  derivable Σ (j_tm Γ f (ty_of (composite_matched_partner after m H v))) ->
  derivable Σ (j_args Γ (f :: v :: t :: rev (shape_args H))
    (composite_template_context after m H)).
Proof.
  intros inside formed t_typed v_typed f_typed.
  destruct (reflexivity_shape_arguments Σ Γ H formed) as [args H_instance].
  rewrite composite_template_context_cons. unfold reflexivity_context.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split.
    + apply arguments_ext_iff. now rewrite H_instance.
    + assert (instance : (lower_ty (S (shape_size H)) (ty_of (upto m (generic 0 H))))[^
        t :: rev (shape_args H)] = ty_of (upto m H)).
      { replace (S (shape_size H)) with (length (shape_args H ++ [t]))
          by (rewrite length_app, composite_shape_args_length; cbn [length]; lia).
        pose proof (rev_app_distr (shape_args H) [t]) as reversed.
        cbn [rev app] in reversed. rewrite <- reversed, composite_lower_instance.
        rewrite <- ty_of_substitution, subst_hom_upto, (composite_generic_instance Σ Γ H [t] formed).
        reflexivity. }
      now rewrite instance.
  - assert (instance : (lower_ty (S (S (shape_size H))) (ty_of (composite_partner after m H)))[^
      v :: t :: rev (shape_args H)] = ty_of (composite_matched_partner after m H v)).
    { replace (S (S (shape_size H))) with (length (shape_args H ++ [t; v]))
        by (rewrite length_app, composite_shape_args_length; cbn [length]; lia).
      pose proof (rev_app_distr (shape_args H) [t; v]) as reversed.
      cbn [rev app] in reversed. rewrite <- reversed, composite_lower_instance.
      rewrite <- ty_of_substitution.
      now rewrite (composite_partner_instance Σ Γ after m H t v [] inside formed). }
    now rewrite instance.
Qed.

Theorem composite_template_result_instance Σ Γ fuel after m H t v f :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  (composite_template_result fuel after m H)[^ f :: v :: t :: rev (shape_args H)] =
  ty_of (hom_of (cmp_ (S fuel) after m (Cel H t) (Cel (composite_matched_partner after m H v) f))).
Proof.
  intros inside formed. unfold composite_template_result.
  replace (shape_size H + 3) with (length (shape_args H ++ [t; v; f]))
    by (rewrite length_app, composite_shape_args_length; reflexivity).
  pose proof (rev_app_distr (shape_args H) [t; v; f]) as reversed.
  cbn [rev app] in reversed. rewrite <- reversed, composite_lower_instance, <- ty_of_substitution.
  set (σ := composite_instance (shape_args H ++ [t; v; f])).
  set (G := generic 0 H).
  set (F := composite_partner after m H).
  set (o := shape_size H).
  assert (inside_G : m < dim G) by (unfold G; now rewrite generic_dimension).
  assert (inside_F : m < dim F).
  { unfold F, composite_partner. fold G o. rewrite with_face_dimension, upto_dimension. lia. }
  pose proof (f_equal hom_of (cmp_fuel_substitution σ (S fuel) after m
    (Cel G (var o)) (Cel F (var (S (S o)))) inside_G inside_F)) as image.
  change (sub_hom σ (hom_of (cmp_ (S fuel) after m (Cel G (var o)) (Cel F (var (S (S o)))))) =
    hom_of (cmp_ (S fuel) after m (Cel (sub_hom σ G) (σ o)) (Cel (sub_hom σ F) (σ (S (S o)))))) in image.
  assert (first : σ o = t).
  { replace o with (length (shape_args H) + 0) by (rewrite Nat.add_0_r, composite_shape_args_length; reflexivity).
    now apply composite_instance_app. }
  assert (last : σ (S (S o)) = f).
  { replace (S (S o)) with (length (shape_args H) + 2) by (rewrite composite_shape_args_length; fold o; lia).
    now apply composite_instance_app. }
  pose proof (composite_generic_instance Σ Γ H [t; v; f] formed) as generic_image.
  pose proof (composite_partner_instance Σ Γ after m H t v [f] inside formed) as partner_image.
  fold σ G in generic_image. fold σ F in partner_image.
  rewrite generic_image, partner_image, first, last in image.
  exact (f_equal ty_of image).
Qed.

Definition composite_template_main H :=
  composite_lower_hom (shape_size H + 3) (generic 0 H).

Local Lemma composite_partner_scope after m H :
  m < dim H -> scoped_hom (shape_size H + 2) (composite_partner after m H).
Proof.
  intros inside. unfold composite_partner.
  assert (generic_scope : scoped_hom (shape_size H + 2) (generic 0 H)).
  { eapply scoped_hom_weaken_depth; [|apply generic_hom_scope]. lia. }
  assert (in_generic : m < dim (generic 0 H)) by now rewrite generic_dimension.
  destruct (hom_face_scope _ _ _ in_generic generic_scope) as [source target].
  apply with_face_scope; [now apply scoped_upto| |];
    destruct after; cbn [scoped_tm]; try assumption; lia.
Qed.

Local Lemma composite_lower_partner Σ Γ after m H :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  composite_lower_hom (shape_size H + 3) (composite_partner after m H) =
  composite_matched_partner after m (composite_template_main H) (var 1).
Proof.
  intros inside formed.
  set (G := generic 0 H).
  set (o := shape_size H).
  set (σ := fun i => var (o + 3 - 1 - i)).
  assert (in_G : m < dim G) by (unfold G; now rewrite generic_dimension).
  unfold composite_lower_hom at 1. fold o σ.
  unfold composite_partner at 1. fold G o.
  rewrite subst_hom_with_face, subst_hom_upto.
  unfold composite_matched_partner, composite_template_main, composite_lower_hom. fold G o σ.
  assert (same_kind : composite_face_kind (sub_hom σ G) m = composite_face_kind H m).
  { unfold composite_face_kind at 1. rewrite subst_face_kind.
    exact (composite_generic_kind Σ Γ H m formed). }
  rewrite same_kind.
  assert (fresh : sub σ (var (S o)) = var 1).
  { change (var (o + 3 - 1 - S o) = var 1). f_equal. lia. }
  destruct after; rewrite fresh;
    now rewrite ?CompositionSubstitution.subst_face_source, ?subst_face_target by exact in_G.
Qed.

Theorem composite_template_local_inputs Σ Γ after m H :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  let Δ := composite_template_context after m H in
  let G := composite_template_main H in
  derivable Σ (j_ty Δ (ty_of G)) /\
  derivable Σ (j_tm Δ (var 2) (ty_of G)) /\
  derivable Σ (j_tm Δ (var 1) (ty_of (upto m G))) /\
  derivable Σ (j_tm Δ (var 0) (ty_of (composite_matched_partner after m G (var 1)))).
Proof.
  intros inside formed Δ G.
  pose proof (composite_template_context_formed Σ Γ after m H inside formed) as context.
  fold Δ in context.
  set (o := shape_size H).
  set (A := reflexivity_shape_type H).
  set (B := lower_ty (S o) (ty_of (upto m (generic 0 H)))).
  set (K := lower_ty (S (S o)) (ty_of (composite_partner after m H))).
  assert (entries : Δ = K :: B :: A :: reflexivity_shape_context H).
  { unfold Δ. now rewrite composite_template_context_cons. }
  assert (main_type : ty_of G = wk_ty 3 A).
  { unfold G, composite_template_main, A, reflexivity_shape_type.
    rewrite composite_lower_ty, reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
    reflexivity. }
  assert (face_type : ty_of (upto m G) = wk_ty 2 B).
  { unfold G, composite_template_main, B. rewrite composite_lower_prefix. fold o.
    replace (o + 3) with (S o + 2) by lia.
    apply reflexivity_lower_ambient, ty_of_scope, scoped_upto.
    eapply scoped_hom_weaken_depth; [|apply generic_hom_scope]. unfold o. lia. }
  assert (partner_type : ty_of (composite_matched_partner after m G (var 1)) = wk_ty 1 K).
  { unfold G. rewrite <- (composite_lower_partner Σ Γ after m H inside formed), composite_lower_ty.
    unfold K. fold o.
    replace (o + 3) with (S (S o) + 1) by lia.
    apply reflexivity_lower_ambient, ty_of_scope.
    replace (S (S o)) with (shape_size H + 2) by (unfold o; lia).
    now apply composite_partner_scope. }
  rewrite main_type, face_type, partner_type.
  destruct (reflexivity_shape_formed Σ Γ H formed) as [_ weakened].
  split.
  - rewrite entries in context |- *. exact (weakened [K; B; A] context).
  - split.
    + apply (variable_derivable Σ Δ 2 A context). now rewrite entries.
    + split.
      * apply (variable_derivable Σ Δ 1 B context). now rewrite entries.
      * apply (variable_derivable Σ Δ 0 K context). now rewrite entries.
Qed.
