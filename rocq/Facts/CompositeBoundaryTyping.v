(* Formation of the boundary of a composite from its recursively typed faces. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompositeBoundarySyntax CompositeScope CompositeTemplate CompositeTemplateChains CompositeTemplateCoherence CompositeTyping
  CompositionSubstitution ConeSubstitution ContractionReflexivityTyping GenericTemplateInstantiation ReflexivityTemplate
  NamedTermSubstitution RenamingSyntax SubstitutionJudgment.
Import ListNotations.

Theorem composite_template_result_local Σ Γ fuel after m H :
  m < dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  let G := composite_template_main H in
  composite_template_result fuel after m H =
  ty_of (hom_of (cmp_ (S fuel) after m (Cel G (var 2))
    (Cel (composite_matched_partner after m G (var 1)) (var 0)))).
Proof.
  intros inside formed G. unfold composite_template_result, lower_ty. rewrite ren_ty_as_sub.
  set (o := shape_size H).
  set (F := composite_partner after m H).
  set (σ := fun i => var (o + 3 - 1 - i)).
  rewrite <- ty_of_substitution. fold o σ F.
  assert (inside_G : m < dim (generic 0 H)) by now rewrite generic_dimension.
  assert (inside_F : m < dim F).
  { unfold F, composite_partner. rewrite with_face_dimension, upto_dimension. lia. }
  pose proof (f_equal hom_of (cmp_fuel_substitution σ (S fuel) after m
    (Cel (generic 0 H) (var o)) (Cel F (var (S (S o)))) inside_G inside_F)) as same.
  change (sub_hom σ (hom_of (cmp_ (S fuel) after m (Cel (generic 0 H) (var o))
    (Cel F (var (S (S o)))))) =
    hom_of (cmp_ (S fuel) after m (Cel G (σ o))
      (Cel (CompositeTyping.composite_lower_hom (o+3) F) (σ (S (S o)))))) in same.
  pose proof (CompositeTyping.composite_lower_partner after m H inside) as partner.
  fold o F G in partner. rewrite partner in same.
  assert (main_index : σ o = var 2) by (unfold σ; f_equal; lia).
  assert (partner_index : σ (S (S o)) = var 0) by (unfold σ; f_equal; lia).
  rewrite main_index, partner_index in same. exact (f_equal ty_of same).
Qed.

Lemma composite_template_main_dimension H : dim (composite_template_main H) = dim H.
Proof. unfold composite_template_main, CompositeTyping.composite_lower_hom. now rewrite subst_hom_dim, generic_dimension. Qed.

Local Lemma composite_all_to_substitution σ A : all_to (sub_ty σ A) <-> all_to A.
Proof. induction A; cbn [sub_ty tr_ty all_to] in *; tauto. Qed.

Lemma composite_template_main_directed Σ Γ H :
  derivable Σ (j_ty Γ (ty_of H)) ->
  all_to (ty_of H) -> all_to (ty_of (composite_template_main H)).
Proof.
  intros formed directed. unfold composite_template_main, CompositeTyping.composite_lower_hom.
  rewrite ty_of_substitution, composite_all_to_substitution.
  rewrite <- (template_generic_instance Σ Γ H [] formed) in directed.
  now rewrite ty_of_substitution, composite_all_to_substitution in directed.
Qed.

Lemma composite_template_main_base_and_gap H :
  base_of H <> None -> gap_of H <= length (inputs H) ->
  base_of (composite_template_main H) <> None /\
  gap_of (composite_template_main H) <= length (inputs (composite_template_main H)).
Proof.
  destruct H as [[[Xs Z]|] g fs]; [|contradiction].
  intros _ bound. split; [discriminate|].
  change (g <= length (sub_args (fun i => var (shape_size (Hom (Some (Xs,Z)) g fs) + 3 - 1 - i))
    (vs 0 (length Xs)))).
  unfold sub_args, vs. now rewrite !length_map, length_seq.
Qed.

Local Lemma composite_directed_all A : all_to A -> directed A.
Proof. induction A; cbn [all_to directed] in *; tauto. Qed.

Local Lemma composite_typed_prefix Σ Γ H i :
  i <= dim H -> derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_ty Γ (ty_of (upto i H))).
Proof.
  intros bound formed. destruct (Nat.lt_ge_cases i (dim H)) as [before|last].
  - exact (Logic.proj1 (composite_typed_face Σ Γ H i before formed)).
  - replace i with (dim H) by lia. now rewrite composite_upto_all.
Qed.

Local Lemma composite_matched_cut (after : bool) m H v :
  m < dim H ->
  let F := composite_matched_partner after m H v in
  dim F = S m /\ upto m F = upto m H /\
  nth m (faces F) dface = (composite_face_kind H m,
    if after then tgt H m else v, if after then v else src H m).
Proof.
  intros inside F. unfold F, composite_matched_partner. split.
  - rewrite with_face_dimension, upto_dimension. f_equal. lia.
  - unfold dim in inside. split.
    + unfold upto, with_face. cbn [base_of gap_of faces].
      rewrite firstn_app, length_firstn, Nat.min_l by lia.
      rewrite Nat.sub_diag, firstn_firstn, Nat.min_id. now rewrite app_nil_r.
    + unfold upto, with_face. cbn [faces].
      rewrite app_nth2, length_firstn, Nat.min_l by (rewrite ?length_firstn; lia).
      now rewrite Nat.sub_diag.
Qed.

Local Lemma composite_matched_new (after : bool) m H v :
  m < dim H ->
  (if after then tgt (composite_matched_partner after m H v) m
   else src (composite_matched_partner after m H v) m) = v.
Proof.
  intros inside. destruct (composite_matched_cut after m H v inside) as (_ & _ & top).
  unfold src, tgt. destruct after; now rewrite top.
Qed.

Local Lemma composite_prefix_face H i j :
  j < i -> nth j (faces (upto i H)) dface = nth j (faces H) dface.
Proof.
  intros inside. unfold upto. cbn [faces].
  now rewrite nth_firstn, (Logic.proj2 (Nat.ltb_lt j i) inside).
Qed.

Local Lemma composite_swapped_match m H v :
  m < dim H ->
  composite_matched_partner true m (composite_matched_partner false m H v) (tgt H m) =
  upto (S m) H.
Proof.
  intros inside. destruct (composite_matched_cut false m H v inside) as (_ & prefix & top).
  unfold composite_matched_partner at 1. cbn beta iota.
  rewrite prefix. unfold composite_face_kind at 1. unfold tgt at 1.
  rewrite !top. now rewrite composite_upto_step by exact inside.
Qed.

Local Lemma composite_normalized_face_hom fuel after m H v f i u :
  m < i -> i < dim H -> 0 < fuel ->
  let F := composite_matched_partner after m H v in
  hom_of (cmp_face (cmp_ fuel) after m i (Cel (upto i H) u) (Cel F f)) =
  hom_of (cmp_ fuel after m (Cel (upto i H) u) (Cel F f)).
Proof.
  intros above inside enough F. unfold cmp_face.
  destruct after; [reflexivity|].
  destruct (i =? S m) eqn:first; [|reflexivity].
  apply Nat.eqb_eq in first. subst i. destruct fuel as [|fuel]; [lia|].
  rewrite !composite_boundary_cmp.
  destruct (composite_matched_cut false m H v ltac:(lia)) as (size & prefix & top). fold F in size, prefix, top.
  assert (old_size : dim (upto (S m) H) = S m) by (rewrite upto_dimension; lia).
  rewrite !composite_boundary_at_cut by assumption. cbn [hom_of].
  rewrite prefix, composite_nested_prefix by lia.
  unfold composite_face_kind, src, tgt.
  rewrite !composite_prefix_face by lia. now rewrite top.
Qed.

Local Lemma composite_match_prefix after m H v i : m < i ->
  composite_matched_partner after m (upto i H) v = composite_matched_partner after m H v.
Proof.
  intros before. unfold composite_matched_partner, composite_face_kind, src, tgt.
  rewrite composite_nested_prefix by lia.
  cbn [upto faces]. now rewrite !nth_firstn, (Logic.proj2 (Nat.ltb_lt m i) before).
Qed.

Local Lemma composite_boundary_formed Σ Γ fuel after m H v f :
  m < dim H -> dim H <= fuel -> base_of H <> None -> all_to (ty_of H) ->
  gap_of H <= length (inputs H) ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ v (ty_of (upto m H))) ->
  (forall i u, m < i -> i < dim H -> derivable Σ (j_tm Γ u (ty_of (upto i H))) ->
    let F := composite_matched_partner after m H v in
    let out := cmp_face (cmp_ fuel) after m i (Cel (upto i H) u) (Cel F f) in
    derivable Σ (j_tm Γ (term out) (ty_of (hom_of out)))) ->
  derivable Σ (j_ty Γ (ty_of (composite_boundary fuel after m H
    (Cel (composite_matched_partner after m H v) f)))).
Proof.
  intros within enough based directed_H arity formed_H v_typed typed_faces.
  set (F := composite_matched_partner after m H v).
  set (K := composite_boundary fuel after m H (Cel F f)).
  assert (dim_K : dim K = dim H) by apply composite_boundary_dimension.
  destruct (composite_matched_cut after m H v within) as (dim_F & _ & _).
  fold F in dim_F.
  assert (formed_prefix : forall i, i <= dim H ->
    derivable Σ (j_ty Γ (ty_of (upto i K))) /\ all_to (ty_of (upto i K))).
  {
    induction i as [|i IH]; intros bound.
    - change (upto 0 K) with (upto 0 H). split.
      + exact (composite_typed_prefix Σ Γ H 0 bound formed_H).
      + destruct H as [[[Xs Z]|] g faces]; [exact I|contradiction].
    - assert (inside : i < dim H) by lia.
      destruct (IH ltac:(lia)) as [prefix prefix_directed].
      assert (in_K : i < dim K) by lia.
      rewrite composite_upto_step by exact in_K. rewrite reflexivity_type_add_face.
      assert (kind : composite_face_kind K i = To) by now apply composite_boundary_directed_kind.
      rewrite kind. split; [|cbn [all_to]; now split].
      assert (gap : side_holds (s_gap To (gap_of K) (ty_of (upto i K)))).
      {
        split; [intros _; now apply composite_directed_all|].
        destruct i as [|j].
        - destruct H as [[[Xs Z]|] g fs]; [exact arity|contradiction].
        - rewrite composite_upto_step by lia. rewrite reflexivity_type_add_face. reflexivity.
      }
      assert (prefix_image : upto i K = composite_boundary fuel after m (upto i H) (Cel F f)).
      { unfold K. apply composite_boundary_prefix. lia. }
      apply reflexivity_cell_formation; [exact prefix| | |exact gap].
      all: pose proof (composite_boundary_nth fuel after m H (Cel F f) i inside) as face.
      all: fold K in face; unfold src at 1 || unfold tgt at 1.
      all: rewrite face.
      all: destruct (composite_typed_face Σ Γ H i inside formed_H) as (_ & old_src & old_tgt & _).
      all: unfold src in old_src; unfold tgt in old_tgt.
      all: destruct (nth i (faces H) dface) as [[k s] t] eqn:old_face.
      all: cbn [fst snd hom_of] in *.
      all: destruct (Nat.lt_trichotomy i m) as [before|[same|after_m]].
      + rewrite (Logic.proj2 (Nat.ltb_lt i m) before).
        rewrite prefix_image, composite_boundary_before by
          (rewrite ?upto_dimension; lia).
        exact old_src.
      + subst i. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
        rewrite prefix_image, composite_boundary_before by
          (rewrite ?upto_dimension; lia).
        pose proof (composite_matched_new after m H v within) as fresh.
        unfold composite_join. destruct after; cbn [fst snd]; fold F in fresh.
        * unfold src. now rewrite old_face.
        * now rewrite fresh.
      + rewrite (Logic.proj2 (Nat.ltb_ge i m) ltac:(lia)),
          (Logic.proj2 (Nat.eqb_neq i m) ltac:(lia)).
        rewrite prefix_image.
        specialize (typed_faces i s after_m inside old_src).
        pose proof (composite_normalized_face_hom fuel after m H v f i s
          after_m inside ltac:(lia)) as aligned.
        fold F in aligned. cbn zeta in typed_faces. fold F in typed_faces.
        rewrite aligned in typed_faces.
        rewrite <- (composite_boundary_cmp fuel after m (upto i H) s (Cel F f)).
        rewrite (composite_fuel_stable (S fuel) fuel) by
          (cbn [hom_of]; rewrite composite_fuel_bound_matched by lia;
           rewrite upto_dimension; lia).
        exact typed_faces.
      + rewrite (Logic.proj2 (Nat.ltb_lt i m) before).
        rewrite prefix_image, composite_boundary_before by
          (rewrite ?upto_dimension; lia).
        exact old_tgt.
      + subst i. rewrite Nat.ltb_irrefl, Nat.eqb_refl.
        rewrite prefix_image, composite_boundary_before by
          (rewrite ?upto_dimension; lia).
        pose proof (composite_matched_new after m H v within) as fresh.
        unfold composite_join. destruct after; cbn [fst snd]; fold F in fresh.
        * now rewrite fresh.
        * unfold tgt. now rewrite old_face.
      + rewrite (Logic.proj2 (Nat.ltb_ge i m) ltac:(lia)),
          (Logic.proj2 (Nat.eqb_neq i m) ltac:(lia)).
        rewrite prefix_image.
        specialize (typed_faces i t after_m inside old_tgt).
        pose proof (composite_normalized_face_hom fuel after m H v f i t
          after_m inside ltac:(lia)) as aligned.
        fold F in aligned. cbn zeta in typed_faces. fold F in typed_faces.
        rewrite aligned in typed_faces.
        rewrite <- (composite_boundary_cmp fuel after m (upto i H) t (Cel F f)).
        rewrite (composite_fuel_stable (S fuel) fuel) by
          (cbn [hom_of]; rewrite composite_fuel_bound_matched by lia;
           rewrite upto_dimension; lia).
        exact typed_faces.
  }
  pose proof (Logic.proj1 (formed_prefix (dim H) (Nat.le_refl _))) as typed.
  rewrite <- dim_K, composite_upto_all in typed. exact typed.
Qed.

Local Lemma composite_prefix_all_to H i :
  i <= dim H -> all_to (ty_of H) -> all_to (ty_of (upto i H)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k s] t] fs IH] using rev_ind.
  - intros bound directed. change (i <= 0) in bound. replace i with 0 by lia. exact directed.
  - intros bound directed.
    change (Hom base g (fs ++ [(k,s,t)])) with (with_face (Hom base g fs) k s t) in *.
    destruct (Nat.le_gt_cases i (length fs)) as [earlier|last].
    + assert (same : upto i (with_face (Hom base g fs) k s t) = upto i (Hom base g fs)).
      { unfold upto, with_face. cbn [base_of gap_of faces].
        rewrite firstn_app. replace (i - length fs) with 0 by lia. now rewrite app_nil_r. }
      rewrite same. apply IH; [exact earlier|].
      rewrite reflexivity_type_add_face in directed. exact (Logic.proj2 directed).
    + replace i with (dim (with_face (Hom base g fs) k s t)).
      * now rewrite composite_upto_all.
      * rewrite with_face_dimension in bound |- *. unfold dim in bound |- *. cbn [faces] in *. lia.
Qed.

Local Lemma composite_matched_formed Σ Γ after m H v :
  m < dim H -> all_to (ty_of H) ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ v (ty_of (upto m H))) ->
  let F := composite_matched_partner after m H v in
  derivable Σ (j_ty Γ (ty_of F)) /\ all_to (ty_of F).
Proof.
  intros inside directed formed v_typed F.
  destruct (composite_typed_face Σ Γ H m inside formed) as (base & source & target & gap).
  assert (kind : composite_face_kind H m = To) by now apply composite_directed_kind.
  rewrite kind in gap.
  unfold F, composite_matched_partner. rewrite reflexivity_type_add_face, kind.
  split.
  - destruct after; now apply reflexivity_cell_formation.
  - cbn [all_to]. split; [reflexivity|].
    apply composite_prefix_all_to; [lia|exact directed].
Qed.

Definition composite_templates_coherent : Prop :=
  forall fuel after m H, dim H <= fuel -> m < dim H ->
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  coherent (composite_template_context after m H) (composite_template_result fuel after m H).

Theorem composite_fuel_typed_from_coherence
  (templates : composite_templates_coherent) Σ fuel Γ after m H t v f :
  dim H < fuel -> m < dim H -> base_of H <> None -> all_to (ty_of H) ->
  gap_of H <= length (inputs H) ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ v (ty_of (upto m H))) ->
  derivable Σ (j_tm Γ f (ty_of (composite_matched_partner after m H v))) ->
  let out := cmp_ fuel after m (Cel H t) (Cel (composite_matched_partner after m H v) f) in
  derivable Σ (j_ty Γ (ty_of (hom_of out))) /\ derivable Σ (j_tm Γ (term out) (ty_of (hom_of out))).
Proof.
  revert Γ after m H t v f. induction fuel as [|fuel IH].
  - intros. lia.
  - intros Γ after m H t v f enough inside based directed arity formed t_typed v_typed f_typed out.
    assert (fits : dim H <= fuel) by lia.
    assert (build : forall Ω U w a, m < dim U -> dim U <= fuel ->
      base_of U <> None -> all_to (ty_of U) -> gap_of U <= length (inputs U) ->
      derivable Σ (j_ty Ω (ty_of U)) ->
      derivable Σ (j_tm Ω w (ty_of (upto m U))) ->
      derivable Σ (j_tm Ω a (ty_of (composite_matched_partner after m U w))) ->
      derivable Σ (j_ty Ω (ty_of (composite_boundary fuel after m U
        (Cel (composite_matched_partner after m U w) a))))).
    {
      intros Ω U w a valid sufficient base_U directed_U gap_U formed_U w_typed a_typed.
      apply composite_boundary_formed; try assumption.
      intros i u earlier before u_typed. cbn zeta.
      assert (depth : dim (upto i U) = i) by (rewrite upto_dimension; lia).
      assert (w_prefix : derivable Σ (j_tm Ω w (ty_of (upto m (upto i U))))).
      { now rewrite composite_nested_prefix by lia. }
      assert (a_prefix : derivable Σ (j_tm Ω a (ty_of (composite_matched_partner after m (upto i U) w)))).
      { now rewrite composite_match_prefix by lia. }
      set (F := composite_matched_partner after m U w).
      assert (regular : let out := cmp_ fuel after m (Cel (upto i U) u) (Cel F a) in
        derivable Σ (j_tm Ω (term out) (ty_of (hom_of out)))).
      {
        pose proof (IH Ω after m (upto i U) u w a ltac:(lia) ltac:(lia)
          base_U (composite_prefix_all_to U i ltac:(lia) directed_U) gap_U
          (composite_typed_prefix Σ Ω U i ltac:(lia) formed_U)
          u_typed w_prefix a_prefix) as recursive.
        rewrite composite_match_prefix in recursive by lia. exact (Logic.proj2 recursive).
      }
      fold F. unfold cmp_face. destruct after; [exact regular|].
      destruct (i =? S m) eqn:first; [|exact regular].
      apply Nat.eqb_eq in first. subst i.
      destruct (composite_matched_cut false m U w valid) as (F_size & F_prefix & _).
      fold F in F_size, F_prefix.
      destruct (composite_matched_formed Σ Ω false m U w valid directed_U formed_U w_typed)
        as [F_formed F_directed]. fold F in F_formed, F_directed.
      destruct (composite_typed_face Σ Ω U m valid formed_U) as (_ & _ & new_endpoint & _).
      assert (new_typed : derivable Σ (j_tm Ω (tgt U m) (ty_of (upto m F)))).
      { now rewrite F_prefix. }
      pose proof (composite_swapped_match m U w valid) as opposite. fold F in opposite.
      assert (new_partner : derivable Σ
        (j_tm Ω u (ty_of (composite_matched_partner true m F (tgt U m))))).
      { now rewrite opposite. }
      pose proof (IH Ω true m F a (tgt U m) u ltac:(lia) ltac:(lia)
        base_U F_directed gap_U F_formed a_typed new_typed new_partner) as recursive.
      rewrite opposite in recursive. exact (Logic.proj2 recursive).
    }
    split.
    + unfold out. rewrite composite_boundary_cmp.
      exact (build Γ H v f inside fits based directed arity formed v_typed f_typed).
    + unfold out. rewrite composite_template_term.
      rewrite (composite_matched_new after m H v inside), rev_app_distr.
      cbn [rev app].
      rewrite <- (composite_template_result_instance Σ Γ fuel after m H t v f inside formed).
      apply reflexivity_apply_coherence.
      * set (G := composite_template_main H).
        destruct (composite_template_local_inputs Σ Γ after m H inside formed)
          as (generic_formed & _ & generic_v & generic_f).
        pose proof (composite_template_result_local Σ Γ fuel after m H inside formed) as result.
        fold G in result. rewrite result, composite_boundary_cmp.
        assert (depth : dim G = dim H) by apply composite_template_main_dimension.
        destruct (composite_template_main_base_and_gap H based arity) as [generic_base generic_gap].
        apply build; try assumption; try lia.
        exact (composite_template_main_directed Σ Γ H formed directed).
      * exact (templates fuel after m H fits inside directed arity).
      * apply substitution_iff. split.
        -- exact (composite_template_context_formed Σ Γ after m H inside formed).
        -- exact (composite_template_arguments_typed Σ Γ after m H t v f inside formed t_typed v_typed f_typed).
Qed.

Theorem composite_fuel_typed Σ fuel Γ after m H t v f :
  dim H < fuel -> m < dim H -> all_to (ty_of H) ->
  gap_of H <= length (inputs H) ->
  derivable Σ (j_ty Γ (ty_of H)) ->
  derivable Σ (j_tm Γ t (ty_of H)) ->
  derivable Σ (j_tm Γ v (ty_of (upto m H))) ->
  derivable Σ (j_tm Γ f (ty_of (composite_matched_partner after m H v))) ->
  let out := cmp_ fuel after m (Cel H t) (Cel (composite_matched_partner after m H v) f) in
  derivable Σ (j_ty Γ (ty_of (hom_of out))) /\ derivable Σ (j_tm Γ (term out) (ty_of (hom_of out))).
Proof.
  intros enough cut directed arity formed main endpoint partner.
  assert (based : base_of H <> None).
  { destruct (composite_directed_base H directed) as (Xs & Z & ->). discriminate. }
  exact (composite_fuel_typed_from_coherence composite_template_coherent Σ fuel Γ after m H t v f
    enough cut based directed arity formed main endpoint partner).
Qed.
