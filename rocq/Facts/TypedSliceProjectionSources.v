(* Sources whose slice projection is not written in a last signature. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import BinaryPostcompositionTyping CarrierProjectionStep DiskProjectionSubstitution PlacesAmbientCarrierWitness PlacesAmbientOrdinaryComma PlacesAmbientSyntax
  Presupposition ProductProjectionTyping SignatureProjectionTyping SliceProjectionSteps SourceMap
  SourceSubstitution TypedRenaming.
Import ListNotations.

Local Definition star_comma_carrier (flip : bool) (t : tm) : option tm :=
  match t with
  | gen Q _ =>
      match nth_error (entries Q) (if flip then 2 else 1) with
      | Some (field (maps _ X) _) => Some (unwk (if flip then 1 else 2) X)
      | _ => None
      end
  | _ => None
  end.

Local Lemma star_comma_carrier_shape flip N X F x M G r j :
  star_comma_carrier flip (gen (star_comma_sg flip N X F x M G r) j) = Some X.
Proof.
  destruct flip.
  - change (Some (unwk 1 (wk 1 X)) = Some X). now rewrite unwk_wk.
  - change (Some (unwk 2 (wk 2 X)) = Some X). now rewrite unwk_wk.
Qed.

Local Lemma star_carrier_comma_not_over_ctx k flip i N F x M G r :
  i < k -> ~ over_ctx k (gen (star_comma_sg flip N (var i) F x M G r) 0).
Proof.
  intros inside ambient.
  set (away := fun j => if j <? k then var k else var j).
  assert (preserved : forall j, k <= j -> away j = var j).
  { intros j outside. unfold away. apply Nat.ltb_ge in outside. now rewrite outside. }
  pose proof (sub_over_ctx_unchanged _ _ _ preserved ambient) as same.
  rewrite star_comma_gen_substitution in same.
  apply (f_equal (star_comma_carrier flip)) in same.
  rewrite !star_comma_carrier_shape in same. injection same as index.
  change (away i = var i) in index. unfold away in index.
  apply Nat.ltb_lt in inside. rewrite inside in index.
  injection index as <-. now rewrite Nat.ltb_irrefl in inside.
Qed.

Lemma from_carrier_not_weakened_from_ambient vis hid bz es S_ :
  from_carrier vis hid bz es S_ -> ~ over_ctx (total entry_size (es ++ vis)) S_.
Proof.
  intros source.
  assert (inside : forall i, carrier_at es i -> i < total entry_size (es ++ vis)).
  { intros i carrier. apply carrier_at_inside in carrier. rewrite total_entry_size_app. lia. }
  destruct source.
  - intros [t projection]. destruct t; try discriminate.
    change (var (total entry_size (es ++ vis) + n) = var i) in projection.
    injection projection. assert (bound : i < total entry_size (es ++ vis)) by now apply inside. lia.
  - apply ordinary_carrier_comma_not_over_ctx. now apply inside.
  - apply star_carrier_comma_not_over_ctx. now apply inside.
Qed.

Local Lemma disk_over_ctx k d : over_ctx k (disk d).
Proof. exists (disk d). rewrite wk_as_sub. apply disk_substitution. Qed.

Lemma last_field_has_carrier_source vis hid bz es A r :
  entry_ok LastOnly vis hid bz es (field A r) ->
  exists S_, In S_ (fst (base_type A)) /\ from_carrier vis hid bz es S_.
Proof.
  intro placed. inversion placed; subst.
  match goal with
  | side : between LastOnly _ _ _ _ _ _ |- _ => inversion side; subst; try discriminate
  end.
  eexists. split; [apply in_or_app; right; now left|eassumption].
Qed.

Lemma last_field_slice_uses_carrier_source vis hid Z es A r q :
  entry_ok LastOnly vis hid (Some Z) es (field A r) ->
  list_over hid Z (es ++ vis) (fst (base_type A)) q ->
  exists S_ p, from_carrier vis hid (Some Z) es S_ /\ lies_over hid Z (es ++ vis) S_ p /\
    ((fst (base_type A) = [S_] /\ q = p) \/
      exists flip k, fst (base_type A) = on_disk flip S_ k /\
        q = list_proj flip S_ k (core_at (es ++ vis) Z) p).
Proof.
  intros placed over.
  destruct (last_field_has_carrier_source _ _ _ _ _ _ placed) as (X & present & carrier).
  remember (es ++ vis) as visible in over.
  remember (fst (base_type A)) as sources in over.
  revert carrier present Heqsources Heqvisible.
  destruct over as [hid Z visible S_ p over|hid Z visible flip S_ k p over].
  - intros carrier present shape ->. rewrite <- shape in present.
    destruct present as [<-|[]]. exists S_, p.
    split; [exact carrier|]. split; [exact over|]. left. now split.
  - intros carrier present shape ->. rewrite <- shape in present.
    assert (disk_not_carrier : X <> disk k).
    { intros ->. exact (from_carrier_not_weakened_from_ambient _ _ _ _ _ carrier (disk_over_ctx _ _)). }
    assert (X = S_).
    { destruct flip; cbn [on_disk In] in present; intuition congruence. }
    subst X. exists S_, p. split; [exact carrier|]. split; [exact over|].
    right. exists flip, k. now split.
Qed.

Lemma last_cone_source_not_weakened_from_ambient vis hid Z es k F G r bs :
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  ~ over_ctx (total entry_size (es ++ vis)) (val_source F).
Proof.
  intro placed. inversion placed; subst.
  apply (from_carrier_not_weakened_from_ambient vis hid (Some Z)).
  match goal with
  | last : LastOnly = LastOnly -> from_carrier _ _ _ _ _ |- _ => exact (last eq_refl)
  end.
Qed.

Lemma carrier_slice_projection_typed Σ Γ hid Z vis i q :
  carrier_at vis i ->
  lies_over hid Z vis (var i) q ->
  derivable Σ (j_ctx (sg_ctx vis ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) q (maps [var i] (core_at vis Z))).
Proof.
  intros carrier over formed.
  apply is_carrier_iff in carrier.
  destruct (carrier_projection_lookup _ _ _ _ _ carrier over) as (j & A & -> & -> & lookup & <-).
  apply variable_derivable; [exact formed|].
  rewrite nth_error_app1; [exact lookup|].
  apply nth_error_Some. now rewrite lookup.
Qed.

Local Lemma carrier_variable_typed Σ Γ vis i :
  carrier_at vis i -> derivable Σ (j_ctx (sg_ctx vis ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (var i) star).
Proof.
  intros [later earlier] formed.
  change (derivable Σ
    (j_tm (sg_ctx (later ++ carrier :: earlier) ++ Γ) (var (total entry_size later))
      (wk_ty (S (total entry_size later)) star))).
  apply variable_derivable; [exact formed|].
  assert (lookup : nth_error (sg_ctx (later ++ carrier :: earlier)) (total entry_size later) = Some star).
  { clear formed. induction later as [|e later IH]; [reflexivity|].
    cbn [app sg_ctx total]. rewrite nth_error_app2, length_map, length_rev, length_seq.
    - now replace (entry_size e + total entry_size later - entry_size e) with (total entry_size later) by lia.
    - rewrite length_map, length_rev, length_seq. lia. }
  rewrite nth_error_app1; [exact lookup|].
  apply nth_error_Some. now rewrite lookup.
Qed.

Local Lemma typed_generator_from_typed_object Σ Γ P i A :
  derivable Σ (j_tm Γ (gen P 0) star) ->
  i < sg_size P ->
  (nth (sg_size P - 1 - i) (sg_ctx (entries P)) star)[^ map (gen P) (rev (seq 0 i))] = A ->
  derivable Σ (j_tm Γ (gen P i) A).
Proof.
  intros object bound result.
  destruct (generated_object_signature_premises _ _ _ _ _ object) as [placement premises].
  eapply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P)).
  - apply r_term. exact (conj bound (f_equal (fun T => (j_side (s_signature P) :: sg_ok Γ P, T)) result)).
  - constructor; [|exact premises].
    eapply derive; [now apply r_side|constructor].
Qed.

Local Lemma ordinary_comma_carrier_leg_typed Σ Γ flip g N X C n x :
  let Q := comma_ob_sg flip g N X C n x in
  derivable Σ (j_tm Γ (gen Q 0) star) ->
  derivable Σ (j_tm Γ (gen Q (comma_leg flip)) (maps [gen Q 0] X)).
Proof.
  intros Q object. apply typed_generator_from_typed_object; [exact object| |].
  - destruct flip; [change (1 < 4)|change (2 < 4)]; lia.
  - destruct flip.
    + change (maps [gen Q 0] ((wk (length [gen Q 0]) X)[! [gen Q 0]]) =
        maps [gen Q 0] X).
      now rewrite SourceSubstitution.subst_args_cancel_wk.
    + change (maps [gen Q 0] ((wk (length [gen Q 1; gen Q 0]) X)[! [gen Q 1; gen Q 0]]) =
        maps [gen Q 0] X).
      now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

(* When both legs give slice witnesses, choose the leg through the local
   carrier. The other leg's projection can occur in either order. *)
Theorem carrier_comma_has_typed_slice_projection Σ Γ hid Z vis flip g i N C n x q :
  let Q := comma_ob_sg flip g N (var i) C n x in
  let B := core_at vis Z in
  carrier_at vis i ->
  lies_over hid Z vis (gen Q 0) q ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (gen Q 0) star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) B star) ->
  exists p, lies_over hid Z vis (gen Q 0) p /\
    derivable Σ (j_tm (sg_ctx vis ++ Γ) p (maps [gen Q 0] B)).
Proof.
  intros Q B carrier over object base.
  pose proof (carrier_at_inside _ _ carrier) as inside.
  assert (chosen : exists p, lies_over hid Z vis (var i) p /\
    ((fixed_in vis hid N /\ fixed_in vis hid C /\ fixed_in vis hid n) \/
      (C = B /\ x = p /\ lies_over hid Z vis N n))).
  { destruct (ordinary_carrier_comma_projection_origin hid Z vis flip g i N C n x q inside over)
      as [(p & source & side & _)|(core_type & fixed_leg & source & _)].
    - exists p. exact (conj source side).
    - exists x. split; [exact source|]. right.
      exact (conj core_type (conj eq_refl fixed_leg)). }
  destruct chosen as (p & source & side).
  exists (thenm (gen Q 0) (var i) B (gen Q (comma_leg flip)) p).
  split.
  - exact (lies_comma hid Z vis flip g N (var i) C n x p source side).
  - apply thenm_typed; [exact object| |exact base| |].
    + apply carrier_variable_typed; [exact carrier|eapply term_context; exact object].
    + exact (ordinary_comma_carrier_leg_typed Σ (sg_ctx vis ++ Γ) flip g N (var i) C n x object).
    + apply carrier_slice_projection_typed with (hid := hid); [exact carrier|exact source|].
      eapply term_context. exact object.
Qed.

Local Lemma star_comma_other_leg_shape flip N X F x M G r j :
  star_comma_carrier (negb flip) (gen (star_comma_sg flip N X F x M G r) j) = Some N.
Proof.
  destruct flip.
  - change (Some (unwk 2 (wk 2 N)) = Some N). now rewrite unwk_wk.
  - change (Some (unwk 1 (wk 1 N)) = Some N). now rewrite unwk_wk.
Qed.

Local Lemma star_comma_carrier_leg_typed Σ Γ flip N X F x M G r :
  let Q := star_comma_sg flip N X F x M G r in
  derivable Σ (j_tm Γ (gen Q 0) star) ->
  derivable Σ (j_tm Γ (gen Q (comma_leg flip)) (maps [gen Q 0] X)).
Proof.
  intros Q object. apply typed_generator_from_typed_object; [exact object| |].
  - destruct flip; [change (1 < 5)|change (2 < 5)]; lia.
  - destruct flip.
    + change (maps [gen Q 0] ((wk (length [gen Q 0]) X)[! [gen Q 0]]) =
        maps [gen Q 0] X).
      now rewrite SourceSubstitution.subst_args_cancel_wk.
    + change (maps [gen Q 0] ((wk (length [gen Q 1; gen Q 0]) X)[! [gen Q 1; gen Q 0]]) =
        maps [gen Q 0] X).
      now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma star_carrier_comma_not_sliced hid Z vis flip i N F x M G r :
  i < total entry_size vis ->
  over_core (wk (total entry_size vis) Z) (entries (star_comma_sg flip N (var i) F x M G r)) ->
  ~ sliced hid Z vis (entries (star_comma_sg flip N (var i) F x M G r)).
Proof.
  intros inside core sliced.
  destruct flip.
  - discriminate core.
  - inversion sliced; subst; try contradiction.
    eapply (PlacesAmbientCommaShape.sliced_second_carrier_leg_impossible hid Z vis i);
      [exact inside|eassumption].
Qed.

Local Lemma star_carrier_comma_projection_origin hid Z vis flip i N F x M G r q :
  i < total entry_size vis ->
  lies_over hid Z vis (gen (star_comma_sg flip N (var i) F x M G r) 0) q ->
  exists p, lies_over hid Z vis (var i) p /\ fixed_in vis hid N.
Proof.
  intros inside projection.
  remember (gen (star_comma_sg flip N (var i) F x M G r) 0) as S_ eqn:displayed in projection.
  destruct projection as
    [hid Z vis
    |hid Z vis S_ q core fixed_source fixed_q
    |hid Z vis j A found declaration field
    |hid Z vis j F' p family nested
    |hid Z vis E p origin
    |hid Z vis disk_flip S k p nested
    |hid Z vis Q over placed slice
    |hid Z vis flip' g' N' X' C' n' x' p nested side
    |hid Z vis flip' N' X' F' x' M' G' r' p nested fixed].
  - unfold core_at in displayed. rewrite StructureSourceWeakening.core_weakening in displayed.
    pose proof (f_equal (fun t => match t with gen Q _ => length (entries Q) | _ => 0 end) displayed)
      as size. destruct flip; discriminate size.
  - exfalso. apply (star_carrier_comma_not_over_ctx (total entry_size (vis ++ hid)) flip i N F x M G r).
    + rewrite total_entry_size_app. lia.
    + now rewrite <- displayed.
  - discriminate displayed.
  - destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ family) as (v & s & a & -> & _).
    discriminate displayed.
  - exfalso. apply (star_carrier_comma_not_over_ctx _ flip i N F x M G r inside).
    now exists E.
  - destruct disk_flip, flip; discriminate displayed.
  - assert (same : Q = star_comma_sg flip N (var i) F x M G r) by now injection displayed.
    subst Q. exfalso.
    exact (star_carrier_comma_not_sliced hid Z vis flip i N F x M G r inside over slice).
  - destruct flip', flip; discriminate displayed.
  - unfold S_ in displayed. destruct (Bool.bool_dec flip' flip) as [->|opposite].
    + pose proof (f_equal (star_comma_carrier flip) displayed) as carrier.
      rewrite !star_comma_carrier_shape in carrier. injection carrier as <-.
      pose proof (f_equal (star_comma_carrier (negb flip)) displayed) as base.
      rewrite !star_comma_other_leg_shape in base. injection base as <-.
      exists p. exact (conj nested fixed).
    + assert (orientation : flip' = negb flip) by (destruct flip', flip; cbn in *; congruence).
      subst flip'. apply (f_equal (star_comma_carrier flip)) in displayed.
      assert (N' = var i).
      { destruct flip; rewrite star_comma_carrier_shape in displayed.
        - change (Some (unwk 1 (wk 1 N')) = Some (var i)) in displayed.
          now rewrite unwk_wk in displayed; injection displayed.
        - change (Some (unwk 2 (wk 2 N')) = Some (var i)) in displayed.
          now rewrite unwk_wk in displayed; injection displayed. }
      subst N'. exfalso.
      apply (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid i); [|exact fixed].
      rewrite total_entry_size_app. lia.
Qed.

Theorem carrier_star_comma_has_typed_slice_projection Σ Γ hid Z vis flip i N F x M G r q :
  let Q := star_comma_sg flip N (var i) F x M G r in
  let B := core_at vis Z in
  carrier_at vis i ->
  lies_over hid Z vis (gen Q 0) q ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (gen Q 0) star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) B star) ->
  exists p, lies_over hid Z vis (gen Q 0) p /\
    derivable Σ (j_tm (sg_ctx vis ++ Γ) p (maps [gen Q 0] B)).
Proof.
  intros Q B carrier over object base.
  pose proof (carrier_at_inside _ _ carrier) as inside.
  destruct (star_carrier_comma_projection_origin hid Z vis flip i N F x M G r q inside over)
    as (p & source & fixed).
  exists (thenm (gen Q 0) (var i) B (gen Q (comma_leg flip)) p).
  split.
  - exact (lies_star_comma hid Z vis flip N (var i) F x M G r p source fixed).
  - apply thenm_typed; [exact object| |exact base| |].
    + exact (carrier_variable_typed _ _ _ _ carrier (term_context _ _ _ _ object)).
    + exact (star_comma_carrier_leg_typed Σ (sg_ctx vis ++ Γ) flip N (var i) F x M G r object).
    + exact (carrier_slice_projection_typed _ _ _ _ _ _ _ carrier source (term_context _ _ _ _ object)).
Qed.

Theorem from_carrier_has_typed_slice_projection Σ Γ vis hid Z es S_ q :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  from_carrier vis hid (Some Z) es S_ ->
  lies_over hid Z (es ++ vis) S_ q ->
  derivable Σ (j_tm Δ S_ star) ->
  derivable Σ (j_tm Δ B star) ->
  exists p, lies_over hid Z (es ++ vis) S_ p /\
    derivable Σ (j_tm Δ p (maps [S_] B)).
Proof.
  intros B Δ source over object base.
  destruct source as [vis hid bz es i carrier
    |vis hid bz es i N P n x flip g carrier gap N_fixed P_fixed n_fixed
    |vis hid bz es i N F x M G flip r carrier shape N_fixed F_ok G_ok].
  - exists q. split; [exact over|].
    exact (carrier_slice_projection_typed Σ Γ hid Z (es ++ vis) i q
      (CarrierProjectionStep.carrier_at_app es vis i carrier) over (term_context _ _ _ _ object)).
  - exact (carrier_comma_has_typed_slice_projection Σ Γ hid Z (es ++ vis) flip g i N P n x q
      (CarrierProjectionStep.carrier_at_app es vis i carrier) over object base).
  - exact (carrier_star_comma_has_typed_slice_projection Σ Γ hid Z (es ++ vis) flip i N F x M G r q
      (CarrierProjectionStep.carrier_at_app es vis i carrier) over object base).
Qed.

Local Lemma list_projection_formation Σ Γ flip S_ k B p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ (disk k) star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [S_] B)) ->
  derivable Σ (j_tm Γ (list_proj flip S_ k B p) (maps (on_disk flip S_ k) B)).
Proof.
  intros checked source disk_typed base projection. destruct flip; unfold list_proj, on_disk.
  - exact (binary_postcomposition_typed Σ Γ (disk k) S_ S_ B
      (proj2 (disk k) S_) p checked disk_typed source source base
      (proj2_typed Σ Γ (disk k) S_ checked disk_typed source) projection).
  - exact (binary_postcomposition_typed Σ Γ S_ (disk k) S_ B
      (proj1 S_ (disk k)) p checked source disk_typed source base
      (proj1_typed Σ Γ S_ (disk k) checked source disk_typed) projection).
Qed.

(* A last field has exactly one carrier-dependent source, optionally beside
   a disk. Its projection can be chosen with the type of the whole input list. *)
Theorem last_field_has_typed_slice_projection Σ Γ vis hid Z es A r q :
  let B := core_at (es ++ vis) Z in
  let Δ := sg_ctx (es ++ vis) ++ Γ in
  definitions_ok Σ ->
  entry_ok LastOnly vis hid (Some Z) es (field A r) ->
  list_over hid Z (es ++ vis) (fst (base_type A)) q ->
  derivable Σ (j_ctx (sg_ctx (field A r :: (es ++ vis)) ++ Γ)) ->
  derivable Σ (j_tm Δ B star) ->
  exists p, list_over hid Z (es ++ vis) (fst (base_type A)) p /\
    derivable Σ (j_tm Δ p (maps (fst (base_type A)) B)).
Proof.
  intros B Δ checked placed over formed base.
  assert (maps : of_maps A) by now inversion placed.
  pose proof (displayed_field_objects_typed Σ Γ (es ++ vis) A r maps formed) as objects.
  apply Forall_inv_tail in objects.
  destruct (last_field_slice_uses_carrier_source _ _ _ _ _ _ _ placed over)
    as (S_ & original & carrier & source & alternatives).
  assert (S_typed : derivable Σ (j_tm Δ S_ star)).
  { eapply Forall_forall in objects; [exact objects|].
    destruct alternatives as [(shape & _)|(flip & k & shape & _)];
      rewrite shape; [now left|destruct flip; cbn [on_disk In]; auto]. }
  destruct (from_carrier_has_typed_slice_projection Σ Γ vis hid Z es S_ original
    carrier source S_typed base) as (p & source' & typed).
  destruct alternatives as [(shape & _)|(flip & k & shape & _)].
  - exists p. rewrite shape. exact (conj (over_one _ _ _ _ _ source') typed).
  - exists (list_proj flip S_ k B p). rewrite shape. split.
    + exact (over_disk _ _ _ _ _ _ _ source').
    + apply list_projection_formation; [exact checked|exact S_typed| |exact base|exact typed].
      rewrite shape in objects. eapply Forall_forall in objects; [exact objects|].
      destruct flip; cbn [on_disk In]; auto.
Qed.
