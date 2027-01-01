(* A production step has one smaller placement budget and a separate
   projection search with that budget. *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import FreeVariableTestsCorrect.
From CaTTExp.Facts Require Import EntryChecks Equality PlaceChecks
  PlacementBaseTransport PlacementCheckSteps PlacementDepth PlacementDepthInterface PlacementSliceBounds
  PlacesAmbientFamilies
  PlacesAmbientSyntax PlacesSound PullbackOriginComplete SideChecks SliceWitnesses
  SourceMap SourceSubstitution.
Import ListNotations.

Local Ltac unfold_placement_fuel :=
  unfold slice_fuel, cov_fuel, fixed_fuel, origin_fuel, placed_fuel,
    entries_fuel, entry_fuel, from_fuel, term_fuel, family_fuel, depth_fuel in *.

Local Ltac placement_fuel_inequality :=
  unfold_placement_fuel;
  cbn [tm_depth entries_depth entry_depth value_depth family_depth] in *;
  try rewrite !sg_entries_depth in *;
  cbn [entries] in *;
  lia.

Section PlacementStep.
Context (n : nat) (previous : placement_bounds_at n)
  (origin : matched_origin_bound).

Local Lemma cov_bound_step vis hid bz t :
  (bz = None -> hid = []) -> cov vis hid bz t -> cov_fuel t <= S n ->
  cov_b (S n) vis hid bz t = true.
Proof.
  intros aligned valid enough.
  change (cov_step (checks_at n) vis hid bz t = true).
  destruct valid as [vis hid bz t fixed|vis hid bz i carrier|
    vis hid bz b P i m carrier index direction based placed].
  - unfold cov_step. apply placement_if_or_true. left.
    apply (bounded_fixed n previous); [exact fixed|placement_fuel_inequality].
  - unfold cov_step. apply placement_if_or_true. right. now apply opt_true_iff.
  - assert (bound : placed_fuel P <= n) by placement_fuel_inequality.
    apply is_carrier_iff in carrier. apply Nat.ltb_lt in index. subst m.
    unfold cov_step, mode_of in *. rewrite index, carrier.
    cbn [andb]. apply placement_if_or_true. right.
    destruct based as [->| ->].
    + apply placement_if_or_true. left. exact (bounded_placed n previous _ _ _ _ _ aligned placed bound).
    + assert (empty : hid = []) by now apply aligned. subst hid.
      apply placement_if_or_true. right.
      apply (bounded_placed n previous); [discriminate| |exact bound].
      now apply placed_retarget_empty_hidden with (bz := b).
Qed.

Local Lemma fixed_bound_step vis hid bz t :
  fixed vis hid bz t -> fixed_fuel t <= S n -> fixed_b (S n) vis hid bz t = true.
Proof.
  intros valid enough. change (fixed_step (checks_at n) n vis hid bz t = true).
  destruct valid as [vis hid bz t ambient |vis hid Z N E p source|vis hid Z].
  - rewrite fixed_step_eq. apply placement_if_or_true. left. now apply over_last_iff.
  - rewrite fixed_step_eq. apply placement_if_or_true. right. apply placement_if_and_true. split.
    + apply over_last_iff. now exists E.
    + rewrite unwk_wk. apply placement_if_or_true. right.
      eapply checked_value_total_checks_origin; [apply checks_at_sound|].
      eapply (origin n previous); [exact source|].
      unfold fixed_fuel in enough. rewrite tm_depth_wk in enough. placement_fuel_inequality.
  - rewrite fixed_step_eq. apply placement_if_or_true. right. apply placement_if_and_true. split.
    + apply over_last_iff. now exists (core Z).
    + rewrite unwk_wk. apply placement_if_or_true. left. now apply eqtm_eq.
Qed.

Local Lemma placed_bound_step m vis hid bz P :
  (bz = None -> hid = []) -> placed m vis hid bz P -> placed_fuel P <= S n ->
  placed_b (S n) m vis hid bz P = true.
Proof.
  intros aligned valid enough. destruct valid as [m vis hid bz [d es] valid full closed].
  change (placed_step (checks_at n) m vis hid bz (Sg d es) = true).
  unfold placed_step. cbn [entries]. repeat (rewrite placement_if_and_true || rewrite andb_true_iff).
  split; [split|now apply PlacementCheckSteps.closed_b_complete].
  - apply (bounded_entries n previous); try assumption. placement_fuel_inequality.
  - eapply PlacementCheckSteps.forallb_complete; [|exact full].
    intros; now apply PlacementCheckSteps.full_entry_b_complete.
Qed.

Local Lemma entries_bound_step m vis hid bz es :
  (bz = None -> hid = []) -> all_entries m vis hid bz es -> entries_fuel es <= S n ->
  entries_b (S n) m vis hid bz es = true.
Proof.
  intros aligned valid enough. destruct valid as [m vis hid bz|m vis hid bz e es tail head]; [reflexivity|].
  change (entries_b n m vis hid bz es && entry_b n m vis hid bz es e = true).
  apply placement_if_and_true. split.
  - apply (bounded_entries n previous); try assumption. placement_fuel_inequality.
  - apply (bounded_entry n previous); try assumption. placement_fuel_inequality.
Qed.

Local Lemma term_bound_step vis hid bz w :
  (bz = None -> hid = []) -> star_term vis hid bz w -> term_fuel w <= S n ->
  term_b (S n) vis hid bz w = true.
Proof.
  intros aligned valid enough. destruct valid as [vis hid bz X f N F valid |vis hid bz N F valid |
    vis hid bz X P m mode base placed over slice].
  - apply (bounded_family n previous); try assumption. placement_fuel_inequality.
  - apply (bounded_family n previous); try assumption. placement_fuel_inequality.
  - subst m.
    change (term_step (checks_at n) vis hid bz (structure X P) = true).
    cbn [term_step]. repeat (rewrite placement_if_and_true || rewrite andb_true_iff).
    split; [split; [split|now apply over_core_b_iff]|].
    + apply placement_if_or_true. destruct base as [covariance|same].
      * left. apply (bounded_cov n previous); try assumption. placement_fuel_inequality.
      * right. destruct bz; [|discriminate]. injection same as <-. now apply eqtm_eq.
    + apply (bounded_placed n previous); [discriminate|exact placed|placement_fuel_inequality].
    + eapply (bounded_slice n previous) with (m := mode_of P).
      * unfold mode_of. now destruct (dir_of P); auto.
      * now inversion placed.
      * exact slice.
      * destruct P; placement_fuel_inequality.
Qed.

Local Lemma family_bound_step vis hid bz N F :
  (bz = None -> hid = []) -> family_ok vis hid bz N F -> family_fuel F <= S n ->
  family_b (S n) vis hid bz N F = true.
Proof.
  intros aligned valid enough.
  change (family_step (checks_at n) vis hid bz N F = true).
  destruct valid as [vis hid bz N v s G ambient data width |vis hid bz i F lookup|
    vis hid bz w present term].
  - cbn [family_step]. apply placement_if_or_true. left.
    rewrite (Logic.proj2 (over_last_iff _ _) ambient), width, Nat.eqb_refl.
    cbn [andb]. placement_booleans. rewrite andb_true_r.
    eapply PlacementCheckSteps.forallb_complete; [|exact data].
    intros; now apply over_last_iff.
  - destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ lookup) as (v & s & G & -> & _).
    cbn [family_step]. apply placement_if_or_true. right. rewrite lookup. now apply eqfam_eq.
  - destruct bz as [Z|]; [|contradiction].
    unfold family_step, wkv. rewrite PlacementCheckSteps.value_unweaken_weaken.
    rewrite (Logic.proj2 (eqvalue_eq _ _) eq_refl).
    change (wk_value (total entry_size vis) w) with (wkv (total entry_size vis) w).
    rewrite (PlaceChecks.val_source_wkv _ _ _ _ _ term), (Logic.proj2 (eqtm_eq _ _) eq_refl).
    cbn [andb]. apply (bounded_term n previous); [discriminate|exact term|].
    unfold family_fuel in enough. cbn [family_depth] in enough.
    rewrite value_depth_wkv in enough. placement_fuel_inequality.
Qed.

Local Lemma between_bounds vis hid bz m es Xs Z :
  (bz = None -> hid = []) -> between m vis hid bz es Xs Z ->
  (forall t, In t Xs -> cov_fuel t <= n) -> cov_fuel Z <= n ->
  PlacementCheckSteps.between_b (checks_at n) m vis hid bz es Xs Z = true.
Proof.
  intros aligned valid source_bounds target_bound.
  destruct valid as [m vis hid bz es Xs Z -> sources target nontotal |
    m vis hid bz es Xs i -> sources carrier |
    m vis hid bz es Ks X Ks' Z -> before source after target nontotal].
  - cbn [PlacementCheckSteps.between_b]. rewrite !andb_true_iff.
    split; [split|now apply PlacementCheckSteps.not_total_b_complete].
    + apply forallb_forall. intros t member. apply (bounded_cov n previous); [exact aligned| |now apply source_bounds].
      exact (Logic.proj1 (Forall_forall _ _) sources t member).
    + now apply (bounded_cov n previous).
  - cbn [PlacementCheckSteps.between_b]. apply placement_if_and_true. split.
    + apply forallb_forall. intros t member. apply (bounded_cov n previous); [exact aligned| |now apply source_bounds].
      exact (Logic.proj1 (Forall_forall _ _) sources t member).
    + now apply is_carrier_iff.
  - cbn [PlacementCheckSteps.between_b]. rewrite !andb_true_iff.
    split; [split|].
    + now apply (bounded_cov n previous).
    + now apply PlacementCheckSteps.not_total_b_complete.
    + apply PlacementCheckSteps.selected_source.
      * apply (bounded_from n previous); try assumption.
        assert (bound : cov_fuel X <= n).
        { apply source_bounds, in_or_app. right. now left. }
        placement_fuel_inequality.
      * apply forallb_forall. intros t member.
        apply (bounded_fixed n previous).
        -- exact (Logic.proj1 (Forall_forall _ _) before t member).
        -- assert (bound : cov_fuel t <= n) by (apply source_bounds, in_or_app; now left).
           placement_fuel_inequality.
      * apply forallb_forall. intros t member.
        apply (bounded_fixed n previous).
        -- exact (Logic.proj1 (Forall_forall _ _) after t member).
        -- assert (bound : cov_fuel t <= n) by (apply source_bounds, in_or_app; right; now right).
           placement_fuel_inequality.
Qed.

Local Lemma entry_bound_step m vis hid bz es e :
  (bz = None -> hid = []) -> entry_ok m vis hid bz es e -> entry_fuel e <= S n ->
  entry_b (S n) m vis hid bz es e = true.
Proof.
  intros aligned valid enough. change (entry_step (checks_at n) m vis hid bz es e = true).
  destruct valid as
    [m vis hid bz es closed
    |m vis hid bz es B mode fixed
    |m vis hid bz es v s mode shape
    |m vis hid bz es A r closed maps records sides target
    |m vis hid bz es A r w mode projection earlier
    |m vis hid bz es w r X v s G mode earlier alone declaration term signs record
    |m vis hid bz es w c i r k g A t u v s G mode earlier alone declaration family gap arity record
    |m vis hid bz es k F G r bs mode closed Fterm Gterm source signs last other target boundaries record
    |vis hid bz es w r X v s G earlier alone declaration term signs record
    |vis hid bz es w r k g A t u v s G earlier alone declaration family gap record
    |vis hid bz es F G r bs closed Fterm Gterm source signs cov_source cov_target record].
  - now apply PlacementCheckSteps.closed_b_complete.
  - cbn [entry_step]. rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode).
    apply (bounded_fixed n previous); [exact fixed|placement_fuel_inequality].
  - cbn [entry_step]. rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode).
    destruct es as [|[] es]; try contradiction; [reflexivity|]. now apply opt_true_iff.
  - destruct (base_type_depth A) as [source_depth target_depth].
    destruct (base_type A) as [Xs Z] eqn:boundary; cbn [fst snd] in *.
    assert (accepted : PlacementCheckSteps.between_b (checks_at n) m vis hid bz es Xs Z = true).
    { apply between_bounds; try assumption.
      - intros t member. pose proof (max_depth_member tm_depth _ _ member). placement_fuel_inequality.
      - placement_fuel_inequality. }
    cbn [entry_step]. rewrite boundary, (PlacementCheckSteps.closed_b_complete _ closed),
      (PlacementCheckSteps.of_maps_b_complete _ maps),
      (PlacementCheckSteps.recorded_list_complete _ _ _ records).
    destruct (el_of es (target_of A)) as [fam|] eqn:family; [|exact accepted].
    assert (present : Some fam <> None) by discriminate.
    destruct (target present) as [star width]. rewrite (PlacementCheckSteps.star_type_b_complete _ star), width, Nat.eqb_refl.
    unfold PlacementCheckSteps.between_b in accepted. now rewrite width in accepted.
  - cbn [entry_step].
    rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode), (Logic.proj2 (over_last_iff _ _) earlier).
    now apply opt_true_iff.
  - cbn [entry_step]. rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode),
      (PlacementCheckSteps.value_over_last_complete _ _ earlier),
      (PlacementCheckSteps.alone_complete _ alone).
    cbn [andb]. eapply PlacementCheckSteps.value_fits_step_complete; try eassumption.
    apply (bounded_term n previous); try assumption. placement_fuel_inequality.
  - cbn [entry_step]. rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode),
      (PlacementCheckSteps.alone_complete _ alone).
    assert (past : forallb (over_last (from_declaration es)) (w :: c :: i) = true).
    { eapply PlacementCheckSteps.forallb_complete; [|exact earlier]. intros; now apply over_last_iff. }
    rewrite past. cbn [andb]. eapply PlacementCheckSteps.cell_fits_complete; try eassumption.
    now intros i' [= <-].
  - assert (left : term_b n (es ++ vis) hid bz F = true)
      by (apply (bounded_term n previous); try assumption; placement_fuel_inequality).
    assert (right : term_b n (es ++ vis) hid bz G = true)
      by (apply (bounded_term n previous); try assumption; placement_fuel_inequality).
    assert (bound : cov_fuel (val_source F) <= n)
      by (pose proof (value_source_depth F); placement_fuel_inequality).
    assert (source_ok : (if mode_eqb m LastOnly then from_b n vis hid bz es (val_source F)
      else cov_b n (es ++ vis) hid bz (val_source F)) = true).
    { destruct m; [contradiction| |].
      - apply (bounded_from n previous); [exact aligned|now apply last|placement_fuel_inequality].
      - apply (bounded_cov n previous); [exact aligned|now apply other|exact bound]. }
    assert (target_ok : cov_b n (es ++ vis) [] bz (val_total (snd (star_ends F G))) = true).
    { apply (bounded_cov n previous); [intros; reflexivity|exact target|].
      pose proof (value_total_depth F). pose proof (value_total_depth G).
      unfold star_ends. destruct (star_sign F G); cbn [snd]; placement_fuel_inequality. }
    cbn [entry_step]. rewrite (PlacementCheckSteps.mode_neq_complete _ _ mode),
      (PlacementCheckSteps.star_fits_step_complete _ _ _ _ _ _ _ closed left right source signs).
    unfold cov_b, from_b in source_ok, target_ok. rewrite source_ok, target_ok,
      (Logic.proj2 (recorded_b_iff _ _ _) record), !andb_true_l, andb_true_r.
    now apply EntryChecks.star_cell_faces_iff.
  - cbn [entry_step mode_eqb]. rewrite (PlacementCheckSteps.value_over_last_complete _ _ earlier),
      (PlacementCheckSteps.alone_complete _ alone).
    cbn [andb]. eapply PlacementCheckSteps.value_fits_step_complete; try eassumption.
    apply (bounded_term n previous); try assumption. placement_fuel_inequality.
  - cbn [entry_step mode_eqb]. rewrite (Logic.proj2 (over_last_iff _ _) earlier),
      (PlacementCheckSteps.alone_complete _ alone).
    cbn [andb]. eapply PlacementCheckSteps.cell_fits_complete; try eassumption. discriminate.
  - assert (left : term_b n (es ++ vis) hid bz F = true)
      by (apply (bounded_term n previous); try assumption; placement_fuel_inequality).
    assert (right : term_b n (es ++ vis) hid bz G = true)
      by (apply (bounded_term n previous); try assumption; placement_fuel_inequality).
    assert (source_ok : cov_b n (es ++ vis) hid bz (val_source F) = true)
      by (apply (bounded_cov n previous); try assumption; pose proof (value_source_depth F); placement_fuel_inequality).
    assert (target_ok : cov_b n (es ++ vis) [] bz (val_total (snd (star_ends F G))) = true).
    { apply (bounded_cov n previous); [intros; reflexivity|exact cov_target|].
      pose proof (value_total_depth F). pose proof (value_total_depth G).
      unfold star_ends. destruct (star_sign F G); cbn [snd]; placement_fuel_inequality. }
    cbn [entry_step mode_eqb]. rewrite
      (PlacementCheckSteps.star_fits_step_complete _ _ _ _ _ _ _ closed left right source signs).
    unfold cov_b in source_ok, target_ok.
    now rewrite source_ok, target_ok, (Logic.proj2 (recorded_b_iff _ _ _) record).
Qed.


Local Lemma fixed_map_bound vis hid bz es N P p :
  fixed_map (es ++ vis) hid bz N P p -> origin_fuel N <= n ->
  (over_last (total entry_size (es ++ vis ++ hid)) p ||
  match bz with
  | Some Z => displayed_fixed_value_map_b n (checks_at n) hid Z (es ++ vis) N P p
  | None => false
  end) = true.
Proof.
  intros valid enough. inversion valid; subst.
  - apply placement_if_or_true. left. apply over_last_iff. now rewrite app_assoc.
  - apply placement_if_or_true. right. apply displayed_fixed_value_map_checks_origin.
    eapply (origin n previous); [eassumption|].
    unfold origin_fuel in *. now rewrite tm_depth_wk in enough.
Qed.

Local Lemma from_bound_step vis hid bz es t :
  (bz = None -> hid = []) -> from_carrier vis hid bz es t -> from_fuel t <= S n ->
  from_b (S n) vis hid bz es t = true.
Proof.
  intros aligned valid enough.
  change (from_step (checks_at n) n vis hid bz es t = true).
  destruct valid as [vis hid bz es i carrier|
    vis hid bz es i N P p x flip g carrier gap fixedN fixedP map|
    vis hid bz es i N F x M G flip r carrier absent fixedN familyF familyG].
  - now apply is_carrier_iff.
  - pose proof (ordinary_comma_depth flip g N (var i) P p x) as (N_depth & _ & P_depth & _).
    assert (N_ok : fixed_b n (es ++ vis) hid bz N = true)
      by (apply (bounded_fixed n previous); [exact fixedN|placement_fuel_inequality]).
    assert (P_ok : fixed_b n (es ++ vis) hid bz P = true)
      by (apply (bounded_fixed n previous); [exact fixedP|placement_fuel_inequality]).
    pose proof (fixed_map_bound _ _ _ _ _ _ _ map ltac:(placement_fuel_inequality)) as map_ok.
    cbn [from_step]. apply placement_if_or_true. left.
    apply existsb_exists. exists flip. split; [destruct flip; cbn; auto|].
    rewrite SliceWitnesses.comma_args_complete.
    apply is_carrier_iff in carrier. apply Nat.leb_le in gap.
    unfold fixed_b in N_ok, P_ok. now rewrite carrier, gap, N_ok, P_ok.
  - pose proof (star_comma_depth flip N (var i) F x M G r) as (N_depth & _ & F_depth & _ & G_depth).
    apply PlacementCheckSteps.star_source_step_complete; try assumption.
    + intros ->. now apply (PlacementCheckSteps.fixed_not_local_carrier vis hid bz es i carrier).
    + apply (bounded_fixed n previous); [exact fixedN|placement_fuel_inequality].
    + apply (bounded_family n previous); try assumption. placement_fuel_inequality.
    + apply (bounded_family n previous); try assumption. placement_fuel_inequality.
Qed.
End PlacementStep.

Theorem placement_bounds_hold :
  matched_origin_bound -> matched_slice_step -> forall n, placement_bounds_at n.
Proof.
  intros origin slice n. induction n as [|n previous].
  - constructor; intros; placement_fuel_inequality.
  - constructor.
    + now apply cov_bound_step.
    + now apply fixed_bound_step.
    + now apply placed_bound_step.
    + now apply entries_bound_step.
    + now apply entry_bound_step.
    + now apply from_bound_step.
    + now apply term_bound_step.
    + now apply family_bound_step.
    + intros. apply (slice n previous m hid Z vis es); assumption.
Qed.

Theorem placement_bounds_complete n : placement_bounds_at n.
Proof.
  exact (placement_bounds_hold matched_origin_bound_holds matched_slice_step_holds n).
Qed.

Definition first_or_last_depth P :=
  first_or_last_placement_fuel placed_fuel (fun P => slice_fuel (entries P)) P.
Definition any_signature_depth P := entries_fuel (entries P).
Theorem first_or_last_b_at_depth P n :
  first_or_last_depth P <= n -> first_or_last_b n P = true <-> first_or_last P.
Proof.
  apply first_or_last_b_spec_at_placement_fuel.
  - intros P' bz fuel placed enough.
    eapply (bounded_placed fuel (placement_bounds_complete fuel)); [intros; reflexivity|exact placed|exact enough].
  - intros P' Z fuel placed _ sliced enough.
    eapply (bounded_slice fuel (placement_bounds_complete fuel)) with (m := mode_of P').
    + unfold mode_of. destruct (dir_of P'); auto.
    + now inversion placed.
    + exact sliced.
    + exact enough.
Qed.

Theorem any_signature_b_at_depth P n :
  any_signature_depth P <= n -> any_signature_b n P = true <-> any_signature P.
Proof.
  apply any_signature_b_spec_at_placement_fuel.
  intros es bz fuel all enough.
  eapply (bounded_entries fuel (placement_bounds_complete fuel)); [intros; reflexivity|exact all|exact enough].
Qed.

(* A successful placement check needs no upper bound on the depth. Try
   a small budget before traversing the full displayed syntax to find one. *)
Local Definition initial_placement_budget := 32.

Definition first_or_last_depth_b P :=
  if first_or_last_b initial_placement_budget P then true
  else first_or_last_b (first_or_last_depth P) P.

Definition any_signature_depth_b P :=
  if any_signature_b initial_placement_budget P then true
  else any_signature_b (any_signature_depth P) P.

Theorem first_or_last_depth_b_spec P :
  first_or_last_depth_b P = true <-> first_or_last P.
Proof.
  unfold first_or_last_depth_b.
  destruct (first_or_last_b initial_placement_budget P) eqn:decided.
  - split; [intros _; now apply first_or_last_b_sound in decided|reflexivity].
  - apply first_or_last_b_at_depth. reflexivity.
Qed.

Theorem any_signature_depth_b_spec P :
  any_signature_depth_b P = true <-> any_signature P.
Proof.
  unfold any_signature_depth_b.
  destruct (any_signature_b initial_placement_budget P) eqn:decided.
  - split; [intros _; now apply any_signature_b_sound in decided|reflexivity].
  - apply any_signature_b_at_depth. reflexivity.
Qed.
