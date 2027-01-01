(* Soundness and sufficient fuel for displayed recursive projections. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import FreeVariableTestsCorrect.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders PlacesAmbientSyntax PlacesSound.
From CaTTExp.Facts Require Import PullbackOriginComplete PullbackWitnesses SignatureProjectionTyping SignatureScope SliceWitnesses SourceMap SourceSubstitution StarCommaWitnesses.

Lemma displayed_el_projection_complete source hid Z vis i F p :
  el_of vis i = Some F ->
  source hid Z vis (var i) p = true ->
  displayed_el_projection_b source hid Z vis (fam_total F)
    (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p) = true.
Proof.
  intros family projected. unfold displayed_el_projection_b.
  change (existsb (fun '(j, G) => eqtm (fam_total F) (fam_total G) &&
    eqtm (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p)
      (thenm (fam_total F) (var j) (core_at vis Z) (fam_map G) p) &&
    source hid Z vis (var j) p) (els vis) = true).
  apply existsb_exists. exists (i, F). split; [now apply els_complete|].
  cbn beta iota. repeat rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl).
  exact projected.
Qed.

Lemma displayed_comma_projection_either_complete source hid Z vis P p flip :
  displayed_comma_projection_b source hid Z vis flip P p = true \/
  displayed_star_comma_projection_b source hid Z vis flip P p = true ->
  displayed_comma_projection_either_b source hid Z vis P p = true.
Proof.
  intro chosen. unfold displayed_comma_projection_either_b.
  apply existsb_exists. exists flip. split; [destruct flip; cbn; auto|now apply placement_if_or_true].
Qed.

Local Lemma disk_lift_source_candidate_exact flip S_ k C p :
  disk_lift_source_candidate (disk_proj flip S_ k C p) = Some p.
Proof.
  unfold disk_proj, disk_lift_source_candidate, list_proj.
  change (nth_error (displayed_coherence_args (term (postc
    (map_cel (on_disk flip S_ k) S_
      (if flip then proj2 (disk k) S_ else proj1 S_ (disk k))) C p))) 0 = Some p).
  apply postcomposition_argument_exact.
Qed.

Local Lemma displayed_disk_projection_at_complete source hid Z vis flip P S_ k p :
  gen P 0 = with_disk flip S_ k ->
  source hid Z vis S_ p = true ->
  displayed_disk_projection_at_b source hid Z vis flip P S_ (disk k)
    (disk_proj flip S_ k (core_at vis Z) p) = true.
Proof.
  intros object checked.
  destruct (SliceWitnesses.disk_entry_count k) as (Q & disk_eq & width).
  assert (dimension : (length (entries Q) - 1) / 2 = k).
  { rewrite width. replace (2 * k + 2 - 1) with (1 + k * 2) by lia.
    rewrite Nat.div_add by lia. reflexivity. }
  rewrite disk_eq at 1.
  unfold displayed_disk_projection_at_b. rewrite disk_lift_source_candidate_exact, dimension.
  apply placement_if_and_true. split; [|exact checked].
  apply placement_if_and_true. split; apply eqtm_eq; [exact object|reflexivity].
Qed.

Lemma displayed_disk_projection_complete source hid Z vis (flip : bool) S_ k p :
  let P := if flip then tensor_sg (disk k) S_ else tensor_sg S_ (disk k) in
  source hid Z vis S_ p = true ->
  displayed_disk_projection_b source hid Z vis P (disk_proj flip S_ k (core_at vis Z) p) = true.
Proof.
  intros P checked. unfold displayed_disk_projection_b.
  destruct flip.
  - change (displayed_disk_projection_at_b source hid Z vis false P
      (unwk 1 (wk 1 (disk k))) (unwk 1 (wk 1 S_)) (disk_proj true S_ k (core_at vis Z) p) ||
      displayed_disk_projection_at_b source hid Z vis true P
      (unwk 1 (wk 1 S_)) (unwk 1 (wk 1 (disk k))) (disk_proj true S_ k (core_at vis Z) p) = true).
    rewrite !unwk_wk. apply placement_if_or_true. right.
    now apply displayed_disk_projection_at_complete.
  - change (displayed_disk_projection_at_b source hid Z vis false P
      (unwk 1 (wk 1 S_)) (unwk 1 (wk 1 (disk k))) (disk_proj false S_ k (core_at vis Z) p) ||
      displayed_disk_projection_at_b source hid Z vis true P
      (unwk 1 (wk 1 (disk k))) (unwk 1 (wk 1 S_)) (disk_proj false S_ k (core_at vis Z) p) = true).
    rewrite !unwk_wk. apply placement_if_or_true. left.
    now apply displayed_disk_projection_at_complete.
Qed.

Corollary recursive_demanded_projection_recovers_value previous hid Z vis w :
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w -> val_source w = core Z ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
  recursive_demanded_projection fuel previous hid Z vis
    (wk (total entry_size vis) (val_total w)) (wk (total entry_size vis) (val_map w)) = true.
Proof.
  intros sound placed source checked.
  destruct (recover_displayed_value_origin_uniform hid Z w placed) as [bound accepted].
  exists bound. intros fuel enough.
  pose proof (accepted fuel previous enough checked) as found. rewrite source in found.
  unfold recover_family_origin in found. apply placement_if_or_true in found as [ambient|displayed].
  - apply placement_if_and_true in ambient as [source_total map].
    apply placement_if_and_true in source_total as [base ambient_total].
    assert (checked_ambient : raw_ambient_projection_b hid Z vis
      (wk (total entry_size vis) (val_total w)) (wk (total entry_size vis) (val_map w)) = true).
    { unfold raw_ambient_projection_b, fixed_in_b. rewrite base.
      apply placement_if_and_true. split; now apply over_last_ambient_weakening. }
    all: destruct fuel; cbn [recursive_demanded_projection]; apply placement_if_or_true; left;
      unfold direct_demanded_projection, demanded_projection; now rewrite checked_ambient.
  - destruct fuel; cbn [recursive_demanded_projection]; apply placement_if_or_true; right;
      apply placement_if_or_true; left; now apply demanded_value_projection_checks_origin.
Qed.

Corollary recursive_demanded_projection_recovers_slice_origin previous hid Z vis E p :
  slice_value_origin hid Z (core Z) E p ->
  (forall Y P, star_term [] hid (Some Z) (structure Y P) ->
    check_term previous [] hid (Some Z) (structure Y P) = true) ->
  exists bound, forall fuel, bound <= fuel ->
    recursive_demanded_projection fuel previous hid Z vis
      (wk (total entry_size vis) E) (wk (total entry_size vis) p) = true.
Proof.
  intros origin structures.
  destruct (recover_slice_value_origin_complete previous hid Z (core Z) E p origin structures)
    as (bound & recovered).
  exists bound. intros [|fuel] enough; cbn [recursive_demanded_projection];
    apply placement_if_or_true; right; apply placement_if_or_true; left;
    apply demanded_value_projection_checks_origin; now apply recovered.
Qed.

(* Provenance whose recursive projections are displayed in the source
   or in the demand. Pulled values and nested structures are separate. *)
Inductive displayed_projection_origin hid Z vis : tm -> tm -> Prop :=
| origin_core :
    displayed_projection_origin hid Z vis (core_at vis Z) (id_ob (core_at vis Z))
| origin_fixed S_ p :
    over_ctx (total entry_size hid) (core Z) ->
    fixed_in vis hid S_ -> fixed_in vis hid p ->
    displayed_projection_origin hid Z vis S_ p
| origin_carrier i p :
    carrier_at vis i -> lies_over hid Z vis (var i) p ->
    displayed_projection_origin hid Z vis (var i) p
| origin_el i F p :
    el_of vis i = Some F -> displayed_projection_origin hid Z vis (var i) p ->
    displayed_projection_origin hid Z vis (fam_total F)
      (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p)
| origin_disk flip S_ k p :
    displayed_projection_origin hid Z vis S_ p ->
    displayed_projection_origin hid Z vis (with_disk flip S_ k)
      (disk_proj flip S_ k (core_at vis Z) p)
| origin_fixed_comma flip g N X Q a x p :
    fixed_in vis hid N -> fixed_in vis hid Q -> fixed_in vis hid a ->
    displayed_projection_origin hid Z vis X p ->
    let P := comma_ob_sg flip g N X Q a x in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p)
| origin_fibre_comma flip g N X a p :
    displayed_projection_origin hid Z vis X p ->
    displayed_projection_origin hid Z vis N a ->
    let C := core_at vis Z in let P := comma_ob_sg flip g N X C a p in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X C (gen P (comma_leg flip)) p)
| origin_star_comma flip N X F x M G r p :
    fixed_in vis hid N -> displayed_projection_origin hid Z vis X p ->
    let P := star_comma_sg flip N X F x M G r in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p).

Local Lemma recursive_demanded_projection_direct previous fuel hid Z vis S_ p :
  direct_demanded_projection previous hid Z vis S_ p = true ->
  recursive_demanded_projection fuel previous hid Z vis S_ p = true.
Proof. destruct fuel; cbn [recursive_demanded_projection]; now intros ->. Qed.

Corollary recursive_demanded_projection_recovers_structure previous fuel hid Z vis P :
  over_core (wk (total entry_size vis) Z) (entries P) ->
  check_placed previous (mode_of P) vis hid (Some Z) P = true ->
  check_sliced previous hid Z vis (entries P) = true ->
  recursive_demanded_projection fuel previous hid Z vis (gen P 0) (gen P 1) = true.
Proof.
  intros base placement slice. apply recursive_demanded_projection_direct.
  unfold direct_demanded_projection. do 2 (apply placement_if_or_true; right).
  unfold structure_projection_b.
  apply over_core_b_iff in base.
  now rewrite base, placement, slice, (Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Lemma recursive_demanded_projection_disk previous fuel hid Z vis flip S_ k p :
  recursive_demanded_projection fuel previous hid Z vis S_ p = true ->
  recursive_demanded_projection (S fuel) previous hid Z vis
    (with_disk flip S_ k) (disk_proj flip S_ k (core_at vis Z) p) = true.
Proof.
  intro inner.
  assert (disk_case : forall P,
    displayed_disk_projection_b (recursive_demanded_projection fuel previous)
      hid Z vis P (disk_proj flip S_ k (core_at vis Z) p) = true ->
    displayed_projection_step (recursive_demanded_projection fuel previous)
      hid Z vis (gen P 0) (disk_proj flip S_ k (core_at vis Z) p) = true).
  { intros P checked. unfold displayed_projection_step.
    do 2 (apply placement_if_or_true; right). exact checked. }
  cbn [recursive_demanded_projection]. do 2 (apply placement_if_or_true; right).
  destruct flip; apply disk_case.
  - exact (displayed_disk_projection_complete _ hid Z vis true S_ k p inner).
  - exact (displayed_disk_projection_complete _ hid Z vis false S_ k p inner).
Qed.

Theorem recursive_demanded_projection_complete previous hid Z vis S_ p :
  displayed_projection_origin hid Z vis S_ p ->
  exists bound, forall fuel, bound <= fuel ->
    recursive_demanded_projection fuel previous hid Z vis S_ p = true.
Proof.
  intros origin. induction origin as
    [|S_ p base source projection|i p carrier raw|i F p family source [bound source_ok]
    |flip S_ k p source [bound source_ok]
    |flip g N X Q a x p N_fixed Q_fixed a_fixed source [bound source_ok]
    |flip g N X a p source [source_bound source_ok] leg [leg_bound leg_ok]
    |flip N X F x M G r p fixed source [bound source_ok]].
  - exists 0. intros fuel _.
    apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection. apply placement_if_or_true. right.
    apply placement_if_or_true. left. apply placement_if_and_true. split; apply eqtm_eq; reflexivity.
  - exists 0. intros fuel _. apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection, demanded_projection.
    do 2 (apply placement_if_or_true; left).
    apply raw_ambient_projection_iff. now repeat split.
  - exists 0. intros fuel _.
    apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection. apply placement_if_or_true. right.
    apply placement_if_or_true. right.
    rewrite (Logic.proj2 (slice_carrier_projection_iff hid Z vis i p carrier) raw).
    now apply eqtm_eq.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply placement_if_or_true. right.
    apply placement_if_or_true. right. apply placement_if_or_true. left. apply displayed_el_projection_complete; [exact family|].
    apply source_ok. lia.
  - exists (S bound). intros [|fuel] enough; [lia|].
    pose proof (source_ok fuel ltac:(lia)) as inner.
    now apply recursive_demanded_projection_disk.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply placement_if_or_true. right.
    do 2 (apply placement_if_or_true; right). apply placement_if_or_true. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete.
    + apply source_ok. lia.
    + left. now repeat split.
  - exists (S (Nat.max source_bound leg_bound)). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply placement_if_or_true. right.
    do 2 (apply placement_if_or_true; right). apply placement_if_or_true. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete.
    + apply source_ok. lia.
    + right. repeat split. apply leg_ok. lia.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply placement_if_or_true. right.
    do 2 (apply placement_if_or_true; right). apply placement_if_or_true. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    right. apply displayed_star_comma_projection_complete; [|exact fixed].
    apply source_ok. lia.
Qed.

Local Lemma weaken_ambient_projection_term hid vis t :
  over_ctx (total entry_size hid) t ->
  fixed_in vis hid (wk (total entry_size vis) t).
Proof.
  intros [u <-]. exists u. now rewrite wk_add, PlacesAmbientSyntax.total_entry_size_app.
Qed.

(* A family over the ambient context gives the fixed source and map
   directly. Any other family data are irrelevant to the projection. *)
Lemma ambient_itself_projection_is_raw hid Z vis v side G :
  star_term [] hid (Some Z) (itself (core Z) (Fam v side G)) ->
  lies_over hid Z vis
    (wk (total entry_size vis) (part_of G 0))
    (wk (total entry_size vis) (part_of G 1)).
Proof.
  intro placed.
  assert (family : family_ok [] hid (Some Z) (core Z) (Fam v side G))
    by now inversion placed.
  inversion family as [vis' hid' bz N v' side' G' base parts size| |]; subst; try discriminate.
  rewrite Forall_forall in parts.
  apply lies_fixed; [exact base| |];
    apply weaken_ambient_projection_term, parts, nth_In; unfold part_of, fib_size in *; lia.
Qed.

(* A direct Val wrapper has no effect on the displayed total and map.
   At an empty visible prefix it also preserves placement over the core. *)
Lemma itself_val_over_core_iff hid Z w :
  star_term [] hid (Some Z) (itself (core Z) (Val w)) <->
  star_term [] hid (Some Z) w /\ val_source w = core Z.
Proof.
  split.
  - intro placed.
    assert (family : family_ok [] hid (Some Z) (core Z) (Val w))
      by now inversion placed.
    inversion family; subst; try discriminate.
    unfold k. cbn [total].
    rewrite SignatureScope.wk_value_zero, wk_zero.
    split; [assumption|reflexivity].
  - intros [placed source].
    apply itself_ok.
    pose proof (family_value [] hid (Some Z) w ltac:(discriminate) placed) as family.
    cbn [total] in family. rewrite wk_zero, SignatureScope.wk_value_zero, source in family.
    exact family.
Qed.

Local Lemma fixed_step_checks_value_total previous fuel hid Z vis E :
  checked_value_total_b fuel previous hid Z E = true ->
  fixed_step previous fuel vis hid (Some Z) (wk (total entry_size vis) E) = true.
Proof.
  intro total. rewrite fixed_step_eq. apply placement_if_or_true. right.
  apply placement_if_and_true. split.
  - apply over_last_iff. now exists E.
  - rewrite unwk_wk. now apply placement_if_or_true; right.
Qed.

Theorem fixed_b_eventually_recovers_pullback hid Z vis X f N F :
  let w := pulled X f N F in
  star_term [] hid (Some Z) w ->
  (exists bound, forall fuel, bound <= fuel -> value_origins_checked (checks_at fuel) hid Z w) ->
  exists bound, forall fuel, bound <= fuel ->
    fixed_b fuel vis hid (Some Z) (wk (total entry_size vis) (val_total w)) = true.
Proof.
  intros w placed (structure_bound & structures).
  destruct (checked_value_total_pullback_cutoff hid Z X f N F placed)
    as (search_bound & accepted).
  exists (S (Nat.max structure_bound search_bound)). intros [|fuel] enough; [lia|].
  change (fixed_step (checks_at fuel) fuel vis hid (Some Z)
    (wk (total entry_size vis) (val_total w)) = true).
  apply fixed_step_checks_value_total.
  apply accepted; [lia|apply checks_at_sound|apply structures; lia].
Qed.

Theorem fixed_b_eventually_recovers_structure hid Z vis Y P :
  over_core Y (entries P) ->
  (exists bound, forall fuel, bound <= fuel ->
    term_b fuel [] hid (Some Z) (structure Y P) = true) ->
  exists bound, forall fuel, bound <= fuel ->
    fixed_b fuel vis hid (Some Z) (wk (total entry_size vis) (gen P 0)) = true.
Proof.
  intros base (bound & structures).
  exists (S bound). intros [|fuel] enough; [lia|].
  change (fixed_step (checks_at fuel) fuel vis hid (Some Z)
    (wk (total entry_size vis) (gen P 0)) = true).
  apply fixed_step_checks_value_total.
  apply checked_value_total_recovers_structure with (Y := Y); [exact base|].
  apply structures. lia.
Qed.

Local Lemma ordinary_from_step_checks_map previous fuel hid Z vis es flip g i E N p x :
  carrier_at es i -> g <= 1 ->
  check_fixed previous (es ++ vis) hid (Some Z) E = true ->
  check_fixed previous (es ++ vis) hid (Some Z) N = true ->
  (over_last (total entry_size (es ++ vis ++ hid)) p ||
    displayed_fixed_value_map_b fuel previous hid Z (es ++ vis) E N p) = true ->
  from_step previous fuel vis hid (Some Z) es (gen (comma_ob_sg flip g E (var i) N p x) 0) = true.
Proof.
  intros carrier gap E_fixed N_fixed map.
  cbn [from_step]. apply placement_if_or_true. left. apply existsb_exists.
  exists flip. split; [destruct flip; cbn; auto|].
  rewrite SliceWitnesses.comma_args_complete.
  apply is_carrier_iff in carrier. apply Nat.leb_le in gap.
  now rewrite carrier, gap, E_fixed, N_fixed.
Qed.

Theorem ordinary_from_b_eventually_recovers_value hid Z vis es w flip g i x :
  let visible := es ++ vis in let width := total entry_size visible in
  let E := wk width (val_total w) in let N := wk width (val_source w) in
  let p := wk width (val_map w) in
  carrier_at es i -> g <= 1 -> star_term [] hid (Some Z) w ->
  (exists bound, forall fuel, bound <= fuel -> value_origins_checked (checks_at fuel) hid Z w) ->
  (exists bound, forall fuel, bound <= fuel -> fixed_b fuel visible hid (Some Z) E = true) ->
  (exists bound, forall fuel, bound <= fuel -> fixed_b fuel visible hid (Some Z) N = true) ->
  exists bound, forall fuel, bound <= fuel ->
    from_b fuel vis hid (Some Z) es (gen (comma_ob_sg flip g E (var i) N p x) 0) = true.
Proof.
  intros visible width E N p carrier gap placed
    (structure_bound & structures) (total_bound & E_fixed) (source_bound & N_fixed).
  destruct (displayed_fixed_value_map_cutoff hid Z visible w placed)
    as (search_bound & accepted).
  exists (S (Nat.max search_bound (Nat.max structure_bound (Nat.max total_bound source_bound)))).
  intros [|fuel] enough; [lia|].
  change (from_step (checks_at fuel) fuel vis hid (Some Z) es
    (gen (comma_ob_sg flip g E (var i) N p x) 0) = true).
  apply ordinary_from_step_checks_map; try assumption.
  - apply E_fixed. lia.
  - apply N_fixed. lia.
  - replace (es ++ vis ++ hid) with ((es ++ vis) ++ hid) by now rewrite app_assoc.
    apply accepted; [lia|apply structures; lia].
Qed.

Corollary fixed_step_recovers_pullback previous hid Z vis X f N F :
  let w := pulled X f N F in
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
    fixed_step previous fuel vis hid (Some Z) (wk (total entry_size vis) (val_total w)) = true.
Proof.
  intros w sound placed checked.
  destruct (checked_value_total_recovers_pullback previous hid Z X f N F sound placed checked)
    as (bound & eventually).
  exists bound. intros fuel enough.
  apply fixed_step_checks_value_total. now apply eventually.
Qed.

Theorem ordinary_from_step_recovers_value previous hid Z vis es w flip g i x :
  let visible := es ++ vis in let width := total entry_size visible in
  let E := wk width (val_total w) in let N := wk width (val_source w) in
  let p := wk width (val_map w) in
  signature_checks_sound previous ->
  carrier_at es i -> g <= 1 ->
  star_term [] hid (Some Z) w ->
  value_origins_checked previous hid Z w ->
  check_fixed previous visible hid (Some Z) E = true ->
  check_fixed previous visible hid (Some Z) N = true ->
  exists bound, forall fuel, bound <= fuel ->
    from_step previous fuel vis hid (Some Z) es (gen (comma_ob_sg flip g E (var i) N p x) 0) = true.
Proof.
  intros visible width E N p sound carrier gap placed checked E_fixed N_fixed.
  destruct (displayed_fixed_value_map_cutoff hid Z visible w placed) as (bound & eventually).
  exists bound. intros fuel enough.
  apply ordinary_from_step_checks_map; try assumption.
  replace (es ++ vis ++ hid) with ((es ++ vis) ++ hid) by now rewrite app_assoc.
  now apply eventually.
Qed.
