(* Exact demands on variables use the declared carrier companion. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import PlacementDepth PullbackOriginComplete DiskProjectionSubstitution.
From CaTTExp.Facts Require Import DemandedProjectionProvenance Equality
  PlaceChecks PlaceDecoders SliceProjectionSelection SliceWitnesses SourceMap StarCommaWitnesses.

Local Lemma declared_el_carrier vis i F :
  el_of vis i = Some F -> carrier_at vis i.
Proof.
  intro declared. apply is_carrier_iff. unfold el_of in declared. unfold is_carrier.
  destruct (locate vis i) as [[[[later e] older] slot]|]; [|discriminate].
  destruct e; try reflexivity.
  all: destruct later as [|near later]; [discriminate declared|].
  all: destruct near; try discriminate declared.
  all: destruct later as [|other later]; [discriminate declared|].
  all: destruct other; discriminate declared.
Qed.

Local Lemma exact_carrier_demand previous fuel hid Z vis i q :
  carrier_at vis i -> lies_over hid Z vis (var i) q ->
  recursive_demanded_projection fuel previous hid Z vis (var i) q = true.
Proof.
  intros carrier projected. apply DemandedProjectionProvenance.recursive_demanded_projection_direct.
  unfold direct_demanded_projection. apply orb_true_iff. right. apply orb_true_iff. right.
  rewrite (Logic.proj2 (slice_carrier_projection_iff hid Z vis i q carrier) projected).
  now apply eqtm_eq.
Qed.

Local Lemma exact_el_demand previous fuel hid Z vis i F q :
  el_of vis i = Some F -> lies_over hid Z vis (var i) q ->
  recursive_demanded_projection (S fuel) previous hid Z vis (fam_total F)
    (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) q) = true.
Proof.
  intros family projected. cbn [recursive_demanded_projection displayed_projection_step].
  apply orb_true_iff. right. apply orb_true_iff. right. apply orb_true_iff. left.
  apply displayed_el_projection_complete; [exact family|].
  apply exact_carrier_demand; [now apply declared_el_carrier with (F := F)|exact projected].
Qed.

Theorem recover_slice_value_origin_depth :
  forall hid Z N E p, slice_value_origin hid Z N E p ->
  forall previous fuel, tm_depth E <= fuel ->
  (forall Y P, value_depth (structure Y P) <= tm_depth E ->
    star_term [] hid (Some Z) (structure Y P) ->
    check_term previous [] hid (Some Z) (structure Y P) = true) ->
  recover_slice_value_origin fuel previous hid Z N E p = true.
Proof.
  fix IH 6. intros hid Z N E p projected previous fuel enough ready.
  destruct projected as [hid Z i F declared|hid Z Y P placed|hid Z X f N E p [origin|(base & object & map)]].
  - now apply PullbackOriginComplete.recover_el_slice_origin.
  - apply PullbackOriginComplete.recover_structure_slice_origin; [exact placed|].
    apply ready; [|exact placed].
    rewrite structure_origin_depth; [reflexivity|now inversion placed].
  - pose proof (pull_origin_depth E X N p f) as smaller.
    destruct fuel; [lia|].
    apply PullbackOriginComplete.recover_pullback_slice_origin.
    unfold recover_family_origin. apply orb_true_iff. right.
    apply (IH hid Z N E p origin previous fuel); [lia|].
    intros Y P depth placed. apply ready; [lia|exact placed].
  - pose proof (pull_origin_depth E X N p f) as smaller.
    destruct fuel; [lia|].
    apply PullbackOriginComplete.recover_pullback_slice_origin. unfold recover_family_origin.
    apply orb_true_iff. left. rewrite !andb_true_iff, !over_last_iff. now repeat split.
Qed.

Local Lemma disk_factor_depth flip S_ k :
  tm_depth S_ < tm_depth (with_disk flip S_ k).
Proof.
  destruct flip; unfold with_disk, tensor;
    rewrite DiskProjectionSubstitution.tensor_signature_shape;
    cbn [tm_depth sg_depth entry_depth ty_depth max_depth];
    rewrite !tm_depth_wk; lia.
Qed.

Theorem recursive_demanded_projection_depth :
  forall hid Z vis S_ p, lies_over hid Z vis S_ p ->
  forall previous fuel, tm_depth S_ <= fuel ->
  (forall Y P, value_depth (structure Y P) <= tm_depth S_ ->
    star_term [] hid (Some Z) (structure Y P) ->
    check_term previous [] hid (Some Z) (structure Y P) = true) ->
  (forall P, sg_depth P < tm_depth S_ ->
    over_core (wk (total entry_size vis) Z) (entries P) ->
    placed (mode_of P) vis hid (Some Z) P -> sliced hid Z vis (entries P) ->
    check_placed previous (mode_of P) vis hid (Some Z) P = true /\
    check_sliced previous hid Z vis (entries P) = true) ->
  recursive_demanded_projection fuel previous hid Z vis S_ p = true.
Proof.
  fix IH 6. intros hid Z vis S_ p projected previous fuel enough ready structure_ready.
  destruct projected as
    [hid Z vis|hid Z vis S_ p base ambient_S ambient_p|hid Z vis i A carrier lookup declaration
    |hid Z vis i F q declared projected|hid Z vis E p origin
    |hid Z vis flip S_ k q projected|hid Z vis P base placed slice
    |hid Z vis flip g N X P n x q projected [fixed|(base & arrow & other)]
    |hid Z vis flip N X F x M G r q projected fixed].
  - apply DemandedProjectionProvenance.recursive_demanded_projection_direct.
    unfold direct_demanded_projection. apply orb_true_iff. right.
    apply orb_true_iff. left. apply andb_true_iff. split; now apply eqtm_eq.
  - apply DemandedProjectionProvenance.recursive_demanded_projection_direct.
    unfold direct_demanded_projection, demanded_projection.
    do 2 (apply orb_true_iff; left). apply raw_ambient_projection_iff. now repeat split.
  - apply exact_carrier_demand; [exact carrier|exact (lies_carrier hid Z vis i A carrier lookup declaration)].
  - destruct (el_total_is_variable vis i F declared) as (j & total).
    assert (positive : 0 < tm_depth (fam_total F)) by (rewrite total; cbn [tm_depth]; lia).
    destruct fuel; [lia|]. now apply exact_el_demand.
  - cbv zeta in *. rewrite tm_depth_wk in enough, ready.
    assert (recovered : recover_slice_value_origin fuel previous hid Z (core Z) E p = true).
    { now apply recover_slice_value_origin_depth. }
    destruct fuel; cbn [recursive_demanded_projection]; apply orb_true_iff; right;
      apply orb_true_iff; left; now apply demanded_value_projection_checks_origin.
  - pose proof (disk_factor_depth flip S_ k) as smaller. destruct fuel; [lia|].
    assert (checked : recursive_demanded_projection fuel previous hid Z vis S_ q = true).
    { apply (IH hid Z vis S_ q projected previous fuel); [lia| |].
      - intros Y P depth. exact (ready Y P ltac:(lia)).
      - intros P depth. exact (structure_ready P ltac:(lia)). }
    destruct flip; cbn [with_disk tensor recursive_demanded_projection displayed_projection_step];
      do 4 (apply orb_true_iff; right).
    + exact (displayed_disk_projection_complete _ hid Z vis true S_ k q checked).
    + exact (displayed_disk_projection_complete _ hid Z vis false S_ k q checked).
  - destruct (structure_ready P ltac:(cbn [tm_depth]; lia) base placed slice) as [placed_ok sliced_ok].
    exact (recursive_demanded_projection_recovers_structure previous fuel hid Z vis P base placed_ok sliced_ok).
  - unfold S_ in *.
    pose proof (ordinary_comma_depth flip g N X P n x) as (_ & smaller & _).
    destruct fuel; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    do 2 (apply orb_true_iff; right). apply orb_true_iff. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete; [|now left].
    apply (IH hid Z vis X q projected previous fuel); [lia| |].
    + intros Y S depth. exact (ready Y S ltac:(lia)).
    + intros S depth. exact (structure_ready S ltac:(lia)).
  - subst P x. unfold S_ in *.
    pose proof (ordinary_comma_depth flip g N X (core_at vis Z) n q) as (other_smaller & smaller & _).
    destruct fuel; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    do 2 (apply orb_true_iff; right). apply orb_true_iff. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete.
    + apply (IH hid Z vis X q projected previous fuel); [lia| |].
      * intros Y S depth. exact (ready Y S ltac:(lia)).
      * intros S depth. exact (structure_ready S ltac:(lia)).
    + right. repeat split.
      apply (IH hid Z vis N n other previous fuel); [lia| |].
      * intros Y S depth. exact (ready Y S ltac:(lia)).
      * intros S depth. exact (structure_ready S ltac:(lia)).
  - unfold S_ in *.
    pose proof (star_comma_depth flip N X F x M G r) as (_ & smaller & _).
    destruct fuel; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    do 2 (apply orb_true_iff; right). apply orb_true_iff. left.
    apply displayed_comma_projection_either_complete with (flip := flip).
    right. apply displayed_star_comma_projection_complete; [|exact fixed].
    apply (IH hid Z vis X q projected previous fuel); [lia| |].
    + intros Y S depth. exact (ready Y S ltac:(lia)).
    + intros S depth. exact (structure_ready S ltac:(lia)).
Qed.

Lemma carrier_source_demands_from_smaller source hid Z vis es S_ :
  (forall N p, tm_depth N < tm_depth S_ ->
    lies_over hid Z (es ++ vis) N p -> source hid Z (es ++ vis) N p = true) ->
  carrier_source_demands source hid Z vis es S_.
Proof.
  intros checks flip g N i p q carrier -> projected.
  apply checks; [|exact projected].
  exact (Logic.proj1 (ordinary_comma_depth flip g N (var i) (core_at (es ++ vis) Z) p q)).
Qed.

Lemma slice_tail_depth past prefix :
  past <> [] -> entries_depth prefix < entries_depth (past ++ prefix).
Proof.
  induction past as [|e past IH]; [contradiction|].
  intros _. destruct past as [|f past].
  - cbn [app entries_depth]. lia.
  - specialize (IH ltac:(discriminate)). cbn [app entries_depth] in *. lia.
Qed.

Lemma field_endpoint_depth A r S_ :
  In S_ (fst (base_type A)) \/ S_ = snd (base_type A) ->
  tm_depth S_ < entry_depth (field A r).
Proof.
  destruct (base_type_depth A) as [sources target].
  intros [member | ->]; cbn [entry_depth]; [|lia].
  pose proof (max_depth_member tm_depth _ _ member). lia.
Qed.
