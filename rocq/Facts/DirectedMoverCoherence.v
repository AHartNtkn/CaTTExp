(* Value readout of a prior directed mover in the next contracted disk. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules VariableNames.
From CaTTExp.Facts Require Import CoherenceValueRenaming ContractionChecks DirectedMoverDisk DirectedMoverDiskValue
  DirectedMoverSyntax DirectedUniqueValueComparison GeneratorChecks PlanarAssignmentRows ReflexivityEquality RenamingSyntax Substitution
  TypedOperationFreeValues SimultaneousWhiskDiskResultShape ContractionReflexivityTyping
  ResidualFormation TypedRenaming.
Import ListNotations.
Local Abbreviation disk := DirectedMoverDisk.mover_disk.
Local Abbreviation ds := DirectedMoverDisk.mover_raw_snoc.
Local Abbreviation source_frame := DirectedMoverDisk.mover_source_with_frame.

Local Lemma mover_variable_value_assignment D names i val :
  value_of D names (var i) val -> val = planar_identity_assignment D i.
Proof.
  intro value.
  inversion value as [D' names' X member object|D' names' c Xs Y member inputs output base directed|]; subst.
  - unfold planar_identity_assignment. now rewrite object.
  - unfold planar_identity_assignment. now rewrite base, names_vars.
Qed.

Local Lemma mover_identity_assignment_value D names i :
  pasting D names -> In i names ->
  value_of D names (var i) (planar_identity_assignment D i).
Proof.
  intros pasted present.
  destruct (pasting_variable_has_value D names i pasted present) as [val value].
  now rewrite <- (mover_variable_value_assignment _ _ _ _ value).
Qed.

Local Lemma mover_disk_length_step g depth :
  length (disk g (S depth)) = 2+length (disk g depth).
Proof. now rewrite (Logic.proj2 (ds g depth)). Qed.

Local Lemma mover_disk_object_lookups g depth :
  let C := disk g depth in
  2 <= length C /\ tyat C (length C-1) = star /\ tyat C (length C-2) = star.
Proof.
  induction depth as [|depth IH]; [repeat split; cbn; lia || reflexivity|].
  cbv zeta in IH |- *. destruct IH as (size & win & wout).
  rewrite mover_disk_length_step. split; [lia|].
  rewrite (Logic.proj2 (ds g depth)).
  replace (2+length (disk g depth)-1) with (2+(length (disk g depth)-1)) by lia.
  replace (2+length (disk g depth)-2) with (2+(length (disk g depth)-2)) by lia.
  change (tyat ([DirectedMoverDisk.mover_disk_top g (S depth);
    wk_ty 1 (DirectedMoverDisk.mover_disk_top g depth)] ++ disk g depth) (2+(length (disk g depth)-1)) = star /\
    tyat ([DirectedMoverDisk.mover_disk_top g (S depth);
    wk_ty 1 (DirectedMoverDisk.mover_disk_top g depth)] ++ disk g depth) (2+(length (disk g depth)-2)) = star).
  rewrite !ReflexivityTemplate.reflexivity_prefix_lookup,win,wout. now split.
Qed.

Local Lemma mover_disk_neighbor_ground g depth i :
  (i = 1 \/ i = 2) ->
  let C := disk g (S depth) in
  base_of (view (tyat C i)) = Some ([var (length C-1)],var (length C-2)).
Proof.
  intros selected C.
  destruct (DirectedMoverDiskValue.mover_disk_head_step g depth) as [ends [shape below]].
  destruct (DirectedMoverDiskValue.mover_disk_ground_profile g (S depth)) as [profile _].
  cbv zeta in profile. rewrite shape in profile. cbn [view base_of] in profile.
  unfold C. destruct selected as [-> | ->]; [now rewrite ends|exact profile].
Qed.

Local Lemma mover_read_argument F st z i :
  i < length (mover_source F :: mover_context F) ->
  nth i (map (sub (kappa st)) (var z :: vs 7 (length (mover_context F)))) (var 0) =
    kappa st (if i =? 0 then z else 6+i).
Proof.
  destruct i as [|i]; [reflexivity|]. intro bound.
  change (nth i (map (sub (kappa st)) (vs 7 (length (mover_context F)))) (var 0) = kappa st (7+i)).
  unfold vs. rewrite map_map.
  change (nth i (map (kappa st) (seq 7 (length (mover_context F)))) (var 0) = kappa st (7+i)).
  apply ReflexivityEquality.reflexivity_argument_at. cbn [length] in bound. lia.
Qed.

Theorem directed_mover_preceding_value g depth prev st (which : bool) :
  let F := directed_mover g depth in
  let P := source_frame g depth in
  let K := source_frame g (S depth) in
  let C := disk g depth in let C' := disk g (S depth) in
  let rho := mover_disk_name depth in let rho' := mover_disk_name (S depth) in
  let D := now K st in let names := rest st in
  let z := if which then 5 else 6 in
  let w := rho (length C-1) in let w' := rho' (length C'-1) in
  ct P prev -> ct K st ->
  Permutation (rest prev) (map rho (seq 0 (length C))) ->
  Permutation names (map rho' (seq 0 (length C'))) ->
  (forall i, In i names -> kappa st i = var i) ->
  (forall i, i < length C' -> D (rho' i) = ren_ty rho' (tyat C' i)) ->
  the_cell (now P prev) (rest prev)
    (sub_ty (kappa prev) (wk_ty 1 (mover_target F))) [GN 0 [GE w]] ->
  value_of D names (sub (kappa st) (directed_move_in_frame F (var z) 7)) [GN z [GE w']].
Proof.
  intros F P K C C' rho rho' D names z w w' prev_ct contracted prev_names domain preserved look filled.
  assert (w_size : 2 <= length C).
  { apply (mover_disk_object_lookups g depth). }
  assert (len_step : length C' = 2+length C) by apply mover_disk_length_step.
  set (rho_slot := fun i => if i =? 0 then z else 6+i).
  assert (slot_present : forall i, In i (rest prev) -> In (rho_slot i) names).
  { intros i known.
    apply (Permutation_in i prev_names) in known. apply in_map_iff in known as [j [<- known]].
    apply in_seq in known.
    eapply Permutation_in; [exact (Permutation_sym domain)|].
    destruct j as [|j].
    - unfold rho_slot,rho,z. destruct which.
      + change (In (rho' 1) (map rho' (seq 0 (length C')))).
        apply in_map,in_seq. lia.
      + change (In (rho' 2) (map rho' (seq 0 (length C')))).
        apply in_map,in_seq. lia.
    - unfold rho_slot,rho. cbn [mover_disk_name Nat.eqb].
      change (In (6+rho (S j)) (map rho' (seq 0 (length C')))).
      unfold rho. rewrite <- (DirectedMoverDisk.mover_disk_name_step depth (S j)). fold rho'. apply in_map,in_seq. lia. }
  set (v := fun i => planar_identity_assignment D (rho_slot i)).
  assert (arguments : forall i, In i (rest prev) ->
    value_of D names
      (nth i (map (sub (kappa st)) (var z :: vs 7 (length (mover_context F)))) (var 0)) (v i)).
  { intros i known. rewrite mover_read_argument.
    - change (value_of D names (kappa st (rho_slot i)) (v i)).
      rewrite preserved by now apply slot_present.
      apply mover_identity_assignment_value; [exact (Logic.proj2 contracted)|now apply slot_present].
    - exact (contracts_rest_in_range P prev (Logic.proj1 prev_ct) i known). }
  assert (w_image : rho_slot w = w').
  { unfold rho_slot,w,w',rho,rho'. rewrite len_step.
    replace (2+length C-1) with (2+(length C-1)) by lia.
    rewrite DirectedMoverDisk.mover_disk_name_step. destruct (length C-1) eqn:size; [lia|reflexivity]. }
  assert (vw : v w = [GE w']).
  { unfold v. rewrite w_image. unfold planar_identity_assignment.
    assert (object : D w' = star).
    { unfold w'. rewrite look by lia.
      destruct (mover_disk_object_lookups g (S depth)) as [_ [input _]].
      fold C' in input. rewrite input. reflexivity. }
    now rewrite object. }
  assert (vz : v 0 = [GN z [GE w']]).
  { unfold v,rho_slot. cbn [Nat.eqb]. unfold planar_identity_assignment.
    assert (profile : base_of (view (D z)) = Some ([var w'],var (rho' (length C'-2)))).
    { assert (z_position : exists j, (j=1 \/ j=2) /\ z = rho' j).
      { destruct which; [exists 1|exists 2]; now split; [auto|]. }
      destruct z_position as [j [neighbor ->]].
      rewrite look by lia.
      rewrite CoherenceValueRenaming.rename_view.
      pose proof (mover_disk_neighbor_ground g depth j neighbor) as base.
      cbv zeta in base. fold C' in base.
      cbn [base_of]. rewrite base. reflexivity. }
    rewrite profile. reflexivity. }
  assert (computed : flat_map (image v) [GN 0 [GE w]] = [GN z [GE w']]).
  { cbn [flat_map image map fold_right]. rewrite vw,vz. reflexivity. }
  change (value_of D names
    (coh P (wk_ty 1 (mover_target F)) (map (sub (kappa st)) (var z :: vs 7 (length (mover_context F)))))
    [GN z [GE w']]).
  rewrite <- computed.
  exact (value_coh D names P (wk_ty 1 (mover_target F)) _ prev _ v prev_ct filled arguments).
Qed.

Local Lemma mover_substituted_bases f A :
  base_of (view (sub_ty f A)) =
  option_map (fun p => (map (sub f) (fst p),sub f (snd p))) (base_of (view A)).
Proof. induction A; cbn [base_of view sub_ty tr_ty option_map]; assumption || reflexivity. Qed.

Local Lemma mover_substituted_levels f A : levels (sub_ty f A) = levels A.
Proof. induction A; cbn [levels sub_ty tr_ty]; assumption || congruence. Qed.

Local Lemma mover_frame_base_levels g depth :
  let F := directed_mover g depth in
  base_of (view (mover_source F)) = base_of (view (mover_target F)) /\
  levels (mover_source F) = levels (mover_target F).
Proof.
  induction depth as [|depth [base grade]]; [now split|].
  cbv zeta. cbn [directed_mover directed_mover_extend mover_source mover_target view base_of levels].
  unfold wk_ty. rewrite !ren_ty_as_sub.
  rewrite !mover_substituted_bases, !mover_substituted_levels. now rewrite base,grade.
Qed.

Theorem directed_mover_target_cell g depth :
  g <= 1 ->
  let F := directed_mover g depth in
  let P := source_frame g depth in
  let C := disk g depth in
  let rho := mover_disk_name depth in
  exists st,
    ct P st /\
    Permutation (rest st) (map rho (seq 0 (length C))) /\
    the_cell (now P st) (rest st)
      (sub_ty (kappa st) (wk_ty 1 (mover_target F))) [GN 0 [GE (rho (length C-1))]].
Proof.
  intro gap. induction depth as [|depth IH]; intros F P C rho.
  - destruct (directed_mover_source_contracts g 0 gap) as (st & contracted & names_eq & fixed & lookup & aliases).
    exists st. split; [exact contracted|]. split; [exact names_eq|].
    exact (directed_mover_sparse_unique_source g 0 st gap names_eq lookup).
  - destruct (directed_mover_source_contracts g (S depth) gap) as (st & contracted & names_eq & fixed & lookup & aliases).
    exists st. split; [exact contracted|]. split; [exact names_eq|].
    destruct IH as (prev & prev_ct & prev_names & target_prev).
    set (D := now P st). set (names := rest st). set (w := rho (length C-1)).
    pose proof (directed_mover_sparse_unique_source g (S depth) st gap names_eq lookup) as raw.
    change (the_cell D names (D 0) [GN 0 [GE w]]) in raw.
    pose proof (directed_mover_preceding_value g depth prev st true prev_ct contracted prev_names
      names_eq fixed lookup target_prev) as moved_b.
    pose proof (directed_mover_preceding_value g depth prev st false prev_ct contracted prev_names
      names_eq fixed lookup target_prev) as moved_a.
    cbv beta iota zeta in moved_a,moved_b. fold P D names rho C w in moved_a,moved_b.
    destruct (aliases depth eq_refl) as [end_b end_a].
    rewrite <- end_b in moved_b. rewrite <- end_a in moved_a.
    set (A := sub_ty (kappa st) (wk_ty 7 (mover_source (directed_mover g depth)))).
    set (B := sub_ty (kappa st) (wk_ty 7 (mover_target (directed_mover g depth)))).
    assert (raw6 : In 6 names).
    { eapply Permutation_in; [exact (Permutation_sym names_eq)|].
      change (In (rho 2) (map rho (seq 0 (length C)))).
      apply in_map,in_seq. pose proof (mover_disk_length_step g depth) as step.
      pose proof (mover_disk_object_lookups g depth) as [size _].
      fold C in step. lia. }
    assert (raw5 : In 5 names).
    { eapply Permutation_in; [exact (Permutation_sym names_eq)|].
      change (In (rho 1) (map rho (seq 0 (length C)))).
      apply in_map,in_seq. pose proof (mover_disk_length_step g depth) as step.
      pose proof (mover_disk_object_lookups g depth) as [size _].
      fold C in step. lia. }
    change (the_cell D names (cell To g
      (sub_ty (kappa st) (wk_ty 1 (wk_ty 6 (mover_source (directed_mover g depth)))))
      (kappa st 6) (kappa st 5)) [GN 0 [GE w]]) in raw.
    rewrite wk_ty_plus in raw. fold A in raw.
    rewrite (fixed 6 raw6),(fixed 5 raw5) in raw.
    change (the_cell D names (cell To g
      (sub_ty (kappa st) (wk_ty 1 (wk_ty 6 (mover_target (directed_mover g depth)))))
      (kappa st 4) (kappa st 3)) [GN 0 [GE w]]).
    rewrite wk_ty_plus. fold B.
    assert (profile : forall j, (j=1 \/ j=2) ->
      base_of (view (D (rho j))) = Some ([var w],var (rho (length C-2)))).
    { intros j neighbor.
      assert (bound : j < length C).
      { pose proof (mover_disk_length_step g depth) as step.
        pose proof (mover_disk_object_lookups g depth) as [size _].
        fold C in step. lia. }
      unfold D. unfold rho in bound |- *. rewrite lookup by exact bound.
      rewrite CoherenceValueRenaming.rename_view. cbn [base_of].
      pose proof (mover_disk_neighbor_ground g depth j neighbor) as bases.
      cbv zeta in bases. now rewrite bases. }
    apply (directed_cell_replace_endpoints D names g A B (var 6) (var 5)
      (kappa st 4) (kappa st 3) [GN 6 [GE w]] [GN 5 [GE w]]); try assumption.
    + unfold A,B,wk_ty. rewrite !ren_ty_as_sub, !mover_substituted_bases.
      pose proof (Logic.proj1 (mover_frame_base_levels g depth)) as base.
      cbv zeta in base. now rewrite base.
    + unfold A,B,wk_ty. rewrite !ren_ty_as_sub, !mover_substituted_levels.
      apply (Logic.proj2 (mover_frame_base_levels g depth)).
    + intros value val. rewrite (mover_variable_value_assignment _ _ _ _ val).
      unfold planar_identity_assignment.
      pose proof (profile 2 (or_intror eq_refl)) as p.
      change (base_of (view (D 6)) = Some ([var w],var (rho (length C-2)))) in p.
      rewrite p. reflexivity.
    + intros value val. rewrite (mover_variable_value_assignment _ _ _ _ val).
      unfold planar_identity_assignment.
      pose proof (profile 1 (or_introl eq_refl)) as p.
      change (base_of (view (D 5)) = Some ([var w],var (rho (length C-2)))) in p.
      rewrite p. reflexivity.
Qed.

Local Lemma mover_free_slot F z offset :
  Forall operation_free_ty (mover_context F) ->
  operation_free_ty (mover_source F) -> operation_free_ty (mover_target F) ->
  operation_free (directed_move_in_frame F (var z) offset).
Proof.
  intros scope source target. unfold directed_move_in_frame.
  apply free_coh.
  - now constructor.
  - unfold wk_ty. now apply operation_free_type_renaming.
  - constructor; [constructor|]. unfold vs. apply Forall_map, Forall_forall.
    intros. constructor.
Qed.

Theorem directed_mover_frame_free g depth :
  let F := directed_mover g depth in
  Forall operation_free_ty (mover_context F) /\
  operation_free_ty (mover_source F) /\ operation_free_ty (mover_target F).
Proof.
  induction depth as [|depth [free_context [source target]]].
  - cbv zeta. cbn [directed_mover directed_mover_base mover_context mover_source mover_target].
    repeat constructor.
  - cbv zeta. cbn [directed_mover directed_mover_extend mover_context mover_source mover_target].
    split.
    + do 6 (constructor; [shelve|]). exact free_context.
      Unshelve.
      all: try assumption.
      all: try (unfold wk_ty; now apply operation_free_type_renaming).
      all: apply free_cell; [unfold wk_ty; now apply operation_free_type_renaming|now apply mover_free_slot|constructor].
    + split; apply free_cell; [unfold wk_ty; now apply operation_free_type_renaming|constructor|constructor|
                              unfold wk_ty; now apply operation_free_type_renaming|constructor|constructor].
Qed.

Theorem directed_mover_coherent g depth :
  g <= 1 ->
  let F := directed_mover g depth in coherent (source_frame g depth) (wk_ty 1 (mover_target F)).
Proof.
  intros gap F.
  destruct (directed_mover_target_cell g depth gap) as (st & contracted & _ & filled).
  destruct (directed_mover_frame_free g depth) as [context [source target]].
  split; [destruct depth; discriminate|]. split; [now constructor|].
  split; [unfold wk_ty; now apply operation_free_type_renaming|].
  exists st. split; [exact contracted|]. now exists [GN 0 [GE (mover_disk_name depth (length (disk g depth)-1))]].
Qed.

Local Lemma mover_frame_gaps g depth :
  g <= 1 ->
  let F := directed_mover g depth in
  side_holds (s_gap To g (mover_source F)) /\
  side_holds (s_gap To g (mover_target F)) /\ side_holds (s_gap Eq g (mover_target F)).
Proof.
  intro gap. induction depth as [|depth [source [target equality]]].
  - cbv zeta. cbn [side_holds directed_mover directed_mover_base mover_source mover_target directed length].
    tauto.
  - cbv zeta in *. cbn [directed_mover directed_mover_extend mover_source mover_target side_holds directed].
    pose proof (Logic.proj1 source eq_refl) as s.
    pose proof (Logic.proj1 target eq_refl) as t.
    assert (renamed : forall k A, directed A -> directed (wk_ty k A)).
    { intros k A. now rewrite ContractionReflexivityTyping.reflexivity_directed_weaken. }
    pose proof (renamed 6 _ s) as ss. pose proof (renamed 6 _ t) as tt. intuition discriminate.
Qed.

Theorem directed_mover_formed Sigma g depth :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g depth in
  derivable Sigma (j_ty (mover_context F) (mover_source F)) /\
  derivable Sigma (j_ty (mover_context F) (mover_target F)).
Proof.
  intros checked gap. induction depth as [|depth [source target]].
  - cbv zeta. cbn [directed_mover directed_mover_base mover_context mover_source mover_target].
    assert (empty : derivable Sigma (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    assert (point : derivable Sigma (j_ty [] star)) by (eapply derive; [apply r_star|now constructor]).
    assert (one : derivable Sigma (j_ctx [star])) by now apply reflexivity_context_extend.
    assert (point1 : derivable Sigma (j_ty [star] star)) by (eapply derive; [apply r_star|now constructor]).
    assert (two : derivable Sigma (j_ctx [star;star])) by now apply reflexivity_context_extend.
    assert (formed : derivable Sigma (j_ty [star;star] (maps [var 1] (var 0)))).
    { apply maps_formation_iff. split; [exact two|]. split.
      - exact (variable_derivable Sigma _ 0 star two eq_refl).
      - constructor; [exact (variable_derivable Sigma _ 1 star two eq_refl)|constructor]. }
    now split.
  - destruct (mover_frame_gaps g depth gap) as [sg [tg eg]].
    exact (directed_mover_extend_formed Sigma g (directed_mover g depth) checked
      source target (directed_mover_coherent g depth gap) sg tg eg).
Qed.
