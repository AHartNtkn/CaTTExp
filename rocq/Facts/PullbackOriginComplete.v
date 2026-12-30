(* Completeness of exact displayed value recovery relative to the
   nested-structure placement check already used by the checker. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import PullbackWitnesses.
From CaTTExp.Facts Require Import Equality LastCommaCovariance PlaceChecks.
From CaTTExp.Facts Require Import PullbackWitnesses SignatureScope SourceSubstitution.

Local Lemma displayed_pullback_args_complete E X N p f :
  displayed_pullback_args (pull_sg E X N p f) = Some (E, X, N, p, f).
Proof.
  change ((if eqsg (pull_sg E X N p f)
      (pull_sg (unwk 1 (wk 1 E)) (unwk 2 (wk 2 X)) (unwk 3 (wk 3 N))
        (unwk 3 (wk 3 p)) (unwk 3 (wk 3 f)))
      then Some (unwk 1 (wk 1 E), unwk 2 (wk 2 X), unwk 3 (wk 3 N),
        unwk 3 (wk 3 p), unwk 3 (wk 3 f)) else None) = Some (E, X, N, p, f)).
  now rewrite !unwk_wk, (Logic.proj2 (eqsg_eq _ _) eq_refl).
Qed.

Local Lemma core_arg_complete Y : core_arg (core Y) = Some Y.
Proof.
  change ((if eqtm (core Y) (core (unwk 1 (wk 1 Y)))
    then Some (unwk 1 (wk 1 Y)) else None) = Some Y).
  now rewrite unwk_wk, (Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Local Lemma value_of_structure_complete Y P :
  over_core Y (entries P) ->
  value_of_structure P = Some (structure Y P).
Proof.
  unfold value_of_structure, structure_from_reversed_entries, over_core.
  destruct (rev (entries P)) as [|e [|f es]].
  - contradiction.
  - now destruct e.
  - destruct e; try contradiction.
    destruct f; try contradiction.
    + intros ->. unfold structure_over. now rewrite unwk_wk, core_arg_complete.
    + intros ->. unfold structure_over. now rewrite unwk_wk, core_arg_complete.
Qed.

Lemma checked_value_total_recovers_structure previous fuel hid Z Y P :
  over_core Y (entries P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  checked_value_total_b fuel previous hid Z (gen P 0) = true.
Proof.
  intros base checked. unfold checked_value_total_b.
  apply orb_true_iff. right. apply orb_true_iff. left.
  rewrite (value_of_structure_complete Y P base).
  unfold checked_total_candidate_b. cbn [val_total].
  now rewrite checked, (Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Local Lemma direct_el_family_found hid i F :
  el_of hid i = Some F ->
  exists G, displayed_family_origin hid (var i) (fam_total F) (fam_map F) = Some G.
Proof.
  intro family. unfold displayed_family_origin.
  rewrite family, !(Logic.proj2 (eqtm_eq _ _) eq_refl). eexists; reflexivity.
Qed.

Local Lemma direct_family_gives_value previous fuel hid Z N E p F :
  displayed_family_origin hid N E p = Some F ->
  recover_value_origin fuel previous hid Z N E p = Some (itself N F).
Proof.
  intro direct. destruct (displayed_family_origin_sound hid Z N E p F direct)
    as (_ & total_eq & map).
  destruct fuel; cbn [recover_value_origin]; rewrite direct;
    apply PullbackWitnesses.exact_value_origin_complete; try reflexivity; assumption.
Qed.

Local Lemma family_candidate_gives_value previous fuel hid Z N E p F :
  recover_recorded_family_origin (recover_value_origin fuel previous) hid Z N E p = Some F ->
  exists w, recover_value_origin fuel previous hid Z N E p = Some w.
Proof.
  unfold recover_recorded_family_origin.
  destruct (displayed_family_origin hid N E p) as [G|] eqn:direct.
  - intros _. exists (itself N G). now apply direct_family_gives_value.
  - destruct (recover_value_origin fuel previous hid Z N E p) as [w|]; [|discriminate].
    intros _. now exists w.
Qed.

Local Lemma displayed_structure_origin_complete previous hid Z Y P :
  over_core Y (entries P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  displayed_structure_origin previous hid Z (val_source (structure Y P)) (gen P 0) (gen P 1) =
  Some (structure Y P).
Proof.
  intros base checked. unfold displayed_structure_origin.
  rewrite (structure_source_is_core Y P base), core_arg_complete.
  assert (exact_match : exact_value_origin (core Y) (gen P 0) (gen P 1) (structure Y P) =
    Some (structure Y P)).
  { apply PullbackWitnesses.exact_value_origin_complete;
      [now apply structure_source_is_core|reflexivity|reflexivity]. }
  now rewrite exact_match, checked.
Qed.

Local Lemma structure_candidate_found previous fuel hid Z Y P :
  over_core Y (entries P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  exists w, recover_value_origin fuel previous hid Z (val_source (structure Y P)) (gen P 0) (gen P 1) = Some w.
Proof.
  intros base checked.
  destruct (displayed_family_origin hid (val_source (structure Y P)) (gen P 0) (gen P 1))
    as [F|] eqn:direct.
  - exists (itself (val_source (structure Y P)) F). now apply direct_family_gives_value.
  - exists (structure Y P).
    destruct fuel; cbn [recover_value_origin];
      now rewrite direct, (displayed_structure_origin_complete previous hid Z Y P base checked).
Qed.

Local Lemma pulled_candidate_found previous fuel hid Z X f N F G :
  signature_checks_sound previous ->
  recover_recorded_family_origin (recover_value_origin fuel previous) hid Z N (fam_total F) (fam_map F) = Some G ->
  let w := pulled X f N F in
  exists w', recover_value_origin (S fuel) previous hid Z X (val_total w) (val_map w) = Some w'.
Proof.
  intros sound recovered w.
  destruct (displayed_family_origin hid X (val_total w) (val_map w)) as [H|] eqn:direct.
  - exists (itself X H). now apply direct_family_gives_value.
  - cbn [recover_value_origin]. rewrite direct.
    destruct (displayed_structure_origin previous hid Z X (val_total w) (val_map w)) as [structure_value|].
    + now exists structure_value.
    + change (exists w', (match displayed_pullback_args (pull_sg (fam_total F) X N (fam_map F) f) with
      | Some (total_object, source, base_object, map, arrow) =>
          if eqtm X source && eqtm (gen (pull_sg (fam_total F) X N (fam_map F) f) 2)
              (gen (pull_sg (fam_total F) X N (fam_map F) f) 2)
          then match recover_recorded_family_origin (recover_value_origin fuel previous) hid Z base_object total_object map with
               | Some H => exact_value_origin X (val_total w) (val_map w) (pulled source arrow base_object H)
               | None => None
               end
          else None
      | None => None
      end) = Some w').
      rewrite displayed_pullback_args_complete, !(Logic.proj2 (eqtm_eq _ _) eq_refl), recovered.
      destruct (recover_recorded_family_origin_sound _ _ _ _ _ _ _
          (recover_value_origin_sound previous fuel sound hid Z) recovered)
        as (_ & total_eq & map).
      exists (pulled X f N G). apply PullbackWitnesses.exact_value_origin_complete;
        [reflexivity| |]; cbn [val_total val_map]; now rewrite total_eq, map.
Qed.

(* Only actual structure subvalues depend on the nested slice checker. *)
(* A raw placed value can still carry an ambient family that is
   absent from the input. The search bound applies to recorded origins. *)
Fixpoint value_origins_checked previous hid Z w : Prop :=
  match w with
  | pulled _ _ N F | itself N F => family_origins_checked previous hid Z N F
  | structure _ _ => check_term previous [] hid (Some Z) w = true
  end
with family_origins_checked previous hid Z N F : Prop :=
  match F with
  | Fam _ _ _ => exists found, displayed_family_origin hid N (fam_total F) (fam_map F) = Some found
  | Val w => value_origins_checked previous hid Z w
  end.

Local Definition recoverable_value hid Z w :=
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_origins_checked previous hid Z w ->
  exists found, recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w) = Some found.

Local Definition recoverable_family hid Z N F :=
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> family_origins_checked previous hid Z N F ->
  exists found, recover_recorded_family_origin (recover_value_origin fuel previous) hid Z
    N (fam_total F) (fam_map F) = Some found.

Scheme recovery_star_ind := Induction for star_term Sort Prop
  with recovery_family_ind := Induction for family_ok Sort Prop.
Combined Scheme recovery_ind from recovery_star_ind, recovery_family_ind.

(* The shape of the witness determines the search cutoff. The preceding
   signature suite can vary independently after that cutoff is chosen. *)
Theorem recover_value_origin_uniform : forall hid Z w,
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_origins_checked previous hid Z w ->
  exists found, recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w) = Some found.
Proof.
  assert (both :
    (forall vis hid bz w, star_term vis hid bz w -> forall Z, vis = [] -> bz = Some Z ->
      recoverable_value hid Z w) /\
    (forall vis hid bz N F, family_ok vis hid bz N F -> forall Z, vis = [] -> bz = Some Z ->
      recoverable_family hid Z N F)).
  { apply recovery_ind.
    - intros vis hid bz X f N F family IH Z0 -> ->.
      destruct (IH Z0 eq_refl eq_refl) as (bound & accepted).
      exists (S bound). intros [|fuel] previous enough sound checked; [lia|].
      destruct (accepted fuel previous ltac:(lia) sound checked) as (found & recovered).
      exact (pulled_candidate_found previous fuel hid Z0 X f N F found sound recovered).
    - intros vis hid bz N F family IH Z0 -> ->.
      destruct (IH Z0 eq_refl eq_refl) as (bound & accepted).
      exists bound. intros fuel previous enough sound checked.
      destruct (accepted fuel previous enough sound checked) as (found & recovered).
      exact (family_candidate_gives_value previous fuel hid Z0 N _ _ found recovered).
    - intros vis hid bz Y P m mode base placed core sliced Z0 -> ->.
      exists 0. intros fuel previous _ _ checked.
      exact (structure_candidate_found previous fuel hid Z0 Y P core checked).
    - intros vis hid bz N v side G base parts width Z0 -> ->.
      exists 0. intros fuel previous _ _ [found displayed].
      exists found. unfold recover_recorded_family_origin. now rewrite displayed.
    - intros vis hid bz i F declaration Z0 -> ->.
      exists 0. intros fuel previous _ _ _.
      destruct (direct_el_family_found hid i F declaration) as (G & direct).
      exists G. unfold recover_recorded_family_origin. now rewrite direct.
    - intros vis hid bz w allowed placed IH. cbv zeta.
      intros Z0 -> ->.
      destruct (IH Z0 eq_refl eq_refl) as (bound & accepted).
      exists bound. intros fuel previous enough sound checked.
      cbn [family_origins_checked total] in checked.
      rewrite SignatureScope.wk_value_zero in checked.
      destruct (accepted fuel previous enough sound checked) as (r & found).
      cbn [total]. rewrite wk_zero, SignatureScope.wk_value_zero.
      unfold recover_recorded_family_origin. cbn [fam_total fam_map].
      destruct (displayed_family_origin hid (val_source w) (val_total w) (val_map w)).
      + now eexists.
      + exists (Val r). now rewrite found. }
  intros hid Z w placed.
  exact (Logic.proj1 both [] hid (Some Z) w placed Z eq_refl eq_refl).
Qed.

Theorem recover_value_origin_complete previous :
  signature_checks_sound previous ->
  forall hid Z w, star_term [] hid (Some Z) w ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
  exists found, recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w) = Some found.
Proof.
  intros sound hid Z w placed checked.
  destruct (recover_value_origin_uniform hid Z w placed) as (bound & accepted).
  exists bound. intros fuel enough.
  exact (accepted fuel previous enough sound checked).
Qed.

(* Recorded value recovery is one way to recover the displayed slice origin. *)
Lemma recorded_value_recovers_slice_origin fuel previous hid Z :
  forall N E p w, recover_value_origin fuel previous hid Z N E p = Some w ->
  recover_slice_value_origin fuel previous hid Z N E p = true.
Proof.
  induction fuel as [|fuel IH]; intros N E p w;
    cbn [recover_value_origin recover_slice_value_origin].
  all: destruct (displayed_family_origin hid N E p) as [F|] eqn:family; [intros _; reflexivity|].
  all: destruct (displayed_structure_origin previous hid Z N E p) as [v|] eqn:structure_value;
    [intros _; reflexivity|].
  - discriminate.
  - destruct E as [| | | | | |P [|i]| | |]; try discriminate.
    destruct (displayed_pullback_args P) as [[[[[T X] Y] map] arrow]|]; [|discriminate].
    destruct (eqtm N X && eqtm p (gen P 2)); [|discriminate].
    cbn [opt orb andb].
    unfold recover_recorded_family_origin, recover_family_origin.
    destruct (displayed_family_origin hid Y T map) as [G|] eqn:displayed.
    + intros _. apply orb_true_iff. right. destruct fuel; cbn [recover_slice_value_origin];
        now rewrite displayed.
    + destruct (recover_value_origin fuel previous hid Z Y T map) as [v|] eqn:found;
        [|discriminate].
      intros _. apply orb_true_iff. right. now apply IH with (w := v).
Qed.

Local Lemma recover_pullback_slice_origin previous fuel hid Z S_ t N E p :
  recover_family_origin (recover_slice_value_origin fuel previous) hid Z N E p = true ->
  recover_slice_value_origin (S fuel) previous hid Z S_
    (pull E S_ N p t) (gen (pull_sg E S_ N p t) 2) = true.
Proof.
  intro recovered. cbn [recover_slice_value_origin pull].
  apply orb_true_iff. right.
  now rewrite displayed_pullback_args_complete, !(Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

(* Only a nested structure needs a signature check. The ambient inputs of
   a pullback are read directly from the displayed signature. *)
Theorem recover_slice_value_origin_complete :
  forall previous hid Z N E p, slice_value_origin hid Z N E p ->
  (forall Y P, star_term [] hid (Some Z) (structure Y P) ->
    check_term previous [] hid (Some Z) (structure Y P) = true) ->
  exists bound, forall fuel, bound <= fuel ->
    recover_slice_value_origin fuel previous hid Z N E p = true.
Proof.
  fix IH 7.
  intros previous hid Z N E p origin structures.
  destruct origin as
    [hid Z i F family|hid Z Y P placed|hid Z S_ t N E p [recorded|(base & object & map)]].
  - destruct (direct_el_family_found hid i F family) as (G & displayed).
    exists 0. intros [|fuel] _; cbn [recover_slice_value_origin]; now rewrite displayed.
  - assert (base : over_core Y (entries P)) by now inversion placed.
    pose proof (displayed_structure_origin_complete previous hid Z Y P base
      (structures Y P placed)) as displayed.
    exists 0. intros [|fuel] _; cbn [recover_slice_value_origin];
      rewrite displayed, orb_true_r; reflexivity.
  - destruct (IH previous hid Z N E p recorded structures) as (bound & recovered).
    exists (S bound). intros [|fuel] enough; [lia|].
    apply recover_pullback_slice_origin. unfold recover_family_origin.
    apply orb_true_iff. right. apply recovered. lia.
  - exists 1. intros [|fuel] enough; [lia|].
    apply recover_pullback_slice_origin. unfold recover_family_origin.
    apply orb_true_iff. left. rewrite !andb_true_iff, !over_last_iff.
    now repeat split.
Qed.

Lemma demanded_value_projection_checks_origin previous fuel hid Z vis E p :
  recover_slice_value_origin fuel previous hid Z (core Z) E p = true ->
  demanded_value_projection_b fuel previous hid Z vis
    (wk (total entry_size vis) E) (wk (total entry_size vis) p) = true.
Proof.
  intro recovered. unfold demanded_value_projection_b.
  rewrite !unwk_wk, !andb_true_iff, !over_last_iff.
  split; [split; now eexists|exact recovered].
Qed.

Theorem demanded_value_projection_complete previous hid Z vis w :
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w -> val_source w = core Z ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
  demanded_value_projection_b fuel previous hid Z vis
    (wk (total entry_size vis) (val_total w)) (wk (total entry_size vis) (val_map w)) = true.
Proof.
  intros sound placed source checked.
  destruct (recover_value_origin_complete previous sound hid Z w placed checked) as (bound & accepted).
  exists bound. intros fuel enough.
  destruct (accepted fuel enough) as (found & exact_witness). rewrite source in exact_witness.
  apply demanded_value_projection_checks_origin.
  now apply recorded_value_recovers_slice_origin with (w := found).
Qed.

Theorem checked_value_total_pullback_cutoff hid Z X f N F :
  let w := pulled X f N F in
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_origins_checked previous hid Z w ->
    checked_value_total_b fuel previous hid Z (val_total w) = true.
Proof.
  intros w placed.
  destruct (recover_value_origin_uniform hid Z w placed) as (bound & eventually).
  exists bound. intros fuel previous enough sound checked.
  destruct (eventually fuel previous enough sound checked) as (found & recovered).
  unfold checked_value_total_b. apply orb_true_iff. right.
  cbn [w val_total pull]. apply orb_true_iff. right.
  change ((match displayed_pullback_args (pull_sg (fam_total F) X N (fam_map F) f) with
    | Some (_, source, _, _, _) =>
        opt (recover_value_origin fuel previous hid Z source (val_total w) (val_map w))
    | None => false
    end) = true).
  rewrite displayed_pullback_args_complete.
  change (opt (recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w)) = true).
  now rewrite recovered.
Qed.

Theorem checked_value_total_recovers_pullback previous hid Z X f N F :
  let w := pulled X f N F in
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
    checked_value_total_b fuel previous hid Z (val_total w) = true.
Proof.
  intros w sound placed checked.
  destruct (checked_value_total_pullback_cutoff hid Z X f N F placed) as (bound & eventually).
  exists bound. intros fuel enough.
  exact (eventually fuel previous enough sound checked).
Qed.

Theorem displayed_fixed_value_map_cutoff hid Z vis w :
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_origins_checked previous hid Z w ->
    let width := total entry_size vis in
    displayed_fixed_value_map_b fuel previous hid Z vis
      (wk width (val_total w)) (wk width (val_source w)) (wk width (val_map w)) = true.
Proof.
  intro placed.
  destruct (recover_value_origin_uniform hid Z w placed) as (bound & eventually).
  exists bound. intros fuel previous enough sound checked width.
  destruct (eventually fuel previous enough sound checked) as (found & recovered).
  unfold displayed_fixed_value_map_b. rewrite !unwk_wk, recovered.
  destruct (recover_value_origin_sound previous fuel sound _ _ _ _ _ _ recovered)
    as (_ & source & total_eq & map).
  now rewrite source, total_eq, map, !(Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.
Theorem displayed_fixed_value_map_complete previous hid Z vis w :
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w ->
  value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
    let width := total entry_size vis in
    displayed_fixed_value_map_b fuel previous hid Z vis
      (wk width (val_total w)) (wk width (val_source w)) (wk width (val_map w)) = true.
Proof.
  intros sound placed checked.
  destruct (displayed_fixed_value_map_cutoff hid Z vis w placed) as (bound & eventually).
  exists bound. intros fuel enough.
  exact (eventually fuel previous enough sound checked).
Qed.
