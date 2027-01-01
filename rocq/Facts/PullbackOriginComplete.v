(* Sufficient budgets for displayed slice origins and their fixed data,
   given the checks of the structure leaves. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import PullbackWitnesses.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders PlacesAmbientSyntax.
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
  value_of_structure P = Some (structure Y P) /\ val_source (structure Y P) = core Y.
Proof.
  unfold value_of_structure, structure_from_reversed_entries, over_core, val_source.
  destruct (rev (entries P)) as [|e [|f es]].
  - contradiction.
  - now destruct e.
  - destruct e; try contradiction.
    destruct f; try contradiction.
    + intros ->. unfold structure_over. cbn [nth_error]. now rewrite unwk_wk, core_arg_complete.
    + intros ->. unfold structure_over. cbn [nth_error]. now rewrite unwk_wk, core_arg_complete.
Qed.

Lemma checked_value_total_recovers_structure previous fuel hid Z Y P :
  over_core Y (entries P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  checked_value_total_b fuel previous hid Z (gen P 0) = true.
Proof.
  intros base checked. unfold checked_value_total_b.
  apply orb_true_iff. left.
  destruct (value_of_structure_complete Y P base) as [decoded _]. rewrite decoded.
  unfold checked_total_candidate_b. cbn [val_total].
  now rewrite checked, (Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Local Lemma direct_el_family_found hid i F :
  el_of hid i = Some F ->
  displayed_family_origin hid (var i) (fam_total F) (fam_map F) = Some F.
Proof.
  intro family. unfold displayed_family_origin.
  now rewrite family, !(Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Local Lemma displayed_structure_origin_complete previous hid Z Y P :
  over_core Y (entries P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  displayed_structure_origin previous hid Z (val_source (structure Y P)) (gen P 0) (gen P 1) =
  Some (structure Y P).
Proof.
  intros base checked. unfold displayed_structure_origin.
  destruct (value_of_structure_complete Y P base) as [_ source].
  rewrite source, core_arg_complete.
  assert (exact_match : exact_value_origin (core Y) (gen P 0) (gen P 1) (structure Y P) =
    Some (structure Y P)).
  { apply PullbackWitnesses.exact_value_origin_complete;
      [exact source|reflexivity|reflexivity]. }
  now rewrite exact_match, checked.
Qed.

Local Lemma recover_el_slice_origin fuel previous hid Z i F :
  el_of hid i = Some F ->
  recover_slice_value_origin fuel previous hid Z (var i) (fam_total F) (fam_map F) = true.
Proof.
  intros declared. destruct fuel; cbn [recover_slice_value_origin];
    now rewrite (direct_el_family_found hid i F declared).
Qed.

Local Lemma recover_structure_slice_origin fuel previous hid Z Y P :
  star_term [] hid (Some Z) (structure Y P) ->
  check_term previous [] hid (Some Z) (structure Y P) = true ->
  recover_slice_value_origin fuel previous hid Z
    (val_source (structure Y P)) (gen P 0) (gen P 1) = true.
Proof.
  intros placed checked. assert (base : over_core Y (entries P)) by now inversion placed.
  pose proof (displayed_structure_origin_complete previous hid Z Y P base checked) as displayed.
  destruct fuel; cbn [recover_slice_value_origin]; placement_booleans; rewrite displayed, orb_true_r; reflexivity.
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

Definition structure_leaves_placed hid Z (leaves : list (tm * sg)) :=
  Forall (fun '(Y, P) => star_term [] hid (Some Z) (structure Y P)) leaves.

Definition structure_leaves_checked previous hid Z (leaves : list (tm * sg)) :=
  Forall (fun '(Y, P) => check_term previous [] hid (Some Z) (structure Y P) = true) leaves.

(* The origin determines both the search budget and the structure checks it uses. *)
Theorem recover_slice_value_origin_uniform :
  forall hid Z N E p, slice_value_origin hid Z N E p ->
  exists bound leaves, structure_leaves_placed hid Z leaves /\
    forall fuel previous, bound <= fuel ->
      structure_leaves_checked previous hid Z leaves ->
      recover_slice_value_origin fuel previous hid Z N E p = true.
Proof.
  fix IH 6. intros hid Z N E p origin.
  destruct origin as
    [hid Z i F family|hid Z Y P placed|hid Z S_ t N E p [recorded|(base & object & map)]].
  - exists 0, []. split; [constructor|]. intros fuel previous _ _. now apply recover_el_slice_origin.
  - exists 0, [(Y, P)]. split; [now constructor; [exact placed|constructor]|].
    intros fuel previous _ checked. apply recover_structure_slice_origin; [exact placed|].
    exact (Forall_inv checked).
  - destruct (IH hid Z N E p recorded) as (bound & leaves & placed & recovered).
    exists (S bound), leaves. split; [exact placed|].
    intros [|fuel] previous enough checked; [lia|].
    apply recover_pullback_slice_origin. unfold recover_family_origin.
    apply orb_true_iff. right. apply recovered; [lia|exact checked].
  - exists 1, []. split; [constructor|].
    intros [|fuel] previous enough _; [lia|].
    apply recover_pullback_slice_origin. unfold recover_family_origin.
    apply orb_true_iff. left. placement_booleans; rewrite !andb_true_iff, !over_last_iff.
    now repeat split.
Qed.

Theorem recover_slice_value_origin_complete :
  forall previous hid Z N E p, slice_value_origin hid Z N E p ->
  (forall Y P, star_term [] hid (Some Z) (structure Y P) ->
    check_term previous [] hid (Some Z) (structure Y P) = true) ->
  exists bound, forall fuel, bound <= fuel ->
    recover_slice_value_origin fuel previous hid Z N E p = true.
Proof.
  intros previous hid Z N E p origin structures.
  destruct (recover_slice_value_origin_uniform hid Z N E p origin) as (bound & leaves & placed & accepted).
  exists bound. intros fuel enough.
  apply accepted; [exact enough|].
  unfold structure_leaves_checked. eapply Forall_impl; [|exact placed].
  intros [Y P] value. now apply structures.
Qed.

Lemma demanded_value_projection_checks_origin previous fuel hid Z vis E p :
  recover_slice_value_origin fuel previous hid Z (core Z) E p = true ->
  demanded_value_projection_b fuel previous hid Z vis
    (wk (total entry_size vis) E) (wk (total entry_size vis) p) = true.
Proof.
  intro recovered. unfold demanded_value_projection_b.
  placement_booleans; rewrite !unwk_wk, !andb_true_iff, !over_last_iff.
  split; [split; now eexists|exact recovered].
Qed.

Lemma els_complete vis i F : el_of vis i = Some F -> In (i, F) (els vis).
Proof.
  intro family. unfold els. apply in_flat_map. exists i. split.
  - apply in_seq. split; [lia|].
    destruct (i <? total entry_size vis) eqn:bound; [now apply Nat.ltb_lt|].
    apply Nat.ltb_ge in bound. rewrite (el_of_outside vis i bound) in family. discriminate.
  - rewrite family. now left.
Qed.

Local Lemma checked_value_total_recovers_el previous fuel hid Z i F :
  el_of hid i = Some F -> checked_value_total_b fuel previous hid Z (fam_total F) = true.
Proof.
  intro declared. destruct (el_total_is_variable hid i F declared) as (j & total).
  rewrite total. cbn [checked_value_total_b]. apply existsb_exists.
  exists (i, F). split; [now apply els_complete|].
  cbn [snd]. rewrite <- total. now apply eqtm_eq.
Qed.

Lemma checked_value_total_checks_origin previous fuel hid Z N E p :
  signature_checks_sound previous ->
  recover_slice_value_origin fuel previous hid Z N E p = true ->
  checked_value_total_b fuel previous hid Z E = true.
Proof.
  intros sound recovered.
  assert (checked_el : opt (displayed_family_origin hid N E p) = true ->
    forall fuel, checked_value_total_b fuel previous hid Z E = true).
  { destruct (displayed_family_origin hid N E p) as [F|] eqn:result; [|discriminate].
    intros _ search. apply displayed_family_origin_lookup in result as (i & _ & declared & -> & _).
    now apply checked_value_total_recovers_el with (i := i). }
  assert (checked_structure : opt (displayed_structure_origin previous hid Z N E p) = true ->
    forall fuel, checked_value_total_b fuel previous hid Z E = true).
  { destruct (displayed_structure_origin previous hid Z N E p) as [w|] eqn:result; [|discriminate].
    intros _ search. apply displayed_structure_origin_data in result as (Y & P & -> & _ & -> & _ & checked).
    assert (placed : star_term [] hid (Some Z) (structure Y P)).
    { eapply check_term_sound; eassumption. }
    assert (base : over_core Y (entries P)) by now inversion placed.
    now apply checked_value_total_recovers_structure with (Y := Y). }
  pose proof recovered as cases.
  destruct fuel as [|fuel]; cbn [recover_slice_value_origin] in cases;
    placement_booleans; rewrite !orb_true_iff in cases; destruct cases as [[el|structure]|pullback].
  all: try solve [auto | discriminate].
  destruct E as [| | | | | |P [|i]| | |]; try discriminate.
  destruct (displayed_pullback_args P) as [[[[[T X] B] map] arrow]|] eqn:decoded; [|discriminate].
  apply andb_true_iff in pullback as [exact_terms _].
  apply andb_true_iff in exact_terms as [source projection].
  apply eqtm_eq in source, projection. subst N p.
  cbn [checked_value_total_b]. now placement_booleans; rewrite decoded, recovered, orb_true_r.
Qed.

Lemma displayed_fixed_value_map_checks_origin previous fuel hid Z vis N E p :
  recover_slice_value_origin fuel previous hid Z N E p = true ->
  displayed_fixed_value_map_b fuel previous hid Z vis
    (wk (total entry_size vis) E) (wk (total entry_size vis) N)
    (wk (total entry_size vis) p) = true.
Proof.
  intro accepted. unfold displayed_fixed_value_map_b.
  placement_booleans; rewrite !unwk_wk, !andb_true_iff, !over_last_iff.
  split; [split; [split; now eexists|now eexists]|exact accepted].
Qed.

Theorem checked_value_total_slice_origin_cutoff hid Z N E p :
  slice_value_origin hid Z N E p ->
  exists bound leaves, structure_leaves_placed hid Z leaves /\
    forall fuel previous, bound <= fuel ->
      signature_checks_sound previous -> structure_leaves_checked previous hid Z leaves ->
      checked_value_total_b fuel previous hid Z E = true.
Proof.
  intro origin.
  destruct (recover_slice_value_origin_uniform hid Z N E p origin) as (bound & leaves & placed & accepted).
  exists bound, leaves. split; [exact placed|]. intros fuel previous enough sound checked.
  apply (checked_value_total_checks_origin previous fuel hid Z N E p sound).
  now apply accepted.
Qed.

Theorem displayed_fixed_value_map_slice_origin_cutoff hid Z vis N E p :
  slice_value_origin hid Z N E p ->
  exists bound leaves, structure_leaves_placed hid Z leaves /\
    forall fuel previous, bound <= fuel ->
      structure_leaves_checked previous hid Z leaves ->
      displayed_fixed_value_map_b fuel previous hid Z vis
        (wk (total entry_size vis) E) (wk (total entry_size vis) N)
        (wk (total entry_size vis) p) = true.
Proof.
  intro origin.
  destruct (recover_slice_value_origin_uniform hid Z N E p origin) as (bound & leaves & placed & accepted).
  exists bound, leaves. split; [exact placed|]. intros fuel previous enough checked.
  now apply displayed_fixed_value_map_checks_origin, accepted.
Qed.

(* The only callbacks for an explicit value are its own structure leaves. *)
Fixpoint value_origins_checked previous hid Z w : Prop :=
  match w with
  | pulled _ _ _ F | itself _ F => family_origins_checked previous hid Z F
  | structure _ _ => check_term previous [] hid (Some Z) w = true
  end
with family_origins_checked previous hid Z F : Prop :=
  match F with
  | Fam _ _ _ => True
  | Val w => value_origins_checked previous hid Z w
  end.

Local Definition recoverable_value hid Z w :=
  exists bound, forall fuel previous, bound <= fuel ->
    value_origins_checked previous hid Z w ->
    recover_family_origin (recover_slice_value_origin fuel previous) hid Z
      (val_source w) (val_total w) (val_map w) = true.

Local Definition recoverable_family hid Z N F :=
  exists bound, forall fuel previous, bound <= fuel ->
    family_origins_checked previous hid Z F ->
    recover_family_origin (recover_slice_value_origin fuel previous) hid Z
      N (fam_total F) (fam_map F) = true.

Scheme recovery_star_ind := Induction for star_term Sort Prop
  with recovery_family_ind := Induction for family_ok Sort Prop.
Combined Scheme recovery_ind from recovery_star_ind, recovery_family_ind.

Theorem recover_displayed_value_origin_uniform :
  forall hid Z w, star_term [] hid (Some Z) w -> recoverable_value hid Z w.
Proof.
  assert (both :
    (forall vis hid bz w, star_term vis hid bz w -> forall Z, vis = [] -> bz = Some Z ->
      recoverable_value hid Z w) /\
    (forall vis hid bz N F, family_ok vis hid bz N F -> forall Z, vis = [] -> bz = Some Z ->
      recoverable_family hid Z N F)).
  { apply recovery_ind.
    - intros vis hid bz X f N F family IH Z0 -> ->.
      destruct (IH Z0 eq_refl eq_refl) as (bound & accepted).
      exists (S bound). intros [|fuel] previous enough checked; [lia|].
      unfold recover_family_origin. apply orb_true_iff. right.
      apply recover_pullback_slice_origin, accepted; [lia|exact checked].
    - intros vis hid bz N F family IH Z0 -> ->.
      exact (IH Z0 eq_refl eq_refl).
    - intros vis hid bz Y P m mode base placed core sliced Z0 -> ->.
      exists 0. intros fuel previous _ checked.
      unfold recover_family_origin. apply orb_true_iff. right.
      apply recover_structure_slice_origin; [|exact checked].
      exact (structure_ok [] hid (Some Z0) Y P m mode base placed core sliced).
    - intros vis hid bz N variance orientation data base parts width Z0 -> ->.
      exists 0. intros fuel previous _ _.
      unfold recover_family_origin. apply orb_true_iff. left.
      placement_booleans; rewrite !andb_true_iff, !over_last_iff. split; [split; [exact base|]|].
      all: cbn [fam_total fam_map]; unfold part_of; rewrite Forall_forall in parts;
        apply parts, nth_In; unfold fib_size in width; lia.
    - intros vis hid bz i F declared Z0 -> ->.
      exists 0. intros fuel previous _ _.
      unfold recover_family_origin. apply orb_true_iff. right.
      now apply recover_el_slice_origin.
    - intros vis hid bz w allowed placed IH. cbv zeta.
      intros Z0 -> ->.
      cbn [total fam_total fam_map]. rewrite wk_zero, SignatureScope.wk_value_zero.
      exact (IH Z0 eq_refl eq_refl). }
  intros hid Z w placed. exact (Logic.proj1 both [] hid (Some Z) w placed Z eq_refl eq_refl).
Qed.

Theorem checked_value_total_pullback_cutoff hid Z X f N F :
  let w := pulled X f N F in
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_origins_checked previous hid Z w ->
    checked_value_total_b fuel previous hid Z (val_total w) = true.
Proof.
  intros w placed.
  assert (family : star_term [] hid (Some Z) (itself N F))
    by (apply itself_ok; now inversion placed).
  destruct (recover_displayed_value_origin_uniform hid Z (itself N F) family)
    as (bound & eventually).
  exists (S bound). intros [|fuel] previous enough sound checked; [lia|].
  apply (checked_value_total_checks_origin previous (S fuel) hid Z (val_source w) _
    (val_map w) sound).
  apply recover_pullback_slice_origin, eventually; [lia|exact checked].
Qed.

Theorem checked_value_total_recovers_pullback previous hid Z X f N F :
  let w := pulled X f N F in
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w -> value_origins_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
    checked_value_total_b fuel previous hid Z (val_total w) = true.
Proof.
  intros w sound placed checked.
  destruct (checked_value_total_pullback_cutoff hid Z X f N F placed) as [bound accepted].
  exists bound. intros fuel enough. now apply accepted.
Qed.

Lemma over_last_ambient_weakening vis hid t :
  over_last (total entry_size hid) t = true ->
  over_last (total entry_size (vis ++ hid)) (wk (total entry_size vis) t) = true.
Proof.
  rewrite !over_last_iff. intros [ambient <-].
  rewrite total_entry_size_app, wk_add. now exists ambient.
Qed.

Theorem displayed_fixed_value_map_cutoff hid Z vis w :
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
    value_origins_checked previous hid Z w ->
    let width := total entry_size vis in
    over_last (total entry_size (vis ++ hid)) (wk width (val_map w)) ||
      displayed_fixed_value_map_b fuel previous hid Z vis
        (wk width (val_total w)) (wk width (val_source w)) (wk width (val_map w)) = true.
Proof.
  intro placed.
  destruct (recover_displayed_value_origin_uniform hid Z w placed) as [bound accepted].
  exists bound. intros fuel previous enough checked width.
  pose proof (accepted fuel previous enough checked) as found.
  unfold recover_family_origin in found. apply orb_true_iff in found as [ambient|recorded].
  - apply orb_true_iff. left. apply andb_true_iff in ambient as [_ ambient].
    now apply over_last_ambient_weakening.
  - apply orb_true_iff. right. now apply displayed_fixed_value_map_checks_origin.
Qed.
