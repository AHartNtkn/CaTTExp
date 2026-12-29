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

Local Lemma direct_ambient_family_found hid N E p :
  over_ctx (total entry_size hid) N ->
  over_ctx (total entry_size hid) E ->
  over_ctx (total entry_size hid) p ->
  exists F, displayed_family_origin hid N E p = Some F.
Proof.
  intros N_ok E_ok p_ok. unfold displayed_family_origin.
  apply over_last_iff in N_ok, E_ok, p_ok.
  rewrite N_ok, E_ok, p_ok. eexists; reflexivity.
Qed.

Local Lemma direct_el_family_found hid i F :
  el_of hid i = Some F ->
  exists G, displayed_family_origin hid (var i) (fam_total F) (fam_map F) = Some G.
Proof.
  intro family. unfold displayed_family_origin.
  destruct (over_last (total entry_size hid) (var i) &&
    over_last (total entry_size hid) (fam_total F) &&
    over_last (total entry_size hid) (fam_map F)); [eexists; reflexivity|].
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
  recover_family_origin (recover_value_origin fuel previous) hid Z N E p = Some F ->
  exists w, recover_value_origin fuel previous hid Z N E p = Some w.
Proof.
  unfold recover_family_origin.
  destruct (displayed_family_origin hid N E p) as [G|] eqn:direct.
  - intros _. exists (itself N G). now apply direct_family_gives_value.
  - destruct (recover_value_origin fuel previous hid Z N E p) as [w|]; [|discriminate].
    intros _. now exists w.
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
  - assert (origin : displayed_structure_origin previous hid Z (val_source (structure Y P)) (gen P 0) (gen P 1)
        = Some (structure Y P)).
    { unfold displayed_structure_origin.
      rewrite (structure_source_is_core Y P base), core_arg_complete.
      assert (exact_match : exact_value_origin (core Y) (gen P 0) (gen P 1) (structure Y P)
          = Some (structure Y P)).
      { apply PullbackWitnesses.exact_value_origin_complete; [now apply structure_source_is_core|reflexivity|reflexivity]. }
      now rewrite exact_match, checked. }
    exists (structure Y P).
    destruct fuel; cbn [recover_value_origin]; now rewrite direct, origin.
Qed.

Local Lemma pulled_candidate_found previous fuel hid Z X f N F G :
  signature_checks_sound previous ->
  recover_family_origin (recover_value_origin fuel previous) hid Z N (fam_total F) (fam_map F) = Some G ->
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
          then match recover_family_origin (recover_value_origin fuel previous) hid Z base_object total_object map with
               | Some H => exact_value_origin X (val_total w) (val_map w) (pulled source arrow base_object H)
               | None => None
               end
          else None
      | None => None
      end) = Some w').
      rewrite displayed_pullback_args_complete, !(Logic.proj2 (eqtm_eq _ _) eq_refl), recovered.
      destruct (recover_family_origin_sound _ _ _ _ _ _ _
          (recover_value_origin_sound previous fuel sound hid Z) recovered)
        as (_ & total_eq & map).
      exists (pulled X f N G). apply PullbackWitnesses.exact_value_origin_complete;
        [reflexivity| |]; cbn [val_total val_map]; now rewrite total_eq, map.
Qed.

(* Only actual structure subvalues depend on the nested slice checker. *)
Fixpoint value_structures_checked previous hid Z w : Prop :=
  match w with
  | pulled _ _ _ F | itself _ F => family_structures_checked previous hid Z F
  | structure _ _ => check_term previous [] hid (Some Z) w = true
  end
with family_structures_checked previous hid Z F : Prop :=
  match F with
  | Fam _ _ _ => True
  | Val w => value_structures_checked previous hid Z w
  end.

Local Definition recoverable_value hid Z w :=
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_structures_checked previous hid Z w ->
  exists found, recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w) = Some found.

Local Definition recoverable_family hid Z N F :=
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> family_structures_checked previous hid Z F ->
  exists found, recover_family_origin (recover_value_origin fuel previous) hid Z
    N (fam_total F) (fam_map F) = Some found.

Scheme recovery_star_ind := Induction for star_term Sort Prop
  with recovery_family_ind := Induction for family_ok Sort Prop.
Combined Scheme recovery_ind from recovery_star_ind, recovery_family_ind.

(* The shape of the witness determines the search cutoff. The preceding
   signature suite can vary independently after that cutoff is chosen. *)
Theorem recover_value_origin_uniform : forall hid Z w,
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_structures_checked previous hid Z w ->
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
      exists 0. intros fuel previous _ _ _.
      assert (part_ok : forall j, j <= 1 -> over_ctx (total entry_size hid) (part_of G j)).
      { intros j small. unfold part_of. eapply Forall_forall; [exact parts|].
        apply nth_In. unfold fib_size in width. lia. }
      destruct (direct_ambient_family_found hid N (part_of G 0) (part_of G 1)
        base (part_ok 0 ltac:(lia)) (part_ok 1 ltac:(lia))) as (F & direct).
      exists F. unfold recover_family_origin. cbn [fam_total fam_map]. now rewrite direct.
    - intros vis hid bz i F declaration Z0 -> ->.
      exists 0. intros fuel previous _ _ _.
      destruct (direct_el_family_found hid i F declaration) as (G & direct).
      exists G. unfold recover_family_origin. now rewrite direct.
    - intros vis hid bz w allowed placed IH. cbv zeta.
      intros Z0 -> ->.
      destruct (IH Z0 eq_refl eq_refl) as (bound & accepted).
      exists bound. intros fuel previous enough sound checked.
      cbn [family_structures_checked total] in checked.
      rewrite SignatureScope.wk_value_zero in checked.
      destruct (accepted fuel previous enough sound checked) as (r & found).
      cbn [total]. rewrite wk_zero, SignatureScope.wk_value_zero.
      unfold recover_family_origin. cbn [fam_total fam_map].
      destruct (displayed_family_origin hid (val_source w) (val_total w) (val_map w)).
      + now eexists.
      + exists (Val r). now rewrite found. }
  intros hid Z w placed.
  exact (Logic.proj1 both [] hid (Some Z) w placed Z eq_refl eq_refl).
Qed.

Theorem recover_value_origin_complete previous :
  signature_checks_sound previous ->
  forall hid Z w, star_term [] hid (Some Z) w ->
  value_structures_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
  exists found, recover_value_origin fuel previous hid Z (val_source w) (val_total w) (val_map w) = Some found.
Proof.
  intros sound hid Z w placed checked.
  destruct (recover_value_origin_uniform hid Z w placed) as (bound & accepted).
  exists bound. intros fuel enough.
  exact (accepted fuel previous enough sound checked).
Qed.

Theorem demanded_value_projection_complete previous hid Z vis w :
  signature_checks_sound previous ->
  star_term [] hid (Some Z) w -> val_source w = core Z ->
  value_structures_checked previous hid Z w ->
  exists bound, forall fuel, bound <= fuel ->
  demanded_value_projection_b fuel previous hid Z vis
    (wk (total entry_size vis) (val_total w)) (wk (total entry_size vis) (val_map w)) = true.
Proof.
  intros sound placed source checked.
  destruct (recover_value_origin_complete previous sound hid Z w placed checked) as (bound & accepted).
  exists bound. intros fuel enough.
  destruct (accepted fuel enough) as (found & exact_witness). rewrite source in exact_witness.
  unfold demanded_value_projection_b. rewrite !unwk_wk, exact_witness.
  destruct (recover_value_origin_sound previous fuel sound _ _ _ _ _ _ exact_witness)
    as (_ & _ & total_eq & map).
  now rewrite total_eq, map, !(Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Theorem checked_value_total_pullback_cutoff hid Z X f N F :
  let w := pulled X f N F in
  star_term [] hid (Some Z) w ->
  exists bound, forall fuel previous, bound <= fuel ->
  signature_checks_sound previous -> value_structures_checked previous hid Z w ->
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
  value_structures_checked previous hid Z w ->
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
  signature_checks_sound previous -> value_structures_checked previous hid Z w ->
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
  value_structures_checked previous hid Z w ->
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
