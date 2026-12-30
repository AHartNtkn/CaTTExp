(* Eventual acceptance for the placement traversal. The premises concern
   recovery of raw origins and checking an actual slice. *)
From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import EntryChecks Equality PlaceChecks PlacementBaseTransport
  PlacesAmbientFamilies PlacesAmbientPlacement PlacesAmbientSyntax PlacesSound
  PullbackOriginComplete RelativePlacementSupport SliceWitnesses SourceMap
  SourceSubstitution StarCommaWitnesses Substitution.
Import ListNotations.

Definition placement_cutoff (test : nat -> bool) : Prop :=
  exists bound, forall fuel, bound <= fuel -> test fuel = true.

Local Lemma cutoff_and a b :
  placement_cutoff a -> placement_cutoff b -> placement_cutoff (fun n => a n && b n).
Proof.
  intros (a_bound & accepted_a) (b_bound & accepted_b).
  exists (Nat.max a_bound b_bound). intros fuel enough.
  rewrite accepted_a, accepted_b by lia. reflexivity.
Qed.

Local Lemma cutoff_step check step :
  (forall fuel, step fuel = true -> check (S fuel) = true) ->
  placement_cutoff step -> placement_cutoff check.
Proof.
  intros next (bound & accepted). exists (S bound).
  intros [|fuel] enough; [lia|]. apply next, accepted. lia.
Qed.

Local Lemma cutoff_forallb {A} (test : nat -> A -> bool) xs :
  Forall (fun x => placement_cutoff (fun n => test n x)) xs ->
  placement_cutoff (fun n => forallb (test n) xs).
Proof.
  induction 1 as [|x xs head tail IH].
  - exists 0. reflexivity.
  - exact (cutoff_and _ _ head IH).
Qed.


Local Lemma forallb_complete {A} (test : A -> bool) (P : A -> Prop) xs :
  (forall x, P x -> test x = true) -> Forall P xs -> forallb test xs = true.
Proof. intros each all. apply forallb_forall. intros x member. apply each. exact (Logic.proj1 (Forall_forall _ _) all x member). Qed.

Local Lemma closed_b_complete es : closed es -> closed_b es = true.
Proof.
  destruct es as [|[] es]; cbn [closed closed_b]; try reflexivity.
  - now rewrite andb_true_iff, !negb_true_iff, !opt_false_iff.
  - destruct es as [|[] es]; cbn [closed closed_b]; try reflexivity.
    now rewrite negb_true_iff, opt_false_iff.
Qed.

Local Lemma mode_neq_complete m n : m <> n -> negb (mode_eqb m n) = true.
Proof. destruct m, n; cbn; congruence. Qed.

Local Lemma full_entry_b_complete e : full_entry e -> full_entry_b e = true.
Proof. destruct e; cbn [full_entry full_entry_b]; tauto. Qed.

Local Lemma of_maps_b_complete A : of_maps A -> of_maps_b A = true.
Proof. induction A as [|Xs Z|k g A IH t u]; cbn [of_maps of_maps_b]; auto. Qed.

Local Lemma star_type_b_complete A : star_type A -> star_type_b A = true.
Proof.
  induction A as [|Xs Z|[|] g A IH t u]; cbn [star_type star_type_b]; auto.
  destruct A; cbn [star_type star_type_b]; tauto.
Qed.

Local Lemma recorded_list_complete es Xs rs :
  Forall2 (recorded es) Xs rs -> zipb (recorded_b es) Xs rs = true.
Proof.
  induction 1 as [|X r Xs rs head tail IH]; [reflexivity|].
  cbn [zipb]. now rewrite (Logic.proj2 (recorded_b_iff _ _ _) head), IH.
Qed.

Local Lemma not_total_b_complete es Z : not_total es Z -> not_total_b es Z = true.
Proof.
  destruct Z; cbn [not_total not_total_b]; try reflexivity.
  intro total. destruct (comp_index es n) eqn:companion; [|reflexivity].
  apply orb_true_iff. right. apply is_carrier_iff, total. unfold is_place. congruence.
Qed.

Local Lemma value_unweaken_weaken n w :
  tr_value (nat -> nat) (fun f i => var (f i)) up_ren (fun i => i - n) (wk_value n w) = w.
Proof. rewrite ren_value_as_sub. apply RelativePlacementSupport.lower_weakened_value.
Qed.

Local Lemma value_over_last_complete n w : value_over_ctx n w -> value_over_last n w = true.
Proof.
  intros [w' <-]. unfold value_over_last.
  rewrite value_unweaken_weaken. now apply eqvalue_eq.
Qed.

Local Lemma alone_complete es :
  (match es with field A _ :: es => proj_of es (target_of A) = None | _ => True end) ->
  (match es with field A _ :: es => negb (opt (proj_of es (target_of A))) | _ => true end) = true.
Proof. destruct es as [|[] es]; try reflexivity. now rewrite negb_true_iff, opt_false_iff. Qed.

Local Lemma value_fits_step_complete previous vis hid bz es w r X v s data :
  (let '(A, _, _) := declared es in A = maps [val_source w] (var X) /\
    el_of es X = Some (Fam v s data)) ->
  check_term previous (es ++ vis) hid bz w = true ->
  (value_sign w = None \/ value_sign w = Some (v, s)) ->
  recorded es (val_total w) r ->
  value_fits_step previous vis hid bz es w r = true.
Proof.
  unfold value_fits_step. destruct (declared es) as [[A rs] i].
  intros [-> family] term signs recorded. cbn [fst].
  rewrite family, term, (Logic.proj2 (recorded_b_iff _ _ _) recorded).
  rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl).
  destruct signs as [-> | ->]; [reflexivity|now destruct v, s].
Qed.

Local Lemma cell_fits_complete es ir r k g A t u v s data :
  fst (fst (declared es)) = cell k g A t u ->
  el_of es (target_of A) = Some (Fam v s data) ->
  g = gap_at s ->
  (forall i, ir = Some i -> length i = match k, A with Eq, maps _ _ => 2 | _, _ => 0 end) ->
  Forall (fun S_ => recorded es S_ r) (inputs (view (pT (cell_transport es)))) ->
  cell_fits es ir r = true.
Proof.
  intros declaration family gap arity records. unfold cell_fits.
  rewrite declaration. change (target_of (cell k g A t u)) with (target_of A).
  rewrite family, gap, Nat.eqb_refl.
  destruct ir as [i|]; [rewrite (arity i eq_refl), Nat.eqb_refl|].
  all: cbn [andb]; eapply forallb_complete; [|exact records]; intros; now apply recorded_b_iff.
Qed.

Local Lemma star_fits_step_complete previous vis hid bz es F G :
  closed es ->
  check_term previous (es ++ vis) hid bz F = true ->
  check_term previous (es ++ vis) hid bz G = true ->
  val_source F = val_source G ->
  same_sign (value_sign F) (value_sign G) ->
  star_fits_step previous vis hid bz es F G = true.
Proof.
  intros closed left right source sign. unfold star_fits_step.
  rewrite (closed_b_complete _ closed), left, right, source, (Logic.proj2 (eqtm_eq _ _) eq_refl).
  destruct (value_sign F) as [[a b]|], (value_sign G) as [[a' b']|]; try reflexivity.
  cbn [same_sign] in sign. injection sign as <- <-. now destruct a, b.
Qed.

Local Definition between_b (previous : signature_checks) m vis hid bz es Xs Z :=
  match m with
  | AnySignature => forallb (check_cov previous (es ++ vis) hid bz) Xs &&
      check_cov previous (es ++ vis) hid bz Z && not_total_b es Z
  | FirstOnly => forallb (check_cov previous (es ++ vis) hid bz) Xs &&
      match Z with var i => is_carrier es i | _ => false end
  | LastOnly => check_cov previous (es ++ vis) hid bz Z && not_total_b es Z &&
      existsb (fun i => check_from previous vis hid bz es (nth i Xs (var 0)) &&
        forallb (check_fixed previous (es ++ vis) hid bz) (firstn i Xs ++ skipn (S i) Xs))
        (seq 0 (length Xs))
  end.

Local Lemma selected_source previous vis hid bz es Ks X Ks' :
  check_from previous vis hid bz es X = true ->
  forallb (check_fixed previous (es ++ vis) hid bz) Ks = true ->
  forallb (check_fixed previous (es ++ vis) hid bz) Ks' = true ->
  existsb (fun i => check_from previous vis hid bz es (nth i (Ks ++ X :: Ks') (var 0)) &&
    forallb (check_fixed previous (es ++ vis) hid bz)
      (firstn i (Ks ++ X :: Ks') ++ skipn (S i) (Ks ++ X :: Ks')))
    (seq 0 (length (Ks ++ X :: Ks'))) = true.
Proof.
  intros source before after. apply existsb_exists. exists (length Ks). split.
  - apply in_seq. rewrite length_app. cbn [length]. lia.
  - rewrite app_nth2 by lia. rewrite firstn_app, firstn_all, skipn_app.
    replace (length Ks - length Ks) with 0 by lia.
    replace (S (length Ks) - length Ks) with 1 by lia.
    rewrite (skipn_all2 (n := S (length Ks)) Ks) by lia. cbn [skipn firstn nth app].
    now rewrite app_nil_r, forallb_app, source, before, after.
Qed.

(* The checker chooses [Some top] as its fallback for a nested signature.
   In the frames reached from signature checking, an absent base carries
   no hidden entries. *)
Local Definition base_choice (hid : list entry) (old new : option tm) :=
  new = old \/ hid = [] /\ new <> None.
Local Definition aligned_base (hid : list entry) (bz : option tm) := bz = None -> hid = [].

Local Lemma choose_nested_base hid bz b bz' :
  (b = bz \/ bz = None) -> base_choice hid bz bz' -> aligned_base hid bz' ->
  base_choice hid b bz' \/
  (bz' = None /\ base_choice hid b (Some top)).
Proof.
  intros [->| ->] choice aligned; [now left|].
  destruct bz' as [Z|].
  - left. destruct choice as [different|[empty _]]; [discriminate|].
    right. split; [exact empty|discriminate].
  - destruct b as [B|].
    + right. split; [reflexivity|]. right. split; [now apply aligned|discriminate].
    + now left; left.
Qed.

Local Lemma base_choice_fixed vis hid bz bz' t :
  base_choice hid bz bz' -> fixed vis hid bz t -> fixed vis hid bz' t.
Proof.
  intros [->|[-> present]] valid; [exact valid|].
  destruct bz' as [Z|]; [now apply fixed_retarget_empty_hidden with (bz := bz)|contradiction].
Qed.

Local Lemma base_choice_map vis hid bz bz' N P n :
  base_choice hid bz bz' -> fixed_map vis hid bz N P n -> fixed_map vis hid bz' N P n.
Proof.
  intros [->|[-> present]] valid; [exact valid|].
  destruct bz' as [Z|]; [now apply fixed_map_retarget_empty_hidden with (bz := bz)|contradiction].
Qed.

Local Lemma base_choice_empty hid bz bz' :
  base_choice hid bz bz' -> base_choice [] bz bz'.
Proof. intros [same|[_ present]]; [now left|now right]. Qed.

Local Lemma fixed_step_ambient_cutoff vis hid bz t :
  over_ctx (total entry_size (vis ++ hid)) t ->
  placement_cutoff (fun n => fixed_b n vis hid bz t).
Proof.
  intro ambient. exists 1. intros [|fuel] enough; [lia|].
  change (fixed_step (checks_at fuel) fuel vis hid bz t = true).
  unfold fixed_step. rewrite (Logic.proj2 (over_last_iff _ _) ambient). reflexivity.
Qed.

Local Lemma cov_ambient_cutoff vis hid bz t :
  over_ctx (total entry_size (vis ++ hid)) t ->
  placement_cutoff (fun n => cov_b n vis hid bz t).
Proof.
  intro ambient. eapply cutoff_step; [|exact (fixed_step_ambient_cutoff _ _ bz _ ambient)].
  intros fuel prior. change (cov_step (checks_at fuel) vis hid bz t = true).
  unfold cov_step, fixed_b in *. now rewrite prior.
Qed.

Local Lemma fixed_step_core_cutoff vis hid Z :
  placement_cutoff (fun n => fixed_b n vis hid (Some Z) (wk (total entry_size vis) (core Z))).
Proof.
  exists 1. intros [|fuel] enough; [lia|].
  change (fixed_step (checks_at fuel) fuel vis hid (Some Z) (wk (total entry_size vis) (core Z)) = true).
  unfold fixed_step. rewrite unwk_wk, (Logic.proj2 (eqtm_eq _ _) eq_refl).
  assert (weakened : over_last (total entry_size vis) (wk (total entry_size vis) (core Z)) = true).
  { apply over_last_iff. now exists (core Z). }
  rewrite weakened. now rewrite !orb_true_l, orb_true_r.
Qed.

Local Lemma ordinary_source_cutoff vis hid bz es flip g i N P n x :
  carrier_at es i -> g <= 1 ->
  placement_cutoff (fun fuel => fixed_b fuel (es ++ vis) hid bz N) ->
  placement_cutoff (fun fuel => fixed_b fuel (es ++ vis) hid bz P) ->
  placement_cutoff (fun fuel => over_last (total entry_size (es ++ vis ++ hid)) n ||
    match bz with
    | Some Z => displayed_fixed_value_map_b fuel (checks_at fuel) hid Z (es ++ vis) N P n
    | None => false
    end) ->
  placement_cutoff (fun fuel => from_b fuel vis hid bz es
    (gen (comma_ob_sg flip g N (var i) P n x) 0)).
Proof.
  intros carrier gap fixedN fixedP map.
  eapply cutoff_step; [|exact (cutoff_and _ _ fixedN (cutoff_and _ _ fixedP map))].
  intros fuel prior. rewrite !andb_true_iff in prior.
  destruct prior as [N_ok [P_ok map_ok]].
  change (from_step (checks_at fuel) fuel vis hid bz es
    (gen (comma_ob_sg flip g N (var i) P n x) 0) = true).
  cbn [from_step]. apply orb_true_iff. left.
  apply existsb_exists. exists flip. split; [destruct flip; cbn; auto|].
  rewrite SliceWitnesses.comma_args_complete.
  apply is_carrier_iff in carrier. apply Nat.leb_le in gap.
  unfold fixed_b in N_ok, P_ok. now rewrite carrier, gap, N_ok, P_ok.
Qed.

Local Lemma variable_source_cutoff vis hid bz es i :
  carrier_at es i -> placement_cutoff (fun fuel => from_b fuel vis hid bz es (var i)).
Proof.
  intro carrier. exists 1. intros [|fuel] enough; [lia|].
  change (is_carrier es i = true). now apply is_carrier_iff.
Qed.

Local Lemma ambient_source_map_cutoff vis hid bz es N P n :
  over_ctx (total entry_size ((es ++ vis) ++ hid)) n ->
  placement_cutoff (fun fuel => over_last (total entry_size (es ++ vis ++ hid)) n ||
    match bz with
    | Some Z => displayed_fixed_value_map_b fuel (checks_at fuel) hid Z (es ++ vis) N P n
    | None => false
    end).
Proof.
  intro map. exists 0. intros fuel enough. apply orb_true_iff. left.
  apply over_last_iff. now rewrite app_assoc.
Qed.

Local Lemma star_comma_args_complete flip N X F x M G r :
  N <> X ->
  star_comma_args (star_comma_sg flip N X F x M G r) X = Some (flip, N, F, x, M, G).
Proof.
  intro distinct. destruct flip.
  - set (P := star_comma_sg true N X F x M G r).
    set (a := pulled (var 2) (var 0) (wk 3 N) (wk_fam 3 F)).
    set (b := pulled (var 2)
      (match x with Some t => thenm (var 2) (wk 3 X) (wk 3 M) (var 1) (wk 3 t) | None => var 1 end)
      (wk 3 M) (wk_fam 3 G)).
    change ((match star_comma_at P X r false b a with
      | Some arguments => Some arguments | None => star_comma_at P X r true a b end) =
      Some (true, N, F, x, M, G)).
    (* An earlier successful parse would make its carrier leg equal to N. *)
    assert (wrong : star_comma_at P X r false b a = None).
    { unfold b, a. destruct x as [arrow|]; [reflexivity|].
      unfold star_comma_at. cbn beta iota zeta.
      rewrite !unwk_wk, !StarCommaWitnesses.undo_family_weakening.
      destruct (eqsg P (star_comma_sg false M X G None N F r)) eqn:same; [|reflexivity].
      apply eqsg_eq in same. unfold P in same.
      pose proof (f_equal (fun Q => nth_error (entries Q) 1) same) as second.
      change (Some (field (maps [var 1] (wk 2 N)) [Some 1]) =
        Some (field (maps [var 1] (wk 2 X)) [Some 1])) in second.
      injection second as second.
      apply (f_equal (unwk 2)) in second. rewrite !unwk_wk in second. contradiction. }
    rewrite wrong. unfold P, a, b. exact (StarCommaWitnesses.star_comma_at_complete true N X F x M G r 0 1).
  - set (P := star_comma_sg false N X F x M G r).
    set (a := pulled (var 2) (var 1) (wk 3 N) (wk_fam 3 F)).
    set (b := pulled (var 2)
      (match x with Some t => thenm (var 2) (wk 3 X) (wk 3 M) (var 0) (wk 3 t) | None => var 0 end)
      (wk 3 M) (wk_fam 3 G)).
    change ((match star_comma_at P X r false a b with
      | Some arguments => Some arguments | None => star_comma_at P X r true b a end) =
      Some (false, N, F, x, M, G)).
    unfold P, a, b. now rewrite (StarCommaWitnesses.star_comma_at_complete false N X F x M G r 1 0).
Qed.

Local Lemma fixed_not_local_carrier vis hid bz es i :
  carrier_at es i -> ~ fixed (es ++ vis) hid bz (var i).
Proof.
  intros carrier fixed.
  apply carrier_at_inside in carrier.
  assert (visible : i < total entry_size (es ++ vis)).
  { rewrite total_entry_size_app. lia. }
  inversion fixed; subst.
  - match goal with ambient : over_ctx _ _ |- _ => destruct ambient as [t same] end.
    destruct t; try discriminate.
    change (var (total entry_size ((es ++ vis) ++ hid) + n) = var i) in same.
    injection same. rewrite total_entry_size_app. lia.
  - match goal with
    | same : wk _ ?t = var i |- _ =>
      destruct t; try discriminate
    end.
    match goal with same : wk _ (var ?n) = var i |- _ =>
      change (var (total entry_size (es ++ vis) + n) = var i) in same; injection same; lia
    end.
Qed.

Local Lemma star_source_step_complete previous fuel vis hid bz es flip i N F x M G r :
  carrier_at es i -> N <> var i -> (x = None -> M = var i) ->
  check_fixed previous (es ++ vis) hid bz N = true ->
  check_family previous (es ++ vis) hid bz N F = true ->
  check_family previous (es ++ vis) hid bz M G = true ->
  from_step previous fuel vis hid bz es (gen (star_comma_sg flip N (var i) F x M G r) 0) = true.
Proof.
  intros carrier distinct absent fixed familyF familyG.
  unfold from_step. cbv beta iota zeta. apply orb_true_iff. right.
  apply existsb_exists. exists i. split.
  - apply in_seq. apply carrier_at_inside in carrier. lia.
  - rewrite (Logic.proj2 (is_carrier_iff _ _) carrier).
    rewrite (star_comma_args_complete flip N (var i) F x M G r distinct).
    rewrite fixed, familyF, familyG.
    destruct x as [arrow|]; [reflexivity|].
    rewrite (absent eq_refl). now apply eqtm_eq.
Qed.

Local Lemma signature_core_arg_complete Z es :
  over_core Z es -> signature_core_arg es = Some Z.
Proof.
  unfold signature_core_arg, over_core.
  destruct (rev es) as [|e [|f rest]]; [contradiction|now destruct e|].
  destruct e; intros base; try contradiction. destruct f; try contradiction.
  - rewrite base, unwk_wk. apply PullbackOriginComplete.core_arg_complete.
  - rewrite base, unwk_wk. apply PullbackOriginComplete.core_arg_complete.
Qed.

Section PlacementCutoffs.
Context
  (origin_check : forall hid Z N E p, slice_value_origin hid Z N E p ->
    placement_cutoff (fun n => recover_slice_value_origin n (checks_at n) hid Z N E p))
  (slice_check : forall hid Z P,
    placed (mode_of P) [] hid (Some Z) P -> over_core Z (entries P) ->
    sliced hid Z [] (entries P) ->
    placement_cutoff (fun n => sliced_b n hid Z [] (entries P))).


Local Definition cov_cutoff vis hid bz t := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => cov_b n vis hid bz' t).
Local Definition placed_cutoff m vis hid bz P := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => placed_b n m vis hid bz' P).
Local Definition entries_cutoff m vis hid bz es := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => entries_b n m vis hid bz' es).
Local Definition entry_cutoff m vis hid bz es e := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => entry_b n m vis hid bz' es e).
Local Definition between_cutoff m vis hid bz es Xs Z := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => between_b (checks_at n) m vis hid bz' es Xs Z).

Local Definition from_cutoff vis hid bz es t := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => from_b n vis hid bz' es t).
Local Definition term_cutoff vis hid bz w := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => term_b n vis hid bz' w).
Local Definition family_cutoff vis hid bz N F := forall bz',
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => family_b n vis hid bz' N F).

Local Lemma fixed_cutoff vis hid bz t :
  fixed vis hid bz t -> placement_cutoff (fun n => fixed_b n vis hid bz t).
Proof.
  intros [vis' hid' bz' t' ambient|vis' hid' Z N E p origin|vis' hid' Z].
  - now apply fixed_step_ambient_cutoff.
  - eapply cutoff_step; [|exact (origin_check hid' Z N E p origin)].
    intros fuel prior.
    change (fixed_step (checks_at fuel) fuel vis' hid' (Some Z) (wk (total entry_size vis') E) = true).
    unfold fixed_step. apply orb_true_iff. right. apply andb_true_iff. split.
    + apply over_last_iff. now exists E.
    + rewrite unwk_wk. apply orb_true_iff. right.
      exact (checked_value_total_checks_origin _ _ _ _ _ _ _ (checks_at_sound fuel) prior).
  - apply fixed_step_core_cutoff.
Qed.

Local Lemma map_cutoff vis hid bz es N P n :
  fixed_map (es ++ vis) hid bz N P n ->
  placement_cutoff (fun fuel => over_last (total entry_size (es ++ vis ++ hid)) n ||
    match bz with
    | Some Z => displayed_fixed_value_map_b fuel (checks_at fuel) hid Z (es ++ vis) N P n
    | None => false
    end).
Proof.
  intro map. inversion map; subst.
  - now apply ambient_source_map_cutoff.
  - match goal with
    | origin : slice_value_origin hid ?Z ?S ?E ?p |- _ =>
      destruct (origin_check _ _ _ _ _ origin) as (bound & accepted)
    end.
    exists bound. intros fuel enough. apply orb_true_iff. right.
    apply displayed_fixed_value_map_checks_origin. now apply accepted.
Qed.

Local Lemma list_cov_cutoff vis hid bz bz' xs (all : Forall (cov vis hid bz) xs) :
  Forall_all tm (cov vis hid bz) (fun t _ => cov_cutoff vis hid bz t) xs all ->
  base_choice hid bz bz' -> aligned_base hid bz' ->
  placement_cutoff (fun n => forallb (cov_b n vis hid bz') xs).
Proof.
  intros prior choice aligned. apply cutoff_forallb.
  induction prior; constructor; auto.
Qed.

Theorem placement_checks_eventually :
  (forall vis hid bz t, cov vis hid bz t -> cov_cutoff vis hid bz t) /\
  (forall m vis hid bz P, placed m vis hid bz P -> placed_cutoff m vis hid bz P) /\
  (forall m vis hid bz es, all_entries m vis hid bz es -> entries_cutoff m vis hid bz es) /\
  (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_cutoff m vis hid bz es e) /\
  (forall vis hid bz es t, from_carrier vis hid bz es t -> from_cutoff vis hid bz es t) /\
  (forall vis hid bz w, star_term vis hid bz w -> term_cutoff vis hid bz w) /\
  (forall vis hid bz N F, family_ok vis hid bz N F -> family_cutoff vis hid bz N F).
Proof.
  assert (all :
    (forall vis hid bz t, cov vis hid bz t -> cov_cutoff vis hid bz t) /\
    (forall vis hid bz t, fixed vis hid bz t -> True) /\
    (forall m vis hid bz P, placed m vis hid bz P -> placed_cutoff m vis hid bz P) /\
    (forall m vis hid bz es, all_entries m vis hid bz es -> entries_cutoff m vis hid bz es) /\
    (forall m vis hid bz es e, entry_ok m vis hid bz es e -> entry_cutoff m vis hid bz es e) /\
    (forall m vis hid bz es Xs T, between m vis hid bz es Xs T -> between_cutoff m vis hid bz es Xs T) /\
    (forall vis hid bz es t, from_carrier vis hid bz es t -> from_cutoff vis hid bz es t) /\
    (forall vis hid bz N P n, fixed_map vis hid bz N P n -> True) /\
    (forall vis hid bz w, star_term vis hid bz w -> term_cutoff vis hid bz w) /\
    (forall vis hid bz N F, family_ok vis hid bz N F -> family_cutoff vis hid bz N F) /\
    (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> True) /\
    (forall hid Z vis Xs q, list_over hid Z vis Xs q -> True) /\
    (forall hid Z vis es, sliced hid Z vis es -> True) /\
    (forall hid Z N E p, slice_value_origin hid Z N E p -> True)).
  2: { destruct all as (cov & _ & placed & entries & entry & _ & carrier & _ & star & family & _).
       repeat split; assumption. }
  apply ambient_placement_ind; try solve [intros; exact I].
  - intros vis hid bz t fixed _ bz' choice aligned.
    eapply cutoff_step; [|apply fixed_cutoff; eapply base_choice_fixed; eassumption].
    intros fuel fixed_b'. change (cov_step (checks_at fuel) vis hid bz' t = true).
    unfold cov_step, fixed_b in *. now rewrite fixed_b'.
  - intros vis hid bz i place bz' choice aligned. exists 1.
    intros [|fuel] enough; [lia|].
    change (cov_step (checks_at fuel) vis hid bz' (var i) = true).
    unfold cov_step. apply orb_true_iff. right. now apply opt_true_iff.
  - intros vis hid bz b P i m carrier index direction based placed IH bz' choice aligned.
    apply is_carrier_iff in carrier. apply Nat.ltb_lt in index. subst m.
    destruct (choose_nested_base _ _ _ _ based choice aligned) as [main|[-> alternate]].
    + eapply cutoff_step; [|exact (IH bz' main aligned)].
      intros fuel prior. change (cov_step (checks_at fuel) vis hid bz' (gen P i) = true).
      unfold cov_step, mode_of, placed_b in *. rewrite index, carrier, prior. now rewrite orb_true_l, orb_true_r.
    + eapply cutoff_step; [|exact (IH (Some top) alternate ltac:(discriminate))].
      intros fuel prior. change (cov_step (checks_at fuel) vis hid None (gen P i) = true).
      unfold cov_step, mode_of, placed_b in *. rewrite index, carrier, prior. now rewrite !orb_true_r.
  - intros m vis hid bz P entries IH full closed bz' choice aligned.
    eapply cutoff_step; [|exact (IH bz' choice aligned)].
    intros fuel prior. change (placed_step (checks_at fuel) m vis hid bz' P = true).
    unfold placed_step, entries_b in *. rewrite prior, (closed_b_complete _ closed).
    cbn [andb]. rewrite andb_true_r.
    eapply forallb_complete; [|exact full]; intros; now apply full_entry_b_complete.
  - intros m vis hid bz bz' choice aligned. exists 1. now intros [|fuel] enough; [lia|].
  - intros m vis hid bz e es tail tailIH head headIH bz' choice aligned.
    eapply cutoff_step; [|exact (cutoff_and _ _ (tailIH bz' choice aligned) (headIH bz' choice aligned))].
    intros fuel prior. exact prior.
  - intros m vis hid bz es closed bz' choice aligned. exists 1.
    intros [|fuel] enough; [lia|]. now apply closed_b_complete.
  - intros m vis hid bz es B mode fixed _ bz' choice aligned.
    eapply cutoff_step; [|apply fixed_cutoff; eapply base_choice_fixed; eassumption].
    intros fuel prior. change (entry_step (checks_at fuel) m vis hid bz' (carrier :: es) (proj B) = true).
    cbn [entry_step]. rewrite (mode_neq_complete _ _ mode). exact prior.
  - intros m vis hid bz es v s mode shape bz' choice aligned. exists 1.
    intros [|fuel] enough; [lia|].
    change (entry_step (checks_at fuel) m vis hid bz' es (el v s) = true).
    cbn [entry_step]. rewrite (mode_neq_complete _ _ mode). cbn [andb].
    destruct es as [|[] es]; try contradiction; [reflexivity|].
    apply opt_true_iff. destruct choice as [->|[_ present]]; assumption.
  - intros m vis hid bz es A r closed maps records sides IH target bz' choice aligned.
    eapply cutoff_step; [|exact (IH bz' choice aligned)].
    intros fuel prior. change (entry_step (checks_at fuel) m vis hid bz' es (field A r) = true).
    cbn [entry_step]. rewrite (closed_b_complete _ closed), (of_maps_b_complete _ maps).
    destruct (base_type A) as [Xs T] eqn:boundary; cbn [fst snd] in *.
    rewrite (recorded_list_complete _ _ _ records).
    destruct (el_of es (target_of A)) as [fam|] eqn:family; cbn [opt andb].
    + assert (present : Some fam <> None) by discriminate.
      destruct (target present) as [star width].
      rewrite (star_type_b_complete _ star), width, Nat.eqb_refl.
      unfold between_b in prior. now rewrite width in prior.
    + exact prior.
  - intros m vis hid bz es A r w mode projection earlier bz' choice aligned. exists 1.
    intros [|fuel] enough; [lia|].
    change (entry_step (checks_at fuel) m vis hid bz' (field A r :: es) (over w) = true).
    cbn [entry_step]. rewrite (mode_neq_complete _ _ mode), (Logic.proj2 (over_last_iff _ _) earlier).
    now apply opt_true_iff.
  - intros m vis hid bz es w r X v s G mode earlier alone declaration term termIH signs record bz' choice aligned.
    eapply cutoff_step; [|exact (termIH bz' choice aligned)].
    intros fuel prior. change (entry_step (checks_at fuel) m vis hid bz' es (over_value w r) = true).
    cbn [entry_step].
    rewrite (mode_neq_complete _ _ mode), (value_over_last_complete _ _ earlier), (alone_complete _ alone).
    cbn [andb]. eapply value_fits_step_complete; eassumption.
  - intros m vis hid bz es w c i r k g A t u v s G mode earlier alone declaration family gap arity record bz' choice aligned.
    exists 1. intros [|fuel] enough; [lia|].
    change (entry_step (checks_at fuel) m vis hid bz' es (over_cell w c i r) = true).
    cbn [entry_step]. rewrite (mode_neq_complete _ _ mode), (alone_complete _ alone).
    assert (past : forallb (over_last (from_declaration es)) (w :: c :: i) = true)
      by (eapply forallb_complete; [|exact earlier]; intros; now apply over_last_iff).
    rewrite past. cbn [andb].
    eapply cell_fits_complete; try eassumption. now intros i' [= <-].
  - intros m vis hid bz es k F G r bs mode closed Fterm FIH Gterm GIH source signs
      last lastIH other otherIH target targetIH boundaries record bz' choice aligned.
    pose proof (FIH bz' choice aligned) as left.
    pose proof (GIH bz' choice aligned) as right.
    pose proof (targetIH bz' (base_choice_empty _ _ _ choice) (fun _ => eq_refl)) as target'.
    assert (source' : placement_cutoff (fun n =>
      if mode_eqb m LastOnly then from_b n vis hid bz' es (val_source F)
      else cov_b n (es ++ vis) hid bz' (val_source F))).
    { destruct m; [contradiction| |].
      - now apply lastIH.
      - apply otherIH; [discriminate|exact choice|exact aligned]. }
    eapply cutoff_step; [|exact (cutoff_and _ _ (cutoff_and _ _ left right)
      (cutoff_and _ _ source' target'))].
    intros fuel prior. rewrite !andb_true_iff in prior.
    destruct prior as [[left' right'] [source_ok target_ok]].
    change (entry_step (checks_at fuel) m vis hid bz' es (star_cell k F G r bs) = true).
    cbn [entry_step]. rewrite (mode_neq_complete _ _ mode).
    rewrite (star_fits_step_complete _ _ _ _ _ _ _ closed left' right' source signs).
    change (from_b fuel vis hid bz' es (val_source F)) with
      (check_from (checks_at fuel) vis hid bz' es (val_source F)) in source_ok.
    change (cov_b fuel (es ++ vis) hid bz' (val_source F)) with
      (check_cov (checks_at fuel) (es ++ vis) hid bz' (val_source F)) in source_ok.
    unfold cov_b, from_b in source_ok, target_ok.
    rewrite source_ok, target_ok, (Logic.proj2 (recorded_b_iff _ _ _) record).
    rewrite !andb_true_l, andb_true_r.
    change ((match bs with [] => true | _ => eqk k Eq && Nat.even (length bs) end) = true).
    apply EntryChecks.star_cell_faces_iff. exact boundaries.
  - intros vis hid bz es w r X v s G earlier alone declaration term termIH signs record bz' choice aligned.
    eapply cutoff_step; [|exact (termIH bz' choice aligned)].
    intros fuel prior. change (entry_step (checks_at fuel) AnySignature vis hid bz' es (over_value_first w r) = true).
    cbn [entry_step mode_eqb]. rewrite (value_over_last_complete _ _ earlier), (alone_complete _ alone).
    cbn [andb]. eapply value_fits_step_complete; eassumption.
  - intros vis hid bz es w r k g A t u v s G earlier alone declaration family gap record bz' choice aligned.
    exists 1. intros [|fuel] enough; [lia|].
    change (entry_step (checks_at fuel) AnySignature vis hid bz' es (over_cell_first w r) = true).
    cbn [entry_step mode_eqb]. rewrite (Logic.proj2 (over_last_iff _ _) earlier), (alone_complete _ alone).
    cbn [andb]. eapply cell_fits_complete; try eassumption. discriminate.
  - intros vis hid bz es F G r bs closed Fterm FIH Gterm GIH source signs
      cov_source sourceIH cov_target targetIH record bz' choice aligned.
    pose proof (FIH bz' choice aligned) as left.
    pose proof (GIH bz' choice aligned) as right.
    pose proof (sourceIH bz' choice aligned) as source'.
    pose proof (targetIH bz' (base_choice_empty _ _ _ choice) (fun _ => eq_refl)) as target'.
    eapply cutoff_step; [|exact (cutoff_and _ _ (cutoff_and _ _ left right)
      (cutoff_and _ _ source' target'))].
    intros fuel prior. rewrite !andb_true_iff in prior.
    destruct prior as [[left' right'] [source_ok target_ok]].
    change (entry_step (checks_at fuel) AnySignature vis hid bz' es
      (star_cell_first F G r bs) = true).
    cbn [entry_step mode_eqb]. rewrite (star_fits_step_complete _ _ _ _ _ _ _ closed left' right' source signs).
    unfold cov_b, from_b in source_ok, target_ok.
    now rewrite source_ok, target_ok, (Logic.proj2 (recorded_b_iff _ _ _) record).
  - intros m vis hid bz es Xs T -> sources sourcesIH target targetIH nontotal bz' choice aligned.
    destruct (cutoff_and _ _
      (list_cov_cutoff _ _ _ _ _ _ sourcesIH choice aligned) (targetIH bz' choice aligned))
      as (bound & accepted).
    exists bound. intros fuel enough. specialize (accepted fuel enough).
    unfold between_b. rewrite (not_total_b_complete _ _ nontotal). now rewrite andb_true_r.
  - intros m vis hid bz es Xs i -> sources sourcesIH carrier bz' choice aligned.
    destruct (list_cov_cutoff _ _ _ _ _ _ sourcesIH choice aligned) as (bound & accepted).
    exists bound. intros fuel enough. unfold between_b.
    rewrite (Logic.proj2 (is_carrier_iff _ _) carrier), andb_true_r.
    exact (accepted fuel enough).
  - intros m vis hid bz es Ks X Ks' T -> before _ source sourceIH after _ target targetIH nontotal bz' choice aligned.
    assert (fixed_list : forall xs, Forall (fixed (es ++ vis) hid bz) xs ->
      placement_cutoff (fun n => forallb (fixed_b n (es ++ vis) hid bz') xs)).
    { intros xs valid. apply cutoff_forallb. induction valid; constructor; auto.
      apply fixed_cutoff. eapply base_choice_fixed; eassumption. }
    pose proof (sourceIH bz' choice aligned) as carrier.
    destruct (cutoff_and _ _ (targetIH bz' choice aligned)
      (cutoff_and _ _ carrier (cutoff_and _ _ (fixed_list _ before) (fixed_list _ after))))
      as (bound & accepted).
    exists bound. intros fuel enough. specialize (accepted fuel enough).
    rewrite !andb_true_iff in accepted. destruct accepted as [target' [carrier' [before' after']]].
    unfold between_b, cov_b in *. rewrite target', (not_total_b_complete _ _ nontotal). cbn [andb].
    apply selected_source; assumption.
  - intros vis hid bz es i carrier bz' choice aligned.
    now apply variable_source_cutoff.
  - intros vis hid bz es i N P n x flip g carrier gap fixedN _ fixedP _ map _ bz' choice aligned.
    apply ordinary_source_cutoff; try assumption.
    + apply fixed_cutoff. eapply base_choice_fixed; eassumption.
    + apply fixed_cutoff. eapply base_choice_fixed; eassumption.
    + apply map_cutoff. eapply base_choice_map; eassumption.
  - intros vis hid bz es i N F x M G flip r carrier absent fixedN _ familyF FIH familyG GIH bz' choice aligned.
    pose proof (fixed_cutoff _ _ _ _ (base_choice_fixed _ _ _ _ _ choice fixedN)) as fixed'.
    pose proof (FIH bz' choice aligned) as F'.
    pose proof (GIH bz' choice aligned) as G'.
    eapply cutoff_step; [|exact (cutoff_and _ _ fixed' (cutoff_and _ _ F' G'))].
    intros fuel prior. rewrite !andb_true_iff in prior.
    destruct prior as [fixed_ok [F_ok G_ok]].
    change (from_step (checks_at fuel) fuel vis hid bz' es
      (gen (star_comma_sg flip N (var i) F x M G r) 0) = true).
    apply star_source_step_complete; try assumption.
    intros ->. now apply (fixed_not_local_carrier vis hid bz es i carrier).
  - intros vis hid bz S t N F family IH bz' choice aligned.
    eapply cutoff_step; [|exact (IH bz' choice aligned)]. intros fuel prior. exact prior.
  - intros vis hid bz N F family IH bz' choice aligned.
    eapply cutoff_step; [|exact (IH bz' choice aligned)]. intros fuel prior. exact prior.
  - intros vis hid bz X P m direction base baseIH placement placementIH over slice _ bz' choice aligned.
    assert (base_check : placement_cutoff (fun n => cov_b n vis hid bz' X ||
      match bz' with Some Z => eqtm X (wk (total entry_size vis) Z) | None => false end)).
    { destruct baseIH as [covariance IH|same _].
      - destruct (IH bz' choice aligned) as (bound & accepted).
        exists bound. intros fuel enough. apply orb_true_iff. left. now apply accepted.
      - destruct choice as [->|[-> present]].
        + exists 0. intros fuel enough. apply orb_true_iff. right.
          destruct bz as [Z|]; [|discriminate].
          cbn [option_map] in same. injection same as <-. now apply eqtm_eq.
        + destruct bz as [Z|]; [|discriminate].
          cbn [option_map] in same. injection same as <-.
          assert (over_base : over_ctx (total entry_size (vis ++ [])) (wk (total entry_size vis) Z)).
          { rewrite app_nil_r. now exists Z. }
          destruct (cov_ambient_cutoff _ _ bz' _ over_base) as (bound & accepted).
          exists bound. intros fuel enough. apply orb_true_iff. left. now apply accepted. }
    subst m.
    pose proof (placementIH (Some X) (or_introl eq_refl) ltac:(discriminate)) as placed'.
    pose proof (slice_check (vis ++ hid) X P placement over slice) as sliced'.
    eapply cutoff_step; [|exact (cutoff_and _ _ base_check (cutoff_and _ _ placed' sliced'))].
    intros fuel prior. rewrite !andb_true_iff in prior.
    destruct prior as [base_ok [placed_ok sliced_ok]].
    change (term_step (checks_at fuel) vis hid bz' (structure X P) = true).
    unfold cov_b in base_ok. unfold placed_b, mode_of in placed_ok. unfold sliced_b in sliced_ok.
    cbn [term_step]. now rewrite base_ok, placed_ok, (Logic.proj2 (over_core_b_iff _ _) over), sliced_ok.
  - intros vis hid bz N v s G ambient data width bz' choice aligned.
    exists 1. intros [|fuel] enough; [lia|].
    change (family_step (checks_at fuel) vis hid bz' N (Fam v s G) = true).
    cbn [family_step]. apply orb_true_iff. left.
    rewrite (Logic.proj2 (over_last_iff _ _) ambient), width, Nat.eqb_refl.
    cbn [andb]. rewrite andb_true_r.
    eapply forallb_complete; [|exact data]. intros; now apply over_last_iff.
  - intros vis hid bz i F lookup bz' choice aligned.
    destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ lookup) as (v & s & G & -> & _).
    exists 1. intros [|fuel] enough; [lia|].
    change (family_step (checks_at fuel) vis hid bz' (var i) (Fam v s (vs G fib_size)) = true).
    cbn [family_step]. apply orb_true_iff. right. rewrite lookup. now apply eqfam_eq.
  - intros vis hid bz w present term IH k bz' choice aligned.
    assert (present' : bz' <> None).
    { destruct choice as [->|[_ present']]; assumption. }
    eapply cutoff_step; [|exact (IH bz' choice aligned)].
    intros fuel prior. destruct bz' as [Z|]; [|contradiction].
    change (family_step (checks_at fuel) vis hid (Some Z)
      (wk (total entry_size vis) (val_source w)) (Val (wkv (total entry_size vis) w)) = true).
    unfold family_step, wkv. rewrite value_unweaken_weaken.
    rewrite (Logic.proj2 (eqvalue_eq _ _) eq_refl).
    change (wk_value (total entry_size vis) w) with (wkv (total entry_size vis) w).
    rewrite (PlaceChecks.val_source_wkv _ _ _ _ _ term), (Logic.proj2 (eqtm_eq _ _) eq_refl).
    exact prior.
Qed.
Theorem first_or_last_b_eventually P :
  first_or_last P -> placement_cutoff (fun n => first_or_last_b n P).
Proof.
  destruct placement_checks_eventually as (_ & placed & _).
  intros [plain|Z placement over slice].
  - destruct (placed _ _ _ _ _ plain None (or_introl eq_refl) (fun _ => eq_refl))
      as (bound & accepted).
    exists bound. intros fuel enough. unfold first_or_last_b.
    apply orb_true_iff. left. now apply accepted.
  - pose proof (placed _ _ _ _ _ placement (Some Z) (or_introl eq_refl) ltac:(discriminate)) as part.
    destruct (cutoff_and _ _ part (slice_check [] Z P placement over slice)) as (bound & accepted).
    exists bound. intros fuel enough. unfold first_or_last_b.
    apply orb_true_iff. right.
    rewrite (signature_core_arg_complete _ _ over), (Logic.proj2 (over_core_b_iff _ _) over), andb_true_r.
    exact (accepted fuel enough).
Qed.

Theorem any_signature_b_eventually P :
  any_signature P -> placement_cutoff (fun n => any_signature_b n P).
Proof.
  destruct placement_checks_eventually as (_ & _ & entries & _).
  intros [placement full].
  assert (complete_entries :
    (match Syntax.entries P with [] => true | _ :: es => forallb full_entry_b es end) = true).
  { destruct (Syntax.entries P) as [|e es]; [reflexivity|].
    eapply forallb_complete; [|exact full]. intros; now apply full_entry_b_complete. }
  destruct placement as [ordinary|[Z [slice over]]].
  - destruct (entries _ _ _ _ _ ordinary None (or_introl eq_refl) (fun _ => eq_refl))
      as (bound & accepted).
    exists bound. intros fuel enough. unfold any_signature_b.
    rewrite complete_entries, andb_true_r. apply orb_true_iff. left. now apply accepted.
  - destruct (entries _ _ _ _ _ slice (Some Z) (or_introl eq_refl) ltac:(discriminate))
      as (bound & accepted).
    exists bound. intros fuel enough. unfold any_signature_b.
    rewrite complete_entries, andb_true_r, (signature_core_arg_complete _ _ over).
    apply orb_true_iff. right.
    rewrite (Logic.proj2 (over_core_b_iff _ _) over), andb_true_r. now apply accepted.
Qed.
End PlacementCutoffs.
