(* One-step Boolean reflection for nonrecursive placement premises. *)
From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import EntryChecks Equality PlaceChecks PlacesAmbientSyntax
  PullbackOriginComplete RelativePlacementSupport SideChecks SliceWitnesses SourceMap
  SourceSubstitution StarCommaWitnesses Substitution.
Import ListNotations.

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
  intros declaration family gap arity records. unfold cell_fits. rewrite cell_transport_inputs_exact.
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

Local Lemma ordinary_signature_b_intro n P :
  placed_b n (mode_of P) [] [] None P = true -> first_or_last_b n P = true.
Proof. intro placed. apply orb_true_iff. now left. Qed.

Local Lemma core_signature_b_intro n P Z :
  over_core Z (entries P) ->
  placed_b n (mode_of P) [] [] (Some Z) P = true ->
  sliced_b n [] Z [] (entries P) = true ->
  first_or_last_b n P = true.
Proof.
  intros core placed slice. unfold first_or_last_b. apply orb_true_iff. right.
  rewrite (signature_core_arg_complete _ _ core), (Logic.proj2 (over_core_b_iff _ _) core).
  unfold sliced_b in slice. now rewrite placed, slice.
Qed.

Local Lemma any_signature_b_intro n P :
  (match entries P with [] => True | _ :: es => Forall full_entry es end) ->
  (entries_b n AnySignature [] [] None (entries P) = true \/
    exists Z, entries_b n AnySignature [] [] (Some Z) (entries P) = true /\
      over_core Z (entries P)) ->
  any_signature_b n P = true.
Proof.
  intros full placement. unfold any_signature_b. apply andb_true_iff. split.
  - apply orb_true_iff. destruct placement as [accepted|[Z [accepted core]]]; [now left|right].
    rewrite (signature_core_arg_complete _ _ core), (Logic.proj2 (over_core_b_iff _ _) core).
    now rewrite accepted.
  - destruct (entries P) as [|e es]; [reflexivity|].
    eapply forallb_complete; [|exact full]. intros; now apply full_entry_b_complete.
Qed.

Definition first_or_last_placement_fuel
  (placed_fuel slice_fuel : sg -> nat) P := Nat.max (placed_fuel P) (slice_fuel P).

Theorem first_or_last_b_spec_at_placement_fuel placed_fuel slice_fuel :
  (forall P bz n, placed (mode_of P) [] [] bz P -> placed_fuel P <= n ->
    placed_b n (mode_of P) [] [] bz P = true) ->
  (forall P Z n, placed (mode_of P) [] [] (Some Z) P -> over_core Z (entries P) ->
    sliced [] Z [] (entries P) -> slice_fuel P <= n ->
    sliced_b n [] Z [] (entries P) = true) ->
  forall P n, first_or_last_placement_fuel placed_fuel slice_fuel P <= n ->
    first_or_last_b n P = true <-> first_or_last P.
Proof.
  intros place slice P n enough. unfold first_or_last_placement_fuel in enough.
  split; [apply first_or_last_b_sound|].
  intros [ordinary|Z placement core sliced].
  - apply ordinary_signature_b_intro, place; [exact ordinary|lia].
  - apply (core_signature_b_intro n P Z core).
    + apply place; [exact placement|lia].
    + apply slice; [exact placement|exact core|exact sliced|lia].
Qed.

Theorem any_signature_b_spec_at_placement_fuel (entries_fuel : list entry -> nat) :
  (forall es bz n, all_entries AnySignature [] [] bz es -> entries_fuel es <= n ->
    entries_b n AnySignature [] [] bz es = true) ->
  forall P n, entries_fuel (entries P) <= n ->
    any_signature_b n P = true <-> any_signature P.
Proof.
  intros check P n enough. split; [apply any_signature_b_sound|].
  intros [placement full]. apply any_signature_b_intro; [exact full|].
  destruct placement as [ordinary|[Z [placement core]]].
  - left. now apply check.
  - right. exists Z. split; [now apply check|exact core].
Qed.
