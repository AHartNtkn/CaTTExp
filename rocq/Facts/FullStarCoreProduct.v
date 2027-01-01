(* The two legs of the fullness classifier in the objects over Core(Z) (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep LastCommaCovariance PlacesAmbientSyntax RelativePlaceLookup
  RelativeElAtCut PasteSubstitution SourceMap SourceSubstitution StructuredRowTargets.
Import ListNotations.

Definition full_star_core_carrier C :=
  [field (maps [var 0] (wk 1 C)) [Some 1]; carrier].

(* The earlier fields in [es] leave its source carrier at [S n] and its
   projection at [n]. Add a map to X and its equation over that projection. *)
Definition full_star_core_leg C X p n es :=
  let k := 2+n in
  let A := maps [var (S n)] (wk k X) in
  let B := eqm (var (S (S n))) (wk 1 (wk k C))
    (thenm (var (S (S n))) (wk 1 (wk k X)) (wk 1 (wk k C)) (var 0) (wk 1 (wk k p)))
    (var (S n)) in
  field B [Some 1] :: field A [Some 1] :: es.

Definition full_star_core_product C X p :=
  full_star_core_leg C X p 2 (full_star_core_leg C X p 0 (full_star_core_carrier C)).

Local Lemma core_at_after_prefix Z vis pre :
  core_at (pre ++ vis) Z = wk (total entry_size pre) (core_at vis Z).
Proof. unfold core_at. now rewrite wk_add, total_entry_size_app. Qed.

Local Lemma source_of_sliced_carrier hid Z vis es n :
  sliced hid Z vis es -> carrier_at es (S n) ->
  lies_over hid Z (es ++ vis) (var (S n)) (var n).
Proof.
  intros slice source.
  pose proof (Logic.proj2 (SourceMap.is_carrier_iff es (S n)) source) as located.
  destruct (sliced_carrier_declaration hid Z vis es slice (S n) located) as (j & A & same & lookup & declaration).
  injection same as <-.
  apply lies_carrier with (A := A); [|exact lookup|exact declaration].
  exact (CarrierProjectionStep.carrier_at_app es vis (S n) source).
Qed.

Local Lemma full_star_core_leg_sliced hid Z vis es i j n :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  total entry_size es = 2+n -> carrier_at es (S n) ->
  sliced hid Z vis es ->
  sliced hid Z vis (full_star_core_leg (core_at vis Z) (var i) (var j) n es).
Proof.
  intros position carrier declaration width source slice.
  assert (source_projection : list_over hid Z (es ++ vis) [var (S n)] (var n)).
  { apply over_one. exact (source_of_sliced_carrier hid Z vis es n slice source). }
  pose proof (CarrierProjectionStep.carrier_declaration_after_prefix Z es vis i declaration) as target.
  destruct target as (h & B & offset & lookup & projection).
  rewrite width, position in offset.
  assert (h_index : h = 2+n+j) by lia. subst h.
  assert (target_projection : lies_over hid Z (es ++ vis) (var (2+n+i)) (var (2+n+j))).
  { replace (2+n+i) with (S (2+n+j)) by lia.
    apply lies_carrier with (A := B); [|exact lookup|exact projection].
    replace (S (2+n+j)) with (total entry_size es+i) by lia.
    apply carrier_at_suffix. exact carrier. }
  unfold full_star_core_leg. cbv zeta.
  rewrite <- width.
  rewrite <- core_at_after_prefix.
  rewrite width.
  change (wk (2+n) (var i)) with (var (2+n+i)).
  change (wk (2+n) (var j)) with (var (2+n+j)).
  apply sliced_last with (A := maps [var (S n)] (var (2+n+i))) (q := var n) (q' := var (2+n+j)) (w := var (S n))
    (Xs := [var (S n)]) (T := var (2+n+i)); try assumption; reflexivity.
Qed.

Theorem full_star_core_product_sliced hid Z vis i j :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  sliced hid Z vis (full_star_core_product (core_at vis Z) (var i) (var j)).
Proof.
  intros position bound_carrier declaration.
  unfold full_star_core_product.
  apply full_star_core_leg_sliced; try assumption; try reflexivity.
  - exact (carrier_at_prefix (firstn 3 (full_star_core_leg (core_at vis Z) (var i) (var j) 0
      (full_star_core_carrier (core_at vis Z)))) []).
  - apply full_star_core_leg_sliced; try assumption; try reflexivity.
    + exact (carrier_at_prefix [field (maps [var 0] (wk 1 (core_at vis Z))) [Some 1]] []).
    + unfold full_star_core_carrier. apply sliced_carrier; [constructor|].
      right. exists [Some 1].
      change (field (maps [var 0] (wk 1 (core_at vis Z))) [Some 1] =
        field (maps [var 0] (core_at ([carrier] ++ vis) Z)) [Some 1]).
      rewrite core_at_after_prefix. reflexivity.
Qed.

Lemma full_star_core_product_over_core Z vis X p :
  over_core (wk (total entry_size vis) Z) (full_star_core_product (core_at vis Z) X p).
Proof.
  unfold full_star_core_product, full_star_core_leg, full_star_core_carrier, over_core. cbn [rev app].
  unfold core_at. rewrite (wk_as_sub (total entry_size vis) (core Z)), core_ambient_substitution.
  now rewrite <- wk_as_sub.
Qed.

Local Lemma shifted_core_covariant vis hid Z prefix :
  cov (prefix ++ vis) hid (Some Z) (wk (total entry_size prefix) (core_at vis Z)).
Proof.
  rewrite <- core_at_after_prefix.
  apply cov_fixed, fixed_core.
Qed.

Local Lemma shifted_carrier_covariant vis hid Z i prefix :
  carrier_at vis i -> cov (prefix ++ vis) hid (Some Z) (wk (total entry_size prefix) (var i)).
Proof.
  intros bound. apply cov_carrier, carrier_is_place.
  change (carrier_at (prefix ++ vis) (total entry_size prefix+i)).
  apply carrier_at_suffix. exact bound.
Qed.

Local Lemma full_star_core_leg_placed vis hid bz later C X p n :
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) X)) ->
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) C)) ->
  total entry_size later = S n ->
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  all_entries LastOnly vis hid bz (later ++ [carrier]) ->
  all_entries LastOnly vis hid bz
    (full_star_core_leg C X p n (later ++ [carrier])).
Proof.
  intros target base width plain previous.
  set (A := maps [var (S n)] (wk (2+n) X)).
  set (L := field A [Some 1]).
  set (B := eqm (var (S (S n))) (wk 1 (wk (2+n) C))
    (thenm (var (S (S n))) (wk 1 (wk (2+n) X)) (wk 1 (wk (2+n) C)) (var 0) (wk 1 (wk (2+n) p)))
    (var (S n))).
  apply more_entries.
  - apply more_entries; [exact previous|].
    unfold L. apply (LastCommaCovariance.field_over_last_carrier vis bz later A X); try assumption.
    + exact I.
    + unfold A. rewrite total_entry_size_app, width. change (total entry_size [carrier]) with 1.
      replace (S n+1) with (2+n) by lia. reflexivity.
    + apply target.
  - apply (LastCommaCovariance.field_over_last_carrier vis bz (L :: later) B C).
    + now constructor.
    + exact I.
    + change (([var (S (S n))], wk 1 (wk (2+n) C)) =
        ([var (total entry_size (L :: later))], wk (total entry_size ((L :: later) ++ [carrier])) C)).
      rewrite total_entry_size_app. unfold L. cbn [total entry_size].
      rewrite width, wk_add. f_equal. f_equal. lia.
    + apply base.
Qed.

Local Lemma full_star_core_product_relative vis hid bz C X p :
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) X)) ->
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) C)) ->
  placed LastOnly vis hid bz (Sg Last (full_star_core_product C X p)).
Proof.
  intros target base.
  apply placed_sg.
  - unfold full_star_core_product. cbn [entries].
    change (all_entries LastOnly vis hid bz
      (full_star_core_leg C X p 2
        (firstn 3 (full_star_core_leg C X p 0 (full_star_core_carrier C)) ++ [carrier]))).
    apply full_star_core_leg_placed; try assumption; try reflexivity.
    + repeat constructor.
    + change (all_entries LastOnly vis hid bz
        (full_star_core_leg C X p 0
          ([field (maps [var 0] (wk 1 C)) [Some 1]] ++ [carrier]))).
      apply full_star_core_leg_placed; try assumption; try reflexivity.
      * repeat constructor.
      * apply more_entries; [repeat constructor|].
        apply (LastCommaCovariance.field_over_last_carrier vis bz []
          (maps [var 0] (wk 1 C)) C);
          try solve [constructor|exact I|reflexivity].
        apply (base [carrier]).
  - repeat constructor.
  - apply (LastCommaCovariance.closed_plain_fields (firstn 5 (full_star_core_product C X p))).
    repeat constructor.
Qed.

Theorem full_star_core_product_placed vis hid Z i p :
  carrier_at vis i ->
  placed LastOnly vis hid (Some Z) (Sg Last (full_star_core_product (core_at vis Z) (var i) p)).
Proof.
  intro bound. apply full_star_core_product_relative.
  - intros pre. now apply shifted_carrier_covariant.
  - apply shifted_core_covariant.
Qed.

(* The two displayed legs induce the two pulled-back El families on W. *)
Definition full_star_core_arrows C X p F : sg :=
  let a := pulled (var 5) (var 3) (wk 6 X) (wk_fam 6 F) in
  let b := pulled (var 5) (var 1) (wk 6 X) (wk_fam 6 F) in
  Sg Last (star_cell To a b (Some 6) [] :: full_star_core_product C X p).

Theorem full_star_core_arrows_sliced hid Z vis i j F :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of (vis ++ hid) i = Some F ->
  sliced hid Z vis (entries (full_star_core_arrows (core_at vis Z) (var i) (var j) F)).
Proof.
  intros position bound declaration lookup.
  pose proof (full_star_core_product_sliced hid Z vis i j position bound declaration) as slice.
  set (P := full_star_core_product (core_at vis Z) (var i) (var j)) in *.
  apply sliced_cone with (q := var 4).
  - exact slice.
  - apply pulled_ok. apply family_el.
    rewrite <- app_assoc.
    exact (el_of_shifted_present P (vis ++ hid) i F lookup).
  - change (lies_over hid Z (P ++ vis) (var 5) (var 4)).
    apply source_of_sliced_carrier; [exact slice|].
    exact (carrier_at_prefix (firstn 5 P) []).
Qed.

Local Lemma full_star_core_pulled_covariant vis Z i F P leg :
  total entry_size P = 6 -> carrier_at P 5 ->
  carrier_at vis i -> el_of vis i = Some F ->
  cov (P ++ vis) [] (Some Z)
    (val_total (pulled (var 5) leg (wk 6 (var i)) (wk_fam 6 F))).
Proof.
  intros width W_bound bound lookup.
  pose proof (el_of_shifted_present P vis i F lookup) as shifted. rewrite width in shifted.
  destruct (el_lookup_total_is_place _ _ _ shifted) as (j & E & total_place).
  change (cov (P ++ vis) [] (Some Z)
    (pull (fam_total (wk_fam 6 F)) (var 5) (wk 6 (var i)) (fam_map (wk_fam 6 F)) leg)).
  rewrite E. apply covariance_of_pull.
  - apply cov_carrier. exact (Logic.proj2 (is_place_at_suffix [carrier] (P ++ vis) j) total_place).
  - apply (covariance_of_carrier_after_prefix [canonical_first (var j);carrier] (P ++ vis) _ 5).
    exact (CarrierProjectionStep.carrier_at_app P vis 5 W_bound).
  - apply (covariance_of_carrier_after_prefix
      [canonical_second (var 5);canonical_first (var j);carrier] (P ++ vis) _ (6+i)).
    rewrite <- width. now apply carrier_at_suffix.
Qed.

Local Lemma full_star_core_cone_relative vis hid bz P X v s G a b k bs :
  length P = 6 -> carrier_at P 5 ->
  let F := Fam v s G in
  let a' := pulled (var 5) a (wk 6 X) (wk_fam 6 F) in
  let b' := pulled (var 5) b (wk 6 X) (wk_fam 6 F) in
  placed LastOnly vis hid bz (Sg Last P) ->
  family_ok (P ++ vis) hid bz (wk 6 X) (wk_fam 6 F) ->
  (forall leg, cov (P ++ vis) [] bz
    (val_total (pulled (var 5) leg (wk 6 X) (wk_fam 6 F)))) ->
  (bs <> [] -> k = Eq /\ Nat.Even (length bs)) ->
  placed LastOnly vis hid bz (Sg Last (star_cell k a' b' (Some 6) bs :: P)).
Proof.
  intros width W_bound F a' b' previous family pull_cov boundaries.
  inversion previous as [m vis_ hid_ bz_ P_ prefix full P_closed]; subst.
  apply placed_sg.
  - apply more_entries; [exact prefix|].
    apply ok_star_cell.
    + discriminate.
    + exact P_closed.
    + now apply pulled_ok.
    + now apply pulled_ok.
    + reflexivity.
    + reflexivity.
    + intros _. apply from_X. exact W_bound.
    + contradiction.
    + unfold a', b', star_ends, star_sign. destruct v; apply pull_cov.
    + exact boundaries.
    + unfold recorded. rewrite width, Nat.sub_diag.
      split; [reflexivity|].
      exists (val_total (fst (star_ends a' b'))). apply wk_zero.
  - constructor; [exact I|exact full].
  - exact I.
Qed.

Local Lemma full_star_core_arrows_relative vis hid bz C X p v s G :
  let P := full_star_core_product C X p in
  let F := Fam v s G in
  placed LastOnly vis hid bz (Sg Last P) ->
  family_ok (P ++ vis) hid bz (wk 6 X) (wk_fam 6 F) ->
  (forall leg, cov (P ++ vis) [] bz
    (val_total (pulled (var 5) leg (wk 6 X) (wk_fam 6 F)))) ->
  placed LastOnly vis hid bz (full_star_core_arrows C X p F).
Proof.
  intros P F previous family pull_cov.
  apply full_star_core_cone_relative; try assumption; try reflexivity.
  - exact (carrier_at_prefix (firstn 5 P) []).
  - contradiction.
Qed.

Theorem full_star_core_arrows_placed vis hid Z i p v s G :
  carrier_at vis i -> el_of vis i = Some (Fam v s G) ->
  placed LastOnly vis hid (Some Z)
    (full_star_core_arrows (core_at vis Z) (var i) p (Fam v s G)).
Proof.
  intros bound lookup. apply full_star_core_arrows_relative.
  - now apply full_star_core_product_placed.
  - apply family_el. rewrite <- app_assoc.
    apply el_of_shifted_present.
    rewrite (el_of_before_suffix vis hid i) by exact (carrier_at_inside _ _ bound).
    exact lookup.
  - intros leg. apply full_star_core_pulled_covariant; try assumption; try reflexivity.
    exact (carrier_at_prefix (firstn 5 (full_star_core_product (core_at vis Z) (var i) p)) []).
Qed.

Theorem full_star_core_arrows_lies_over hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  let H := full_star_core_arrows (core_at vis Z) (var i) (var j) (Fam v s G) in
  lies_over hid Z vis (gen H 0) (gen H 1).
Proof.
  intros position bound declaration lookup H.
  apply lies_structure.
  - exact (full_star_core_product_over_core Z vis (var i) (var j)).
  - now apply full_star_core_arrows_placed.
  - apply full_star_core_arrows_sliced; try assumption.
    rewrite (el_of_before_suffix vis hid i) by exact (carrier_at_inside _ _ bound).
    exact lookup.
Qed.

Local Lemma full_star_fixed_covariant t pre :
  cov (pre ++ []) [] None (wk (total entry_size pre) t).
Proof. apply cov_fixed, fixed_over. rewrite !app_nil_r. now exists t. Qed.

Local Lemma full_star_core_pulled_fixed_covariant P X v s G leg :
  total entry_size P = 6 -> carrier_at P 5 -> length G = fib_size ->
  cov (P ++ []) [] None (val_total (pulled (var 5) leg (wk 6 X) (wk_fam 6 (Fam v s G)))).
Proof.
  intros width W_bound G_width. apply covariance_of_pull.
  - change (cov ([carrier] ++ (P ++ [])) [] None (wk 1 (fam_total (wk_fam 6 (Fam v s G))))).
    assert (total : fam_total (wk_fam 6 (Fam v s G)) = wk 6 (fam_total (Fam v s G))).
    { change (part_of (map (wk 6) G) 0 = wk 6 (part_of G 0)).
      unfold part_of. rewrite (@nth_indep tm _ _ (var 0) (wk 6 (var 0)))
        by (rewrite length_map, G_width; unfold fib_size; lia).
      apply map_nth. }
    rewrite total, wk_add, app_assoc.
    pose proof (full_star_fixed_covariant (fam_total (Fam v s G)) ([carrier] ++ P)) as shifted.
    rewrite total_entry_size_app, width in shifted. exact shifted.
  - apply (covariance_of_carrier_after_prefix
      [canonical_first (fam_total (wk_fam 6 (Fam v s G)));carrier] (P ++ []) _ 5).
    exact (CarrierProjectionStep.carrier_at_app P [] 5 W_bound).
  - rewrite wk_add. apply cov_fixed, fixed_over.
    rewrite !app_nil_r. cbn [total entry_size]. rewrite width. now exists X.
Qed.

Local Lemma full_star_core_arrows_fixed_placed C X p v s G :
  length G = fib_size ->
  placed LastOnly [] [] None (full_star_core_arrows C X p (Fam v s G)).
Proof.
  intro width. apply full_star_core_arrows_relative.
  - apply full_star_core_product_relative; intros; apply full_star_fixed_covariant.
  - change (family_ok (full_star_core_product C X p ++ []) [] None
      (wk 6 X) (Fam v s (map (wk 6) G))).
    apply family_over.
    + now exists X.
    + apply Forall_map, Forall_forall. intros t _. now exists t.
    + now rewrite length_map.
  - intros leg. apply full_star_core_pulled_fixed_covariant; try assumption; try reflexivity.
    exact (carrier_at_prefix (firstn 5 (full_star_core_product C X p)) []).
Qed.

Theorem full_star_core_arrows_standalone C X p v s G :
  length G = fib_size ->
  first_or_last (full_star_core_arrows C X p (Fam v s G)).
Proof. intro width. apply ordinary_signature. now apply full_star_core_arrows_fixed_placed. Qed.

Lemma full_star_core_classifier_substitution f C X p F :
  sub_sg f (full_star_core_arrows C X p F) =
  full_star_core_arrows (sub f C) (sub f X) (sub f p) (sub_fam f F).
Proof.
  cbn [full_star_core_arrows full_star_core_product full_star_core_leg full_star_core_carrier
    sub_sg tr_sg total entry_size tr_entry tr_value tr_ty map].
  fold sub sub_ty sub_fam.
  rewrite !subst_eqm, !subst_thenm, !wk_add, !sub_wk_family, !sub_wk_ambient.
  unfold full_star_core_arrows, full_star_core_product, full_star_core_leg, full_star_core_carrier.
  cbv zeta. now rewrite !wk_add.
Qed.

Lemma full_star_core_classifier_weaken n C X p F :
  wk_sg n (full_star_core_arrows C X p F) =
  full_star_core_arrows (wk n C) (wk n X) (wk n p) (wk_fam n F).
Proof.
  pose proof (full_star_core_classifier_substitution (fun i => var (n+i)) C X p F)
    as action.
  rewrite <- (ConeSubstitution.wk_sg_as_sub n (full_star_core_arrows C X p F)),
    <- (wk_as_sub n C), <- (wk_as_sub n X), <- (wk_as_sub n p),
    <- (LastCommaCovariance.wk_fam_as_sub n F) in action.
  exact action.
Qed.
