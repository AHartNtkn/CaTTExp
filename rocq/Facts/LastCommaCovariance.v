(* Relative covariance of the common Last comma and pullback templates. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation PlacesAmbientSyntax RenamingSyntax
  SignatureProjectionTyping SliceProjectionSteps SourceMap SourceSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Definition no_base_entry (e : entry) : Prop :=
  match e with proj _ | el _ _ => False | _ => True end.

Local Lemma locate_no_base_prefix es : forall latest i,
  Forall no_base_entry latest -> Forall no_base_entry es ->
  match locate_ latest es i with
  | Some (before, _, _, _) => Forall no_base_entry before
  | None => True
  end.
Proof.
  induction es as [|e es IH]; intros latest i L R; [exact I|].
  cbn [locate_]. destruct (i <? entry_size e); [exact L|].
  apply IH; [constructor; [exact (Forall_inv R)|exact L]|exact (Forall_inv_tail R)].
Qed.

Lemma no_base_lookups es i : Forall no_base_entry es ->
  proj_of es i = None /\ el_of es i = None.
Proof.
  intro plain. unfold proj_of, el_of, locate.
  pose proof (locate_no_base_prefix es [] i (Forall_nil _) plain) as found.
  destruct (locate_ [] es i) as [[[[latest e] earlier] j]|]; [|now split].
  destruct latest as [|a more]; [now destruct e|].
  pose proof (Forall_inv found) as first.
  destruct a; try contradiction; now destruct e.
Qed.

Local Lemma closed_plain_fields later :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  closed (later ++ [carrier]).
Proof.
  intro plain. destruct later as [|e later]; [exact I|].
  pose proof (Forall_inv plain) as field_only. destruct e; try contradiction.
  cbn [app closed]. apply no_base_lookups. apply Forall_app. split; [|repeat constructor].
  eapply Forall_impl; [|exact (Forall_inv_tail plain)].
  intros a proof. now destruct a.
Qed.

Local Lemma outside_target_not_total es Z :
  not_total es (wk (total entry_size es) Z).
Proof.
  destruct Z; try exact I. simpl. intro place. exfalso. apply place.
  apply comp_index_outside. lia.
Qed.

Local Lemma field_over_last_carrier vis bz later A Z :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  of_maps A -> base_type A = ([var (total entry_size later)],
    wk (total entry_size (later ++ [carrier])) Z) ->
  cov ((later ++ [carrier]) ++ vis) [] bz (wk (total entry_size (later ++ [carrier])) Z) ->
  entry_ok LastOnly vis [] bz (later ++ [carrier]) (field A [Some 1]).
Proof.
  intros plain form base target. apply ok_field; [now apply closed_plain_fields|exact form| | |].
  - rewrite base. constructor; [|constructor]. split.
    + rewrite length_app. cbn [length]. lia.
    + replace (length (later ++ [carrier]) - 1) with (length later)
        by (rewrite length_app; cbn [length]; lia).
      rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
      now exists (var 0); cbn [wk ren tr_tm]; rewrite ?Nat.add_0_r.
  - rewrite base. change (between LastOnly vis [] bz (later ++ [carrier])
      ([] ++ var (total entry_size later) :: []) (wk (total entry_size (later ++ [carrier])) Z)).
    apply between_last.
    + reflexivity.
    + constructor.
    + apply from_X. exact (carrier_at_prefix later []).
    + constructor.
    + exact target.
    + apply outside_target_not_total.
  - intro located. assert (no_base : Forall no_base_entry (later ++ [carrier])).
    { apply Forall_app. split; [|repeat constructor].
      eapply Forall_impl; [|exact plain]. intros a proof. now destruct a. }
    exact (False_rect _ (located (Logic.proj2 (no_base_lookups _ _ no_base)))).
Qed.

Definition canonical_first E := field (maps [var 0] (wk 1 E)) [Some 1].
Definition canonical_second S := field (maps [var 1] (wk 2 S)) [Some 1].
Local Definition canonical_third k g N t u :=
  field (cell k g (maps [var 2] (wk 3 N)) t u) [Some 1].

Local Lemma placed_last_comma_legs vis bz E S :
  cov (carrier :: vis) [] bz (wk 1 E) ->
  cov (canonical_first E :: carrier :: vis) [] bz (wk 2 S) ->
  all_entries LastOnly vis [] bz [canonical_second S; canonical_first E; carrier].
Proof.
  intros left right.
  apply more_entries; [|exact (field_over_last_carrier _ _ [canonical_first E]
    (maps [var 1] (wk 2 S)) S ltac:(repeat constructor) I eq_refl right)].
  apply more_entries; [|exact (field_over_last_carrier _ _ []
    (maps [var 0] (wk 1 E)) E (Forall_nil _) I eq_refl left)].
  apply more_entries; [constructor|now constructor].
Qed.

Local Lemma covariance_of_last_pair_fields vis bz E S k g N t u :
  cov (carrier :: vis) [] bz (wk 1 E) ->
  cov (canonical_first E :: carrier :: vis) [] bz (wk 2 S) ->
  cov (canonical_second S :: canonical_first E :: carrier :: vis) [] bz (wk 3 N) ->
  cov vis [] bz (gen (Sg Last [canonical_third k g N t u;
    canonical_second S; canonical_first E; carrier]) 0).
Proof.
  intros left right comparison. apply cov_form with (m := LastOnly).
  - exact (carrier_at_prefix [canonical_third k g N t u; canonical_second S; canonical_first E] []).
  - cbn [sg_size entries total canonical_third canonical_second canonical_first entry_size]. lia.
  - reflexivity.
  - apply placed_sg.
    + apply more_entries; [|exact (field_over_last_carrier _ _ [canonical_second S; canonical_first E]
        (cell k g (maps [var 2] (wk 3 N)) t u) N
        ltac:(repeat constructor) I eq_refl comparison)].
      now apply placed_last_comma_legs.
    + repeat constructor.
    + apply (closed_plain_fields [canonical_third k g N t u; canonical_second S; canonical_first E]).
      repeat constructor.
Qed.

Lemma covariance_of_pull vis bz E S N p q :
  cov (carrier :: vis) [] bz (wk 1 E) ->
  cov (canonical_first E :: carrier :: vis) [] bz (wk 2 S) ->
  cov (canonical_second S :: canonical_first E :: carrier :: vis) [] bz (wk 3 N) ->
  cov vis [] bz (pull E S N p q).
Proof.
  intros left right comparison.
  change (cov vis [] bz (gen (Sg Last [canonical_third Eq 1 N
    (thenm (var 2) (wk 3 E) (wk 3 N) (var 1) (wk 3 p))
    (thenm (var 2) (wk 3 S) (wk 3 N) (var 0) (wk 3 q));
    canonical_second S; canonical_first E; carrier]) 0)).
  now apply covariance_of_last_pair_fields.
Qed.

Lemma last_prefix_has_no_base m vis hid bz es :
  all_entries m vis hid bz es -> m = LastOnly -> Forall no_base_entry es.
Proof.
  induction 1 as [|m vis hid bz e es tail IH head]; intro mode.
  - constructor.
  - constructor; [|exact (IH mode)].
    subst m. destruct e; try exact I; inversion head; subst; contradiction.
Qed.

Local Lemma wkv_total_when_placed vis hid bz w :
  star_term vis hid bz w -> forall n, val_total (wkv n w) = wk n (val_total w).
Proof.
  intros placed n.
  change (val_total (tr_value _ (fun f i => var (f i)) up_ren (Nat.add n) w) = wk n (val_total w)).
  rewrite ren_value_as_sub, wk_as_sub.
  exact (Logic.proj1 (star_term_projections_substitution _ _ _ _ placed _)).
Qed.

Lemma family_base_and_total_over_last es bz N F :
  Forall no_base_entry es -> family_ok es [] bz N F ->
  over_ctx (total entry_size es) N /\ over_ctx (total entry_size es) (fam_total F).
Proof.
  intros no_base family.
  inversion family as [vis hid b U v s xs source data width|vis hid b i P el_found|vis hid b w some placed]; subst.
  - rewrite app_nil_r in source, data. split; [exact source|].
    unfold fam_total, part_of. apply Forall_forall with (x := nth (7 - 0) xs (var 0)) in data.
    + exact data.
    + apply nth_In. unfold fib_size in width. lia.
  - rewrite app_nil_r, (Logic.proj2 (no_base_lookups _ _ no_base)) in el_found. discriminate.
  - split.
    + now exists (val_source w).
    + cbn [fam_total]. rewrite (wkv_total_when_placed _ _ _ _ placed).
      now exists (val_total w).
Qed.

Lemma covariance_of_fixed_after_prefix prefix es bz Z :
  over_ctx (total entry_size es) Z ->
  cov (prefix ++ es) [] bz (wk (total entry_size prefix) Z).
Proof.
  intros [t <-]. apply cov_fixed, fixed_over.
  rewrite app_nil_r, total_entry_size_app, wk_add. now exists t.
Qed.

Local Lemma carrier_binding_after_prefix prefix es i :
  carrier_at es i -> carrier_at (prefix ++ es) (total entry_size prefix + i).
Proof.
  intro at_i. inversion at_i; subst.
  rewrite app_assoc, <- total_entry_size_app. apply carrier_at_prefix.
Qed.

Lemma covariance_of_carrier_after_prefix prefix es bz i :
  carrier_at es i -> cov (prefix ++ es) [] bz (wk (total entry_size prefix) (var i)).
Proof.
  intro bound. apply cov_carrier.
  exact (AmbientOperationFormation.carrier_is_place _ _
    (carrier_binding_after_prefix prefix es i bound)).
Qed.

Lemma structure_source_is_core Z P :
  over_core Z (entries P) -> val_source (structure Z P) = core Z.
Proof.
  unfold over_core, val_source.
  destruct (rev (entries P)) as [|e rest]; [contradiction|].
  destruct rest as [|a tail]; [destruct e; contradiction|].
  destruct e; try contradiction. destruct a; try contradiction.
  - intro same. cbn [nth_error]. now rewrite same, unwk_wk.
  - intro same. cbn [nth_error]. now rewrite same, unwk_wk.
Qed.

Local Lemma covariance_of_star_over_carrier bz es i w :
  Forall no_base_entry es -> carrier_at es i ->
  star_term es [] bz w -> val_source w = var i ->
  cov es [] bz (val_total w).
Proof.
  intros no_base carrier_found placed source.
  inversion placed as [vis hid b S q N F family|vis hid b N F family|vis hid b Z P m dir base sig core slice]; subst.
  - change (S = var i) in source. subst S.
    destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [N_over E_over].
    apply covariance_of_pull.
    + change (cov ([carrier] ++ es) [] bz (wk (total entry_size [carrier]) (fam_total F))).
      now apply covariance_of_fixed_after_prefix.
    + change (cov ([canonical_first (fam_total F); carrier] ++ es) [] bz
        (wk (total entry_size [canonical_first (fam_total F); carrier]) (var i))).
      now apply covariance_of_carrier_after_prefix.
    + change (cov ([canonical_second (var i); canonical_first (fam_total F); carrier] ++ es) [] bz
        (wk (total entry_size [canonical_second (var i); canonical_first (fam_total F); carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
  - destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [_ total_over].
    apply cov_fixed, fixed_over. now rewrite app_nil_r.
  - rewrite (structure_source_is_core Z P core) in source. discriminate source.
Qed.

Lemma fixed_last_over_context vis bz t :
  fixed vis [] bz t -> over_ctx (total entry_size vis) t.
Proof.
  intro fixed_t. inversion fixed_t; subst.
  - now rewrite app_nil_r in *.
  - now exists (val_total w).
  - now exists (core Z).
Qed.

Local Lemma over_context_after_prefix prefix es t :
  over_ctx (total entry_size es) t ->
  over_ctx (total entry_size (prefix ++ es)) (wk (total entry_size prefix) t).
Proof.
  intros [a <-]. rewrite total_entry_size_app, wk_add. now exists a.
Qed.

Lemma covariance_of_ordinary_carrier_comma vis bz flip g N X C n x i :
  over_ctx (total entry_size vis) N -> over_ctx (total entry_size vis) C ->
  X = var i -> carrier_at vis i ->
  cov vis [] bz (gen (comma_ob_sg flip g N X C n x) 0).
Proof.
  intros N_over C_over -> carrier_found. destruct flip.
  - change (cov vis [] bz (gen (Sg Last [canonical_third To g C
      (thenm (var 2) (wk 3 (var i)) (wk 3 C) (var 1) (wk 3 x))
      (thenm (var 2) (wk 3 N) (wk 3 C) (var 0) (wk 3 n));
      canonical_second N; canonical_first (var i); carrier]) 0)).
    apply covariance_of_last_pair_fields.
    + change (cov ([carrier] ++ vis) [] bz (wk (total entry_size [carrier]) (var i))).
      now apply covariance_of_carrier_after_prefix.
    + change (cov ([canonical_first (var i); carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_first (var i); carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
    + change (cov ([canonical_second N; canonical_first (var i); carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_second N; canonical_first (var i); carrier]) C)).
      now apply covariance_of_fixed_after_prefix.
  - change (cov vis [] bz (gen (Sg Last [canonical_third To g C
      (thenm (var 2) (wk 3 N) (wk 3 C) (var 1) (wk 3 n))
      (thenm (var 2) (wk 3 (var i)) (wk 3 C) (var 0) (wk 3 x));
      canonical_second (var i); canonical_first N; carrier]) 0)).
    apply covariance_of_last_pair_fields.
    + change (cov ([carrier] ++ vis) [] bz (wk (total entry_size [carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
    + change (cov ([canonical_first N; carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_first N; carrier]) (var i))).
      now apply covariance_of_carrier_after_prefix.
    + change (cov ([canonical_second (var i); canonical_first N; carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_second (var i); canonical_first N; carrier]) C)).
      now apply covariance_of_fixed_after_prefix.
Qed.

Local Lemma covariance_of_ordinary_comma_after_prefix prefix es bz flip g N C n x i :
  fixed es [] bz N -> fixed es [] bz C -> carrier_at es i ->
  cov (prefix ++ es) [] bz (wk (total entry_size prefix) (gen (comma_ob_sg flip g N (var i) C n x) 0)).
Proof.
  intros N_fixed C_fixed carrier_found.
  rewrite wk_as_sub, comma_gen_substitution, <- !wk_as_sub.
  apply covariance_of_ordinary_carrier_comma with (i := total entry_size prefix + i).
  - now apply over_context_after_prefix, fixed_last_over_context with (bz := bz).
  - now apply over_context_after_prefix, fixed_last_over_context with (bz := bz).
  - reflexivity.
  - now apply carrier_binding_after_prefix.
Qed.

Local Lemma wkv_add a b w : wkv a (wkv b w) = wkv (a + b) w.
Proof.
  unfold wkv, wk_value. rewrite !ren_value_as_sub.
  apply StructureSourceSubstitution.sub_value_comp. intro i. cbn [sub tr_tm]. f_equal. lia.
Qed.

Local Lemma family_weakening_after_last_prefix prefix es bz N F :
  Forall no_base_entry es -> family_ok es [] bz N F ->
  family_ok (prefix ++ es) [] bz (wk (total entry_size prefix) N) (wk_fam (total entry_size prefix) F).
Proof.
  intros no_base family.
  inversion family as [vis hid b U v s xs source data width|vis hid b i P el_found|vis hid b w some placed]; subst.
  - rewrite app_nil_r in source, data. cbn [wk_fam tr_fam].
    apply family_over; rewrite ?app_nil_r.
    + now apply over_context_after_prefix.
    + apply Forall_map. eapply Forall_impl; [|exact data].
      intros t fixed_t. now apply over_context_after_prefix.
    + now rewrite length_map.
  - rewrite app_nil_r, (Logic.proj2 (no_base_lookups _ _ no_base)) in el_found. discriminate.
  - change (family_ok (prefix ++ es) [] bz
      (wk (total entry_size prefix) (wk (total entry_size es) (val_source w)))
      (Val (wkv (total entry_size prefix) (wkv (total entry_size es) w)))).
    rewrite wk_add, wkv_add, <- total_entry_size_app.
    now apply family_value.
Qed.

Local Definition two_leg_prefix E S := [canonical_second S; canonical_first E; carrier].

Local Lemma covariance_of_last_star_pair_fields vis bz E S F G r :
  cov (carrier :: vis) [] bz (wk 1 E) ->
  cov (canonical_first E :: carrier :: vis) [] bz (wk 2 S) ->
  star_term (two_leg_prefix E S ++ vis) [] bz F ->
  star_term (two_leg_prefix E S ++ vis) [] bz G ->
  val_source F = var 2 -> val_source G = var 2 ->
  cov (two_leg_prefix E S ++ vis) [] bz (val_total (snd (star_ends F G))) ->
  first_or_last (Sg Last (star_cell To F G r [] :: two_leg_prefix E S)) ->
  cov vis [] bz (gen (Sg Last (star_cell To F G r [] :: two_leg_prefix E S)) 0).
Proof.
  intros left right left_term right_term left_source right_source target typed_placement.
  destruct (first_or_last_entries _ typed_placement) as [slice entries_ok].
  inversion entries_ok as [|? ? ? ? ? ? _ head]; subst.
  assert (signed_recorded :
    (match value_sign F, value_sign G with Some a, Some b => a = b | _, _ => True end) /\
    recorded (two_leg_prefix E S) (val_total (fst (star_ends F G))) r).
  { inversion head; subst. now split. }
  destruct signed_recorded as [signs record].
  apply cov_form with (m := LastOnly).
  - exact (carrier_at_prefix [star_cell To F G r []; canonical_second S; canonical_first E] []).
  - cbn [sg_size entries two_leg_prefix total canonical_second canonical_first entry_size]. lia.
  - reflexivity.
  - apply placed_sg.
    + apply more_entries; [|apply ok_star_cell].
      * now apply placed_last_comma_legs.
      * discriminate.
      * apply (closed_plain_fields [canonical_second S; canonical_first E]). repeat constructor.
      * exact left_term.
      * exact right_term.
      * now rewrite left_source, right_source.
      * exact signs.
      * intros _. rewrite left_source. apply from_X.
        exact (carrier_at_prefix [canonical_second S; canonical_first E] []).
      * contradiction.
      * exact target.
      * contradiction.
      * exact record.
    + repeat constructor.
    + exact I.
Qed.

Lemma covariance_of_star_comma vis bz flip N X F x M G r i :
  Forall no_base_entry vis -> family_ok vis [] bz N F -> family_ok vis [] bz M G ->
  X = var i -> carrier_at vis i -> first_or_last (star_comma_sg flip N X F x M G r) ->
  cov vis [] bz (gen (star_comma_sg flip N X F x M G r) 0).
Proof.
  intros no_base family_F family_G -> carrier_found typed_placement.
  destruct (family_base_and_total_over_last _ _ _ _ no_base family_F) as [N_over _].
  set (a := fun j => pulled (var 2) (var j) (wk 3 N) (wk_fam 3 F)).
  set (b := fun j => pulled (var 2) (match x with
    | Some p => thenm (var 2) (wk 3 (var i)) (wk 3 M) (var j) (wk 3 p)
    | None => var j end) (wk 3 M) (wk_fam 3 G)).
  assert (a_placed : forall E S j, star_term (two_leg_prefix E S ++ vis) [] bz (a j)).
  { intros E S j. apply pulled_ok.
    exact (family_weakening_after_last_prefix (two_leg_prefix E S) vis bz N F no_base family_F). }
  assert (b_placed : forall E S j, star_term (two_leg_prefix E S ++ vis) [] bz (b j)).
  { intros E S j. apply pulled_ok.
    exact (family_weakening_after_last_prefix (two_leg_prefix E S) vis bz M G no_base family_G). }
  assert (inner_base : forall E S, Forall no_base_entry (two_leg_prefix E S ++ vis)).
  { intros E S. repeat (first [assumption|constructor]). }
  assert (inner_carrier : forall E S, carrier_at (two_leg_prefix E S ++ vis) 2).
  { intros E S. exact (carrier_at_prefix [canonical_second S; canonical_first E] vis). }
  destruct flip.
  - change (cov vis [] bz (gen (Sg Last (star_cell To (b 1) (a 0) r [] :: two_leg_prefix (var i) N)) 0)).
    apply covariance_of_last_star_pair_fields; try reflexivity; try assumption.
    + change (cov ([carrier] ++ vis) [] bz (wk (total entry_size [carrier]) (var i))).
      now apply covariance_of_carrier_after_prefix.
    + change (cov ([canonical_first (var i); carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_first (var i); carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
    + apply b_placed.
    + apply a_placed.
    + unfold star_ends. destruct (star_sign (b 1) (a 0)).
      * exact (covariance_of_star_over_carrier bz (two_leg_prefix (var i) N ++ vis) 2 (a 0)
          (inner_base (var i) N) (inner_carrier (var i) N) (a_placed (var i) N 0) eq_refl).
      * exact (covariance_of_star_over_carrier bz (two_leg_prefix (var i) N ++ vis) 2 (b 1)
          (inner_base (var i) N) (inner_carrier (var i) N) (b_placed (var i) N 1) eq_refl).
  - change (cov vis [] bz (gen (Sg Last (star_cell To (a 1) (b 0) r [] :: two_leg_prefix N (var i))) 0)).
    apply covariance_of_last_star_pair_fields; try reflexivity; try assumption.
    + change (cov ([carrier] ++ vis) [] bz (wk (total entry_size [carrier]) N)).
      now apply covariance_of_fixed_after_prefix.
    + change (cov ([canonical_first N; carrier] ++ vis) [] bz
        (wk (total entry_size [canonical_first N; carrier]) (var i))).
      now apply covariance_of_carrier_after_prefix.
    + apply a_placed.
    + apply b_placed.
    + unfold star_ends. destruct (star_sign (a 1) (b 0)).
      * exact (covariance_of_star_over_carrier bz (two_leg_prefix N (var i) ++ vis) 2 (b 0)
          (inner_base N (var i)) (inner_carrier N (var i)) (b_placed N (var i) 0) eq_refl).
      * exact (covariance_of_star_over_carrier bz (two_leg_prefix N (var i) ++ vis) 2 (a 1)
          (inner_base N (var i)) (inner_carrier N (var i)) (a_placed N (var i) 1) eq_refl).
Qed.

Local Lemma wk_fam_as_sub n F : wk_fam n F = sub_fam (fun i => var (n + i)) F.
Proof.
  destruct F as [v s d|a].
  - cbn [wk_fam sub_fam tr_fam]. f_equal. apply map_ext. apply wk_as_sub.
  - change (Val (wkv n a) = Val (sub_value (fun i => var (n + i)) a)).
    unfold wkv, wk_value. now rewrite ren_value_as_sub.
Qed.

Lemma checked_covariance_of_from_carrier_after_prefix Σ Γ prefix es bz S :
  Forall no_base_entry prefix -> Forall no_base_entry es ->
  from_carrier [] [] bz es S -> derivable Σ (j_tm Γ (wk (total entry_size prefix) S) star) ->
  cov (prefix ++ es) [] bz (wk (total entry_size prefix) S).
Proof.
  intros no_new_base no_old_base source typed.
  inversion source as [vis hid z tail i carrier_found
    |vis hid z tail i N C n x flip g carrier_found gap N_fixed C_fixed n_fixed
    |vis hid z tail i N F x M G flip r carrier_found fallback N_fixed family_F family_G]; subst.
  - now apply covariance_of_carrier_after_prefix.
  - rewrite app_nil_r in N_fixed, C_fixed.
    now apply covariance_of_ordinary_comma_after_prefix.
  - rewrite app_nil_r in family_F, family_G.
    rewrite wk_as_sub, star_comma_gen_substitution, <- !wk_as_sub, <- !wk_fam_as_sub in typed |- *.
    destruct (generated_object_signature_premises _ _ _ _ _ typed) as [placed _].
    apply covariance_of_star_comma with (i := total entry_size prefix + i);
      [now apply Forall_app|now apply family_weakening_after_last_prefix|
       now apply family_weakening_after_last_prefix|reflexivity|
       now apply carrier_binding_after_prefix|exact placed].
Qed.
