(* Suffixes and extension of the computed morphism telescope. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ConeSubstitution JudgmentPresentations LiftCarrierFormation LiftComponentSubstitution MorphismTelescopeFormation
  PlacesAmbientSyntax Presupposition RuleWidths SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Definition numbered_morphism_type P σ τ ones i :=
  mor_ty (dir_of P) (entries (wk_sg i P)) i (map (wk i) σ) (map (wk i) τ)
    (vs 0 i) (map (wk i) ones).

Definition morphism_prefix P σ τ ones i : list ty :=
  map (numbered_morphism_type P σ τ ones) (rev (seq 0 i)).

Lemma morphism_prefix_extend P σ τ ones i :
  morphism_prefix P σ τ ones (S i) =
  numbered_morphism_type P σ τ ones i :: morphism_prefix P σ τ ones i.
Proof.
  unfold morphism_prefix. rewrite seq_S, rev_app_distr. now cbn [rev app map Nat.add].
Qed.

Lemma morphism_prefix_length P σ τ ones i :
  length (morphism_prefix P σ τ ones i) = i.
Proof. unfold morphism_prefix. now rewrite length_map, length_rev, length_seq. Qed.

Lemma numbered_morphism_type_formed Σ Γ P σ τ ones i :
  derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) -> i < sg_mor P ->
  derivable Σ (j_ty (morphism_prefix P σ τ ones i ++ Γ) (numbered_morphism_type P σ τ ones i)).
Proof.
  intros formed bound.
  unfold mor_ctx in formed. fold (numbered_morphism_type P σ τ ones) in formed.
  replace (sg_mor P) with (S i + (sg_mor P - S i)) in formed by lia.
  rewrite seq_app, rev_app_distr, map_app, <- app_assoc in formed.
  apply (context_suffix Σ _ _) in formed.
  change (derivable Σ (j_ctx (morphism_prefix P σ τ ones (S i) ++ Γ))) in formed.
  rewrite morphism_prefix_extend in formed. now apply TypedRenaming.context_head in formed.
Qed.

Lemma arguments_skipn Σ Γ count s T :
  derivable Σ (j_args Γ s T) ->
  derivable Σ (j_args Γ (skipn count s) (skipn count T)).
Proof.
  revert s T. induction count as [|k IH]; intros s T typed; [exact typed|].
  destruct s as [|x s], T as [|A T]; [exact typed| | |].
  - apply arguments_length in typed. discriminate.
  - apply arguments_length in typed. discriminate.
  - apply arguments_ext_iff in typed as [tail _]. now apply IH.
Qed.

Local Lemma skipn_sum {X : Type} a b (xs : list X) :
  skipn (a + b) xs = skipn b (skipn a xs).
Proof.
  revert xs. induction a as [|a IH]; intros [|x xs]; cbn [Nat.add skipn]; try apply IH; now destruct b.
Qed.

Local Lemma fold_cons_preserves_tail {A X : Type}
  (head : list A -> X -> A) xs (tail : list A) :
  skipn (length xs) (fold_left (fun acc x => head acc x :: acc) xs tail) = tail.
Proof.
  revert tail. induction xs as [|x xs IH]; intro tail; [reflexivity|].
  cbn [fold_left length].
  rewrite <- (Nat.add_1_r (length xs)), skipn_sum, IH. reflexivity.
Qed.

Definition entry_identity_prefix d es e σ j :=
  fold_left (fun ones i => one_comp d es e i σ ones :: ones) (seq 0 j)
    (one_mor d es (skipn (entry_size e) σ)).

Lemma entry_identity_prefix_extend d es e σ j :
  entry_identity_prefix d es e σ (S j) =
  one_comp d es e j σ (entry_identity_prefix d es e σ j) ::
  entry_identity_prefix d es e σ j.
Proof.
  unfold entry_identity_prefix. rewrite seq_S, fold_left_app.
  now cbn [fold_left Nat.add_0_l].
Qed.

Lemma entry_identity_prefix_is_suffix d es e σ j :
  j <= mor_size e ->
  skipn (mor_size e - j) (one_mor d (e :: es) σ) = entry_identity_prefix d es e σ j.
Proof.
  intro bound. unfold entry_identity_prefix. cbn [one_mor].
  replace (seq 0 (mor_size e)) with (seq 0 j ++ seq j (mor_size e - j)).
  - rewrite fold_left_app.
    rewrite <- (length_seq (mor_size e - j) j) at 1.
    apply fold_cons_preserves_tail.
  - rewrite <- seq_app. f_equal. lia.
Qed.

Lemma entry_identity_suffix d es e σ :
  skipn (mor_size e) (one_mor d (e :: es) σ) = one_mor d es (skipn (entry_size e) σ).
Proof.
  pose proof (entry_identity_prefix_is_suffix d es e σ 0 (Nat.le_0_l _)) as cut.
  now rewrite Nat.sub_0_r in cut.
Qed.

Lemma morphism_context_at_entry_prefix d es e σ τ ones :
  morphism_prefix (Sg d (e :: es)) σ τ ones (total mor_size es) =
  mor_ctx (Sg d es) (skipn (entry_size e) σ) (skipn (entry_size e) τ) (skipn (mor_size e) ones).
Proof.
  unfold morphism_prefix, mor_ctx. change (sg_mor (Sg d es)) with (total mor_size es).
  apply map_ext_in. intros i member.
  apply in_rev, in_seq in member. destruct member as [_ lt].
  unfold numbered_morphism_type. cbn [dir_of].
  rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction.
  cbn [entries]. rewrite substitute_entries_cons. cbn [mor_ty].
  assert (width : total mor_size (substitute_entries (fun j => var (i + j)) es) = total mor_size es)
    by exact (substituted_signature_mor_size (shift_variables i) (Sg First es)).
  change (i < total mor_size es) in lt.
  rewrite width, (Logic.proj2 (Nat.leb_gt _ _) lt).
  rewrite sub_entry_size, sub_entry_mor_size, !skipn_map. reflexivity.
Qed.

Lemma morphism_context_entry_suffix d es e σ τ ones :
  skipn (mor_size e) (mor_ctx (Sg d (e :: es)) σ τ ones) =
  mor_ctx (Sg d es) (skipn (entry_size e) σ) (skipn (entry_size e) τ) (skipn (mor_size e) ones).
Proof.
  rewrite <- morphism_context_at_entry_prefix.
  unfold mor_ctx at 1. unfold morphism_prefix. fold (numbered_morphism_type (Sg d (e :: es)) σ τ ones).
  change (sg_mor (Sg d (e :: es))) with (mor_size e + total mor_size es).
  rewrite Nat.add_comm, seq_app, rev_app_distr, map_app, skipn_app.
  rewrite length_map, length_rev, length_seq, Nat.sub_diag. cbn [skipn].
  rewrite skipn_all2; [reflexivity|now rewrite length_map, length_rev, length_seq].
Qed.

Lemma mor_type_at_entry_component d es e σ τ h ones j :
  mor_ty d (e :: es) (total mor_size es + j) σ τ h ones =
  comp_ty d es e j σ τ h (skipn (mor_size e - j) ones).
Proof.
  cbn [mor_ty].
  rewrite (Logic.proj2 (Nat.leb_le (total mor_size es) (total mor_size es + j)) ltac:(lia)).
  replace (total mor_size es + j - total mor_size es) with j by lia.
  reflexivity.
Qed.

Lemma signature_context_suffix later es :
  skipn (total entry_size later) (sg_ctx (later ++ es)) = sg_ctx es.
Proof.
  induction later as [|e later IH]; [reflexivity|].
  cbn [app total sg_ctx]. rewrite skipn_app, length_map, length_rev, length_seq.
  rewrite (skipn_all2 _) by (rewrite length_map, length_rev, length_seq; lia).
  replace (entry_size e + total entry_size later - entry_size e) with (total entry_size later) by lia.
  exact IH.
Qed.

Lemma signature_identity_suffix d later es σ :
  skipn (total mor_size later) (one_mor d (later ++ es) σ) =
  one_mor d es (skipn (total entry_size later) σ).
Proof.
  revert σ. induction later as [|e later IH]; intro σ; [reflexivity|].
  cbn [app total]. rewrite !skipn_sum, entry_identity_suffix. apply IH.
Qed.

Lemma signature_morphism_context_suffix d later es σ τ ones :
  skipn (total mor_size later) (mor_ctx (Sg d (later ++ es)) σ τ ones) =
  mor_ctx (Sg d es) (skipn (total entry_size later) σ) (skipn (total entry_size later) τ)
    (skipn (total mor_size later) ones).
Proof.
  revert σ τ ones. induction later as [|e later IH]; intros σ τ ones; [reflexivity|].
  cbn [app total]. rewrite !skipn_sum, morphism_context_entry_suffix. apply IH.
Qed.

Theorem typed_signature_arguments_at_prefix Σ Γ d later es σ τ h :
  derivable Σ (j_args Γ σ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d (later ++ es)) σ τ (one_mor d (later ++ es) σ))) ->
  let s := skipn (total entry_size later) σ in
  let t := skipn (total entry_size later) τ in
  let k := skipn (total mor_size later) h in
  derivable Σ (j_args Γ s (sg_ctx es)) /\
  derivable Σ (j_args Γ t (sg_ctx es)) /\
  derivable Σ (j_args Γ k (mor_ctx (Sg d es) s t (one_mor d es s))).
Proof.
  intros source target morphism s t k.
  repeat split.
  - unfold s. rewrite <- (signature_context_suffix later es). now apply arguments_skipn.
  - unfold t. rewrite <- (signature_context_suffix later es). now apply arguments_skipn.
  - unfold k, s, t. rewrite <- signature_identity_suffix, <- signature_morphism_context_suffix.
    now apply arguments_skipn.
Qed.

Theorem typed_signature_prefix Σ Γ d later es σ τ h :
  derivable Σ (j_ctx (sg_ctx (later ++ es) ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (later ++ es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d (later ++ es)) σ τ (one_mor d (later ++ es) σ))) ->
  let s := skipn (total entry_size later) σ in
  let t := skipn (total entry_size later) τ in
  let k := skipn (total mor_size later) h in
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) /\
  derivable Σ (j_args Γ s (sg_ctx es)) /\
  derivable Σ (j_args Γ t (sg_ctx es)) /\
  derivable Σ (j_args Γ k (mor_ctx (Sg d es) s t (one_mor d es s))).
Proof.
  intros formed source target morphism s t k. split.
  - rewrite <- (firstn_skipn (total entry_size later) (sg_ctx (later ++ es))) in formed.
    rewrite <- app_assoc, signature_context_suffix in formed.
    exact (context_suffix Σ _ _ formed).
  - exact (typed_signature_arguments_at_prefix Σ Γ d later es σ τ h source target morphism).
Qed.

Theorem morphism_entry_prefix_formation Σ Γ m bz d es e σ τ :
  all_entries m [] [] bz (e :: es) ->
  scoped_sg (length Γ) (Sg d (e :: es)) -> scoped_ctx (length Γ) (sg_ctx (e :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (e :: es))) ->
  let P := Sg d (e :: es) in
  let k := total mor_size es in
  let ones := one_mor d (e :: es) σ in
  let small := Sg d es in
  let s := skipn (entry_size e) σ in
  let t := skipn (entry_size e) τ in
  let old_ones := one_mor d es s in
  derivable Σ (j_ctx (mor_ctx small s t old_ones ++ Γ)) ->
  derivable Σ (j_args Γ old_ones (mor_ctx small s s old_ones)) ->
  (forall j, j < mor_size e ->
    derivable Σ (j_ctx (morphism_prefix P σ τ ones (k + j) ++ Γ)) ->
    derivable Σ (j_ty (morphism_prefix P σ τ ones (k + j) ++ Γ)
      (numbered_morphism_type P σ τ ones (k + j)))) ->
  (forall j, j < mor_size e ->
    let prefix := entry_identity_prefix d es e σ j in
    derivable Σ (j_args Γ prefix (morphism_prefix P σ σ ones (k + j))) ->
    derivable Σ (j_tm Γ (one_comp d es e j σ prefix)
      (comp_ty d es e j σ σ prefix prefix))) ->
  derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) /\
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)).
Proof.
  intros placed scope display source P k ones small s t old_ones context identity type_step identity_step.
  pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
  assert (formed : forall j, j <= mor_size e ->
    derivable Σ (j_ctx (morphism_prefix P σ τ ones (k + j) ++ Γ)) /\
    derivable Σ (j_args Γ (entry_identity_prefix d es e σ j) (morphism_prefix P σ σ ones (k + j)))).
  {
    induction j as [|j IH]; intro within.
    - rewrite Nat.add_0_r. unfold P, k, ones. rewrite !morphism_context_at_entry_prefix, entry_identity_suffix.
      exact (conj context identity).
    - destruct (IH ltac:(lia)) as [ctx args].
      replace (k + S j) with (S (k + j)) by lia. rewrite !morphism_prefix_extend.
      split.
      + eapply derive; [apply r_ext|]. constructor; [now apply type_step|constructor].
      + rewrite entry_identity_prefix_extend. apply arguments_ext_iff.
        split; [exact args|].
        assert (prefix_width : length (entry_identity_prefix d es e σ j) = k + j).
        { pose proof (arguments_length _ _ _ _ args) as width. now rewrite morphism_prefix_length in width. }
        assert (index : k + j < total mor_size (e :: es)).
        { unfold k. cbn [total]. lia. }
        unfold numbered_morphism_type, P. cbn [dir_of].
        rewrite (instantiate_indexed_morphism_type_at_placement (length Γ) d (e :: es)
          (k+j) σ σ _ ones (m := m) (bz := bz))
          by (assumption || apply one_mor_length).
        unfold k at 1. rewrite mor_type_at_entry_component.
        unfold ones. rewrite entry_identity_prefix_is_suffix by lia.
        now apply identity_step.
  }
  pose proof (formed (mor_size e) (Nat.le_refl _)) as finish.
  assert (sizes : k + mor_size e = sg_mor P) by (unfold P, k; cbn [sg_mor entries total]; lia).
  rewrite sizes in finish.
  unfold ones at 2. change (one_mor d (e :: es) σ) with (entry_identity_prefix d es e σ (mor_size e)).
  exact finish.
Qed.

Lemma numbered_morphism_binding P σ τ ones n i :
  i < n ->
  nth_error (morphism_prefix P σ τ ones n) (n - S i) =
    Some (numbered_morphism_type P σ τ ones i).
Proof.
  induction n as [|n IH]; intro inside; [lia|].
  rewrite morphism_prefix_extend.
  destruct (Nat.eq_dec i n) as [->|different].
  - replace (S n - S n) with 0 by lia. reflexivity.
  - replace (S n - S i) with (S (n - S i)) by lia.
    cbn [nth_error]. apply IH. lia.
Qed.

Theorem typed_morphism_prefix_at Σ Γ m bz d es σ τ ones h n i :
  all_entries m [] [] bz es ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length ones = total mor_size es ->
  i < n -> n <= total mor_size es ->
  derivable Σ (j_args Γ h (morphism_prefix (Sg d es) σ τ ones n)) ->
  derivable Σ (j_tm Γ (nth (n - S i) h (var 0))
    (mor_ty d es i σ τ (skipn (n - i) h) ones)).
Proof.
  intros placed scope context source target widthones inside prefix typed.
  pose proof (typed_argument_at Σ Γ _ _ _ _ typed
    (numbered_morphism_binding (Sg d es) σ τ ones n i inside)) as selected.
  pose proof (arguments_length _ _ _ _ typed) as width. rewrite morphism_prefix_length in width.
  replace (S (n - S i)) with (n - i) in selected by lia.
  assert (width_cut : length (skipn (n - i) h) = i) by (rewrite length_skipn, width; lia).
  unfold numbered_morphism_type in selected. cbn [dir_of] in selected.
  rewrite (instantiate_indexed_morphism_type_at_placement (length Γ) d es
    i σ τ _ ones (m := m) (bz := bz)) in selected by (assumption || lia).
  exact selected.
Qed.

Corollary typed_earlier_entry_component Σ Γ m bz d es e σ τ h j i :
  all_entries m [] [] bz (e :: es) ->
  scoped_sg (length Γ) (Sg d (e :: es)) -> scoped_ctx (length Γ) (sg_ctx (e :: es)) ->
  length σ = total entry_size (e :: es) -> length τ = total entry_size (e :: es) ->
  i < j -> j <= mor_size e ->
  derivable Σ (j_args Γ h
    (morphism_prefix (Sg d (e :: es)) σ τ (entry_identity_prefix d es e σ (mor_size e))
      (total mor_size es + j))) ->
  derivable Σ (j_tm Γ (nth (j - S i) h (var 0))
    (comp_ty d es e i σ τ (skipn (j - i) h) (entry_identity_prefix d es e σ i))).
Proof.
  intros placed scope context source target inside prefix typed.
  change (entry_identity_prefix d es e σ (mor_size e)) with (one_mor d (e :: es) σ) in typed.
  assert (earlier : total mor_size es + i < total mor_size es + j) by lia.
  assert (bound : total mor_size es + j <= total mor_size (e :: es)) by (cbn [total]; lia).
  pose proof (typed_morphism_prefix_at Σ Γ m bz d (e :: es) σ τ _ h _ _
    placed scope context source target (one_mor_length _ _ _) earlier bound typed) as selected.
  rewrite mor_type_at_entry_component, entry_identity_prefix_is_suffix in selected by lia.
  replace (total mor_size es + j - S (total mor_size es + i)) with (j - S i) in selected by lia.
  replace (total mor_size es + j - (total mor_size es + i)) with (j - i) in selected by lia.
  exact selected.
Qed.

Lemma morphism_prefix_suffix P σ τ ones n :
  n <= sg_mor P ->
  skipn (sg_mor P - n) (mor_ctx P σ τ ones) = morphism_prefix P σ τ ones n.
Proof.
  intro bound. unfold mor_ctx, morphism_prefix. fold (numbered_morphism_type P σ τ ones).
  replace (sg_mor P) with (n + (sg_mor P - n)) at 2 by lia.
  rewrite seq_app, rev_app_distr, map_app, skipn_app.
  rewrite length_map, length_rev, length_seq, Nat.sub_diag. cbn [skipn].
  rewrite skipn_all2; [reflexivity|now rewrite length_map, length_rev, length_seq].
Qed.

Local Lemma sub_ctx_suffix f k T :
  sub_ctx f (skipn k T) = skipn k (sub_ctx f T).
Proof. revert T. induction k as [|k IH]; intros [|A T]; try reflexivity. apply IH. Qed.

Lemma weakened_morphism_prefix_at_placement n d es k σ τ i {m bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) ->
  scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  i <= total mor_size es ->
  let P := Sg d es in let W := wk_sg k P in
  sub_ctx (shift_variables k) (morphism_prefix P σ τ (one_mor d es σ) i) =
  morphism_prefix W (map (wk k) σ) (map (wk k) τ)
    (one_mor d (entries W) (map (wk k) σ)) i.
Proof.
  intros placed scope ctx source target bound P W.
  assert (width_W : sg_mor W = sg_mor P) by apply RuleWidths.wk_signature_mor_length.
  rewrite <- (morphism_prefix_suffix P), <- (morphism_prefix_suffix W),
    sub_ctx_suffix, width_W by (assumption || now rewrite width_W).
  pose proof (weakened_morphism_context_at_placement n d es k σ τ (m := m) (bz := bz)
    placed scope ctx source target) as image.
  cbv zeta in image. fold P W in image. now rewrite image.
Qed.

Lemma generic_morphism_prefix_arguments Σ Γ m bz d es σ τ i :
  definitions_ok Σ ->
  all_entries m [] [] bz es -> scoped_sg (length Γ) (Sg d es) ->
  scoped_ctx (length Γ) (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  i <= total mor_size es ->
  let P := Sg d es in
  let W := wk_sg i P in
  let T := morphism_prefix P σ τ (one_mor d es σ) i in
  derivable Σ (j_ctx (T ++ Γ)) ->
  derivable Σ (j_args (T ++ Γ) (vs 0 i)
    (morphism_prefix W (map (wk i) σ) (map (wk i) τ)
      (one_mor d (entries W) (map (wk i) σ)) i)).
Proof.
  intros checked placed scope ctx widthσ widthτ bound P W T formed.
  pose proof (variables_of_weakened_telescope Σ Γ T [] formed) as variables.
  change (derivable Σ (j_args (T ++ Γ) (vs 0 (length T))
    (sub_ctx (shift_variables (length T)) T))) in variables.
  assert (widthT : length T = i) by apply morphism_prefix_length.
  rewrite widthT in variables. unfold T, W, P in *.
  now rewrite (weakened_morphism_prefix_at_placement (length Γ) d es i σ τ i (m := m) (bz := bz)) in variables.
Qed.
