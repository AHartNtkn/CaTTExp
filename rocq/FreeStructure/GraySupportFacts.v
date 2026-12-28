From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport.
Import ListNotations.

Lemma tuple_eqb_spec x y : tuple_eqb x y = true <-> x = y.
Proof.
  revert y. induction x as [|a xs IH]; intros [|b ys]; simpl;
    try (split; congruence).
  rewrite andb_true_iff, Nat.eqb_eq, IH.
  split; [intros [-> ->]; reflexivity | intros [= -> ->]; now split].
Qed.

Lemma tuple_member_spec x xs : tuple_member x xs = true <-> In x xs.
Proof.
  unfold tuple_member. rewrite existsb_exists. split.
  - intros (y & present & equal). apply tuple_eqb_spec in equal. now subst y.
  - intros present. exists x. split; [exact present | now apply tuple_eqb_spec].
Qed.

Lemma support_eqb_spec xs ys :
  support_eqb xs ys = true <-> forall x, In x xs <-> In x ys.
Proof.
  unfold support_eqb, support_subset.
  rewrite andb_true_iff, !forallb_forall.
  split.
  - intros [forward backward] x. split; intros present.
    + apply tuple_member_spec, forward, present.
    + apply tuple_member_spec, backward, present.
  - intros same. split; intros x present; apply tuple_member_spec, same, present.
Qed.

Lemma uses_variable_spec v xs :
  uses_variable v xs = true <-> exists x, In x xs /\ In v x.
Proof.
  unfold uses_variable. rewrite existsb_exists.
  split; intros (x & tuple_present & var_present); exists x; split; [exact tuple_present | |exact tuple_present|].
  - apply existsb_exists in var_present as (w & present & test).
    apply Nat.eqb_eq in test. now subst w.
  - apply existsb_exists. exists v. split; [exact var_present | apply Nat.eqb_refl].
Qed.

Lemma variable_full_transport {K} (G : Ctx K) xs ys :
  support_eqb xs ys = true -> variable_full G xs = true -> variable_full G ys = true.
Proof.
  rewrite support_eqb_spec. intros same.
  unfold variable_full. rewrite !forallb_forall.
  intros full v present.
  specialize (full v present).
  apply orb_true_iff in full as [object | used]; apply orb_true_iff.
  - now left.
  - right. apply uses_variable_spec in used as (x & support_present & var_present).
    apply uses_variable_spec. exists x. split; [now apply same | exact var_present].
Qed.

(* With equal closed supports, checking variable fullness on one side suffices. *)
Theorem coherence_case_one_full {K} (G : Ctx K) A st su :
  coherence_case G A st su =
  (ends_ok G A &&
   (support_eqb (down G st) (down G su) && variable_full G (down G st)))%bool.
Proof.
  unfold coherence_case.
  destruct (ends_ok G A), (support_eqb (down G st) (down G su)) eqn:same,
    (variable_full G (down G st)) eqn:full; try reflexivity.
  now rewrite (variable_full_transport G _ _ same full).
Qed.

Lemma piece_above h i positive : hom_height h < i -> piece h i positive = [].
Proof.
  intros above. unfold piece.
  destruct (Nat.eqb i (hom_height h)) eqn:test.
  - apply Nat.eqb_eq in test. subst. exact (False_rect _ (Nat.lt_irrefl _ above)).
  - destruct (Nat.ltb i (hom_height h)) eqn:smaller; [|reflexivity].
    apply Nat.ltb_lt in smaller.
    exact (False_rect _ (Nat.lt_asymm _ _ above smaller)).
Qed.

Lemma product_cell_empty_right xs : product_cell xs [] = [].
Proof. induction xs; simpl; assumption || reflexivity. Qed.

Local Lemma flat_map_empty_on (f : nat -> support) xs :
  (forall i, In i xs -> f i = []) -> flat_map f xs = [].
Proof.
  induction xs as [|i xs IH]; intros none; [reflexivity|].
  simpl. rewrite (none i (or_introl eq_refl)).
  apply IH. intros j member. exact (none j (or_intror member)).
Qed.

Local Lemma flat_map_at (f : nat -> support) xs k :
  NoDup xs -> In k xs -> (forall i, In i xs -> i <> k -> f i = []) ->
  flat_map f xs = f k.
Proof.
  intros distinct. induction distinct as [|i xs absent distinct IH]; intros member other.
  - contradiction.
  - simpl. destruct (Nat.eq_dec i k) as [->|unequal].
    + rewrite flat_map_empty_on.
      * now rewrite app_nil_r.
      * intros j occurs. apply other; [now right|]. intros ->. contradiction.
    + rewrite other; [|now left|exact unequal].
      apply IH.
      * destruct member as [equal | present]; [contradiction|exact present].
      * intros j occurs nonkey. apply other; [now right|exact nonkey].
Qed.

Lemma chain_above hs positive k : tensor_dim hs < k -> chain positive k hs = [].
Proof.
  revert positive k. induction hs as [|h hs IH]; intros positive k above.
  - destruct k; [inversion above|reflexivity].
  - cbn [chain]. apply flat_map_empty_on. intros i _.
    destruct (Nat.lt_ge_cases (hom_height h) i) as [higher|lower].
    + now rewrite piece_above.
    + rewrite IH; [apply product_cell_empty_right|].
      change (hom_height h + tensor_dim hs < k) in above. lia.
Qed.

Theorem chain_at_top hs positive :
  chain positive (tensor_dim hs) hs = maximal_chain positive hs.
Proof.
  revert positive. induction hs as [|h hs IH]; intros positive; [reflexivity|].
  change (chain positive (hom_height h + tensor_dim hs) (h :: hs) = maximal_chain positive (h :: hs)).
  cbn [chain maximal_chain].
  erewrite flat_map_at with (k := hom_height h).
  - replace (hom_height h + tensor_dim hs - hom_height h) with (tensor_dim hs) by lia.
    now rewrite IH.
  - apply seq_NoDup.
  - apply in_seq. lia.
  - intros i _ nonkey.
    destruct (Nat.lt_ge_cases (hom_height h) i) as [higher|lower].
    + now rewrite piece_above.
    + rewrite chain_above; [apply product_cell_empty_right | lia].
Qed.

Corollary top_chain_correct hs : top_chain hs = chain true (tensor_dim hs) hs.
Proof. symmetry. apply chain_at_top. Qed.

Lemma dedup_in w X : In w (dedup X) <-> In w X.
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn [dedup].
  destruct (tuple_member x X) eqn:occurs.
  - apply tuple_member_spec in occurs. rewrite IH. cbn [In].
    split; [now right|]. intros [->|found]; assumption.
  - simpl. now rewrite IH.
Qed.

Lemma close_faces_congr fuel cs X Y :
  (forall w, In w X <-> In w Y) ->
  forall w, In w (close_faces fuel cs X) <-> In w (close_faces fuel cs Y).
Proof.
  revert X Y. induction fuel as [|fuel IH]; intros X Y equal w; [apply equal|].
  cbn [close_faces]. apply IH. intros u.
  rewrite !dedup_in, !in_app_iff, !in_flat_map.
  setoid_rewrite equal. tauto.
Qed.

Lemma down_congr {K} (D : Ctx K) X Y :
  (forall w, In w X <-> In w Y) ->
  forall w, In w (down D X) <-> In w (down D Y).
Proof.
  intros equal. unfold down. apply close_faces_congr. intros w. now rewrite !dedup_in.
Qed.
