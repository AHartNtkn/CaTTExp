(* Complete packet removal and enumeration, up to the order of the residual. *)
From CaTTExp.Checker Require Import PacketOptions.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import GeneratorEquality.
From CaTTExp.Facts Require Import GeneratorChecks BoundaryFaces.
Import ListNotations.

Lemma remove_packet_sound packet left rest :
  remove_packet packet left = Some rest -> Permutation left (packet ++ rest).
Proof.
  revert left. induction packet as [|G packet IH]; intros left; cbn [remove_packet app].
  - intros [= <-]. reflexivity.
  - destruct (remove1 G left) as [tail|] eqn:removed; [|discriminate].
    intro finished. transitivity (G :: tail).
    + now apply remove1_sound.
    + constructor. now apply IH.
Qed.

Lemma remove_packet_complete packet left rest :
  Permutation left (packet ++ rest) ->
  exists residual, remove_packet packet left = Some residual /\ Permutation residual rest.
Proof.
  revert left. induction packet as [|G packet IH]; intros left same; cbn [remove_packet].
  - now exists left.
  - assert (inside : In G left).
    { eapply Permutation_in; [symmetry; exact same|now left]. }
    destruct (remove1_complete G left inside) as [tail removed].
    rewrite removed.
    apply IH, Permutation_cons_inv with G.
    transitivity left; [symmetry; now apply remove1_sound|exact same].
Qed.

Local Lemma packet_options_from_sound budget count packet left k rest :
  In (k, rest) (packet_options_from budget count packet left) ->
  count <= k /\ Permutation left (concat (repeat packet (k - count)) ++ rest).
Proof.
  revert count left k rest.
  induction budget as [|budget IH]; intros count left k rest; cbn [packet_options_from In].
  - intros [same|[]]. injection same as <- <-. rewrite Nat.sub_diag. split; [lia|reflexivity].
  - intros [same|listed].
    + injection same as <- <-. rewrite Nat.sub_diag. split; [lia|reflexivity].
    + destruct (remove_packet packet left) as [tail|] eqn:removed; [|contradiction].
      destruct (IH _ _ _ _ listed) as [bound residual].
      split; [lia|].
      replace (k - count) with (S (k - S count)) by lia.
      cbn [repeat concat]. rewrite <- app_assoc.
      transitivity (packet ++ tail).
      * now apply remove_packet_sound.
      * now apply Permutation_app_head.
Qed.

Lemma packet_options_sound packet left k rest :
  In (k, rest) (packet_options packet left) ->
  Permutation left (concat (repeat packet k) ++ rest).
Proof.
  intro selected. apply packet_options_from_sound in selected as [_ sound].
  now rewrite Nat.sub_0_r in sound.
Qed.

Lemma packet_options_bound packet left k rest :
  In (k, rest) (packet_options packet left) -> k <= length left.
Proof.
  unfold packet_options.
  assert (bound : forall budget count pending,
    In (k, rest) (packet_options_from budget count packet pending) -> k <= count + budget).
  { induction budget as [|budget IH]; intros count pending; cbn [packet_options_from In].
    - intros [same|[]]. injection same as <- _. lia.
    - intros [same|listed].
      + injection same as <- _. lia.
      + destruct (remove_packet packet pending) as [tail|]; [|contradiction].
        specialize (IH (S count) tail listed). lia. }
  apply (bound (length left) 0 left).
Qed.

Local Lemma packet_options_from_complete budget count packet left k rest :
  k <= budget -> Permutation left (concat (repeat packet k) ++ rest) ->
  exists residual, In (count + k, residual) (packet_options_from budget count packet left) /\ Permutation residual rest.
Proof.
  revert count left k. induction budget as [|budget IH]; intros count left [|k] size same; try lia.
  - exists left. rewrite Nat.add_0_r. split; [now left|exact same].
  - exists left. rewrite Nat.add_0_r. split; [now left|exact same].
  - cbn [repeat concat] in same. rewrite <- app_assoc in same.
    destruct (remove_packet_complete packet left _ same) as (tail & removed & rest_same).
    destruct (IH (S count) tail k ltac:(lia) rest_same) as (residual & listed & residual_same).
    exists residual. split; [|exact residual_same].
    right. cbn [packet_options_from]. rewrite removed.
    replace (count + S k) with (S count + k) by lia. exact listed.
Qed.

Local Lemma repeated_length {A} (packet : list A) k :
  length (concat (repeat packet k)) = k * length packet.
Proof. induction k; cbn [repeat concat Nat.mul]; [reflexivity|now rewrite length_app, IHk]. Qed.

Lemma packet_options_complete packet left k rest :
  packet <> [] -> Permutation left (concat (repeat packet k) ++ rest) ->
  exists residual, In (k, residual) (packet_options packet left) /\ Permutation residual rest.
Proof.
  intros nonempty same. unfold packet_options.
  apply (packet_options_from_complete (length left) 0 packet left k rest); [|exact same].
  pose proof (Permutation_length same) as size. rewrite length_app, repeated_length in size.
  destruct packet; [contradiction|cbn [length] in size; nia].
Qed.

Section WithCounts.
Context (eq_dec : forall x y : gcell, {x = y} + {x <> y}).

Lemma remove_packet_complete_counts packet left :
  (forall x, count_occ eq_dec packet x <= count_occ eq_dec left x) ->
  exists residual, remove_packet packet left = Some residual.
Proof.
  revert left. induction packet as [|G packet IH]; intros left available; cbn [remove_packet].
  - now exists left.
  - assert (inside : In G left).
    { apply (count_occ_In eq_dec). specialize (available G).
      rewrite count_occ_cons_eq in available by reflexivity. lia. }
    destruct (remove1_complete G left inside) as (rest & removed).
    rewrite removed. apply IH. intro x.
    specialize (available x).
    pose proof ((proj1 (Permutation_count_occ eq_dec _ _) (remove1_sound G left rest removed)) x) as same.
    rewrite same in available. cbn [count_occ] in available.
    destruct (eq_dec G x); lia.
Qed.

Lemma packet_options_complete_counts packet left k :
  packet <> [] -> (forall x, count_occ eq_dec (concat (repeat packet k)) x <= count_occ eq_dec left x) ->
  exists residual, In (k, residual) (packet_options packet left).
Proof.
  intros nonempty available.
  destruct (remove_packet_complete_counts _ _ available) as (rest & removed).
  apply remove_packet_sound in removed.
  destruct (packet_options_complete packet left k rest nonempty removed) as (residual & listed & _).
  now exists residual.
Qed.
End WithCounts.

Lemma packet_replacement_size D G left k residual :
  In (k, residual) (packet_options (part D true [G]) left) ->
  length (concat (repeat (part D false [G]) k) ++ residual) = length left.
Proof.
  intro selected. apply packet_options_sound, Permutation_length in selected.
  rewrite length_app, repeated_length, (boundary_packet_balance D G).
  now rewrite length_app, repeated_length in selected.
Qed.
