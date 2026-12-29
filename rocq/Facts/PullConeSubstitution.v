(* Substitution at the selected fields of the pullback cones. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Cones.
From CaTTExp.Facts Require Import ConePartsSubstitution ConeSubstitution SourceSubstitution.
Import ListNotations.

Local Lemma carrier_cone_type_width es :
  carrier_cone es -> total entry_size es = length es.
Proof.
  induction 1; [reflexivity|].
  cbn [total entry_size length]. now rewrite IHcarrier_cone.
Qed.

Local Lemma carrier_cone_selection es n :
  carrier_cone es -> 0 < n < length es ->
  exists newer later A Z,
    es = newer ++ field A [Some 1] :: later ++ [carrier] /\
    n = length (later ++ [carrier]) /\
    carrier_cone (later ++ [carrier]) /\
    base_of (view A) = Some ([var (total entry_size later)], Z) /\
    length (faces (view A)) <= 1 /\ gap_of (view A) <= 1.
Proof.
  intros shape. revert n.
  induction shape as [|later A Z shape IH base faces_ gap_]; intros n bound.
  - cbn [length] in bound. lia.
  - cbn [length] in bound.
    destruct (Nat.eq_dec n (length (later ++ [carrier]))) as [same|different].
    + now exists [], later, A, Z.
    + destruct (IH n ltac:(lia)) as (newer & tail & B & Y & shape_tail & hn & cone & hbase & hfaces & hgap).
      exists (field A [Some 1] :: newer), tail, B, Y. split; [now rewrite shape_tail|auto].
Qed.

Local Lemma carrier_cone_arguments es (σ : list tm) n :
  carrier_cone es -> length σ = length es -> 0 < n < length es ->
  exists newer arguments later A Z x tail,
    es = newer ++ field A [Some 1] :: later ++ [carrier] /\
    n = length (later ++ [carrier]) /\ σ = arguments ++ x :: tail /\
    length arguments = length newer /\ carrier_cone (later ++ [carrier]) /\
    base_of (view A) = Some ([var (total entry_size later)], Z) /\
    length (faces (view A)) <= 1 /\ gap_of (view A) <= 1 /\
    length tail = S (total entry_size later).
Proof.
  intros cone σlen bound.
  destruct (carrier_cone_selection es n cone bound) as
    (newer & later & A & Z & -> & -> & shape & base & faces_ & gap_).
  pose proof (firstn_skipn (length newer) σ) as args.
  set (arguments := firstn (length newer) σ) in *.
  assert (argslen : length arguments = length newer).
  { unfold arguments. rewrite length_firstn, σlen, length_app. lia. }
  pose proof (length_skipn (length newer) σ) as tail_len.
  rewrite σlen, length_app in tail_len.
  replace (length newer + length (field A [Some 1] :: later ++ [carrier]) - length newer)
    with (S (length (later ++ [carrier]))) in tail_len by (cbn [length]; lia).
  destruct (skipn (length newer) σ) as [|x tail]; [discriminate|].
  cbn [length] in tail_len. injection tail_len as tail_len.
  exists newer, arguments, later, A, Z, x, tail. repeat split; try assumption.
  - symmetry. exact args.
  - rewrite tail_len, <- (carrier_cone_type_width _ shape), ConeSubstitution.carrier_signature_width.
    cbn [entry_size]. lia.
Qed.

Local Lemma part_at_carrier_cone_substitution f P σ n :
  carrier_cone (entries P) -> length σ = length (entries P) -> 0 < n < length (entries P) ->
  cone_part_substituted f (part_at P σ n) (part_at (sub_sg f P) (sub_args f σ) n).
Proof.
  destruct P as [d es]. intros shape σlen bound.
  destruct (carrier_cone_arguments es σ n shape σlen bound) as
    (newer & arguments & later & A & Z & x & tail & -> & -> & -> & argslen & cone & base & faces_ & gap_ & len).
  now apply (part_at_selected_substitution f d newer arguments later A Z x tail).
Qed.

Local Lemma cone_beta_carrier_cone_substitution f P σ n :
  carrier_cone (entries P) -> length σ = length (entries P) -> 0 < n < length (entries P) ->
  sub f (cone_beta P σ n) = cone_beta (sub_sg f P) (sub_args f σ) n.
Proof.
  destruct P as [d es]. intros shape σlen bound.
  destruct (carrier_cone_arguments es σ n shape σlen bound) as
    (newer & arguments & later & A & Z & x & tail & -> & -> & -> & argslen & cone & base & faces_ & gap_ & len).
  now apply (cone_beta_selected_substitution f d newer arguments later A Z x tail).
Qed.

Lemma subst_pull_sg f E S_ X p u :
  sub_sg f (pull_sg E S_ X p u) =
  pull_sg (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u).
Proof.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end)
    (subst_pull_part f E S_ X p u 0)).
Qed.

Lemma subst_into_pull f E S_ X p u W e x i :
  sub f (into_pull E S_ X p u W e x i) =
  into_pull (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u)
    (sub f W) (sub f e) (sub f x) (sub f i).
Proof.
  unfold into_pull. cbn [sub tr_tm map]. fold sub sub_sg. now rewrite subst_pull_sg.
Qed.

Lemma pull_part_at_substitution f E S_ X p u σ n :
  length σ = 4 -> 0 < n < 4 ->
  cone_part_substituted f (part_at (pull_sg E S_ X p u) σ n)
    (part_at (pull_sg (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u)) (sub_args f σ) n).
Proof.
  intros size index. rewrite <- subst_pull_sg.
  apply part_at_carrier_cone_substitution; [apply pull_signature_carrier_cone|exact size|exact index].
Qed.

Lemma pull_cone_beta_substitution f E S_ X p u σ n :
  length σ = 4 -> 0 < n < 4 ->
  sub f (cone_beta (pull_sg E S_ X p u) σ n) =
  cone_beta (pull_sg (sub f E) (sub f S_) (sub f X) (sub f p) (sub f u)) (sub_args f σ) n.
Proof.
  intros size index. rewrite <- subst_pull_sg.
  apply cone_beta_carrier_cone_substitution; [apply pull_signature_carrier_cone|exact size|exact index].
Qed.
