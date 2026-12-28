(* Certification of the candidate order used by the cell search. *)
From Stdlib Require Export Sorting.Sorted.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import CellOrder GeneratorEquality.
From CaTTExp.Facts Require Import BoundaryOrder GeneratorChecks.

Definition no_supplied_input (c d : candidate) : Prop :=
  forall H, In H (candidate_negative c) -> ~ In H (candidate_positive d).

Local Lemma source_b_reflect positives c :
  source_b positives c = true <->
  forall H, In H (candidate_negative c) -> ~ In H positives.
Proof.
  unfold source_b. rewrite negb_true_iff. split.
  - intros absent H input produced.
    assert (found : existsb (fun K => existsb (eqg K) positives) (candidate_negative c) = true).
    { apply existsb_exists. exists H. split; [exact input|].
      apply existsb_exists. exists H. split; [exact produced|].
      now apply eqg_eq. }
    congruence.
  - intros absent. destruct (existsb (fun K => existsb (eqg K) positives)
      (candidate_negative c)) eqn:found; [|reflexivity].
    apply existsb_exists in found as (H & input & found).
    apply existsb_exists in found as (K & produced & same).
    apply eqg_eq in same. subst K. exfalso. exact (absent H input produced).
Qed.

Local Lemma take_source_sound positives cs first rest :
  take_source positives cs = Some (first, rest) ->
  Permutation cs (first :: rest) /\ source_b positives first = true.
Proof.
  revert first rest. induction cs as [|c cs IH]; [discriminate|].
  intros first rest. cbn [take_source].
  destruct (source_b positives c) eqn:source.
  - intro result. injection result as <- <-. now split.
  - destruct (take_source positives cs) as [[chosen tail]|] eqn:pick; [|discriminate].
    intro result. injection result as <- <-.
    destruct (IH chosen tail eq_refl) as [same good]. split; [|exact good].
    symmetry. transitivity (c :: chosen :: tail).
    + apply perm_swap.
    + now apply perm_skip.
Qed.

Local Lemma take_source_complete positives cs c :
  In c cs -> source_b positives c = true ->
  exists first rest, take_source positives cs = Some (first, rest).
Proof.
  induction cs as [|head tail IH]; [contradiction|].
  intros inside good. cbn [take_source].
  destruct (source_b positives head) eqn:source; [now exists head, tail|].
  destruct inside as [<-|inside]; [congruence|].
  destruct (IH inside good) as (first & rest & found).
  rewrite found. now exists first, (head :: rest).
Qed.

Local Lemma peel_candidates_sound remaining cs ordered :
  peel_candidates remaining cs = Some ordered ->
  Permutation cs ordered /\ StronglySorted no_supplied_input ordered /\
  Forall (fun c => no_supplied_input c c) ordered.
Proof.
  revert cs ordered. induction remaining as [|n IH]; intros [|head cs] ordered;
    cbn [peel_candidates]; try discriminate.
  - intro checked. injection checked as <-. repeat split; constructor.
  - intro checked. injection checked as <-. repeat split; constructor.
  - destruct (take_source (flat_map candidate_positive (head :: cs)) (head :: cs))
      as [[first rest]|] eqn:pick; [|discriminate].
    destruct (peel_candidates n rest) as [tail|] eqn:later; [|discriminate].
    intro checked. injection checked as <-.
    apply take_source_sound in pick as [selected check].
    pose proof (proj1 (source_b_reflect _ _) check) as no_overlap.
    destruct (IH rest tail later) as [reordered [sorted self]].
    assert (same : Permutation (head :: cs) (first :: tail)).
    { etransitivity; [exact selected|now apply perm_skip]. }
    assert (disjoint : forall d, In d (first :: tail) -> no_supplied_input first d).
    { intros d occurs H negative positive.
      apply (no_overlap H negative), in_flat_map.
      exists d. split; [|exact positive].
      exact (Permutation_in d (Permutation_sym same) occurs). }
    split; [exact same|]. split.
    + constructor; [exact sorted|]. apply Forall_forall. intros d inside. apply disjoint. now right.
    + constructor; [apply disjoint; now left|exact self].
Qed.

Theorem order_candidates_sound cs ordered :
  order_candidates cs = Some ordered ->
  Permutation cs ordered /\ StronglySorted no_supplied_input ordered /\
  Forall (fun c => no_supplied_input c c) ordered.
Proof. apply peel_candidates_sound. Qed.

Definition candidate_faces_follow (R : gcell -> gcell -> Prop) (c : candidate) : Prop :=
  (forall H, In H (candidate_negative c) -> R H (candidate_generator c)) /\
  (forall H, In H (candidate_positive c) -> R (candidate_generator c) H).

Section Completeness.
Context (R : gcell -> gcell -> Prop)
  (decides : forall G H, R G H \/ ~ R G H)
  (irrefl : forall G, ~ R G G)
  (trans : forall F G H, R F G -> R G H -> R F H).

Local Lemma source_exists cs :
  cs <> [] -> Forall (candidate_faces_follow R) cs ->
  exists c, In c cs /\ source_b (flat_map candidate_positive cs) c = true.
Proof.
  intros nonempty directed.
  assert (least : exists c, In c cs /\
    forall d, In d cs -> ~ R (candidate_generator d) (candidate_generator c)).
  { apply (finite_minimal (fun c d => R (candidate_generator c) (candidate_generator d)));
      eauto. }
  destruct least as (c & present & least).
  exists c. split; [exact present|].
  apply source_b_reflect. intros H negative produced.
  apply in_flat_map in produced as (d & member & positive).
  rewrite Forall_forall in directed.
  apply (least d member). eapply trans.
  - exact (proj2 (directed d member) H positive).
  - exact (proj1 (directed c present) H negative).
Qed.

Local Lemma peel_candidates_complete remaining cs :
  length cs <= remaining -> Forall (candidate_faces_follow R) cs ->
  exists ordered, peel_candidates remaining cs = Some ordered.
Proof.
  revert cs. induction remaining as [|n IH]; intros [|head cs] bound directed.
  - now exists [].
  - cbn [length] in bound. lia.
  - now exists [].
  - destruct (source_exists (head :: cs) ltac:(discriminate) directed) as (c & member & source).
    destruct (take_source_complete _ _ _ member source) as (first & rest & taken).
    cbn [peel_candidates]. rewrite taken.
    apply take_source_sound in taken as [selected _].
    assert (shorter : length rest <= n).
    { apply Permutation_length in selected. cbn [length] in selected, bound. lia. }
    assert (still_directed : Forall (candidate_faces_follow R) rest).
    { apply Forall_inv_tail with (a := first).
      eapply Permutation_Forall; eassumption. }
    destruct (IH rest shorter still_directed) as (tail & finished).
    rewrite finished. now exists (first :: tail).
Qed.

Theorem order_candidates_complete cs :
  Forall (candidate_faces_follow R) cs ->
  exists ordered, order_candidates cs = Some ordered.
Proof. apply peel_candidates_complete. reflexivity. Qed.

End Completeness.

Theorem order_candidates_pasting_complete D xs Xs Z Gs :
  NoDup xs -> pasting D xs -> Forall (fun G => piece D xs G Xs Z) Gs ->
  exists ordered, order_candidates (map (candidate_of D) Gs) = Some ordered.
Proof.
  intros distinct pasted formed.
  destruct (pasting_boundary_order D xs distinct pasted)
    as (R & decides & irrefl & trans & orient & _).
  apply (order_candidates_complete R decides irrefl trans).
  induction formed as [|G Gs formed _ IH]; cbn [map]; constructor; [|exact IH].
  split; intros H belongs; apply face_in_part in belongs as (F & [<-|[]] & signed).
  - exact (orient Xs Z G H true formed signed).
  - exact (orient Xs Z G H false formed signed).
Qed.
