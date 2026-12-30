(* Correctness of the boundary search on a list of admissible generators. *)
From CaTTExp.Checker Require Import Decide CellOrder CellSearch PacketOptions.
From CaTTExp.Facts Require Import BoundaryFaces BoundaryOrder CellOrderChecks CheckerLists GeneratorChecks PacketChecks.

Local Abbreviation count := (count_occ gcell_eq_dec).

Local Lemma minus_count a b x : count (minus a b) x = count a x - count b x.
Proof.
  revert a. induction b as [|G b IH]; intros a; cbn [minus count_occ].
  - lia.
  - destruct (remove1 G a) as [tail|] eqn:removed; rewrite IH.
    + apply remove1_sound in removed.
      pose proof (proj1 (Permutation_count_occ gcell_eq_dec _ _) removed x) as counted.
      cbn [count_occ] in counted. destruct (gcell_eq_dec G x); lia.
    + assert (absent : ~ In G a).
      { intros inside. destruct (remove1_complete G a inside) as [tail found]. congruence. }
      destruct (gcell_eq_dec G x) as [->|different]; [|lia].
      apply (count_occ_not_In gcell_eq_dec) in absent. lia.
Qed.

Local Definition balances (D : look) (a b z : list gcell) : Prop :=
  Permutation (part D false z ++ a) (part D true z ++ b).

Local Lemma balances_reduce D a b z :
  balances D a b z <-> balances D (minus a b) (minus b a) z.
Proof.
  unfold balances. rewrite !(Permutation_count_occ gcell_eq_dec).
  split; intros H x; specialize (H x); rewrite !count_occ_app in *;
    rewrite !minus_count in *; lia.
Qed.

Local Lemma balances_perm D a b z z' :
  Permutation z z' -> balances D a b z -> balances D a b z'.
Proof. unfold balances, part. now intros ->. Qed.

Local Lemma part_repeat D s G k : part D s (repeat G k) = concat (repeat (part D s [G]) k).
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [repeat concat]. now rewrite part_cons, IH.
Qed.

Local Lemma balances_packet D a b G k residual tail :
  Permutation (minus a b) (concat (repeat (part D true [G]) k) ++ residual) ->
  (balances D (residual ++ concat (repeat (part D false [G]) k)) (minus b a) tail <->
   balances D a b (repeat G k ++ tail)).
Proof.
  intros removed. rewrite (balances_reduce D a b (repeat G k ++ tail)).
  unfold balances. rewrite !part_app, !part_repeat, !(Permutation_count_occ gcell_eq_dec).
  split; intros H x; specialize (H x);
    pose proof (proj1 (Permutation_count_occ gcell_eq_dec _ _) removed x) as quota;
    rewrite !count_occ_app in *; lia.
Qed.

Local Lemma count_packets packet k x :
  count (concat (repeat packet k)) x = k * count packet x.
Proof.
  induction k as [|k IH]; [reflexivity|].
  cbn [repeat concat]. rewrite count_occ_app, IH. reflexivity.
Qed.

Local Lemma packet_available D a b G k tail :
  (forall x, In x (part D true [G]) -> ~ In x (part D false (repeat G k ++ tail))) ->
  balances D a b (repeat G k ++ tail) ->
  forall x, count (concat (repeat (part D true [G]) k)) x <= count (minus a b) x.
Proof.
  intros disjoint balanced x.
  destruct (in_dec gcell_eq_dec x (part D true [G])) as [negative | absent].
  - pose proof (disjoint x negative) as none_positive.
    apply (count_occ_not_In gcell_eq_dec) in none_positive.
    apply balances_reduce in balanced. unfold balances in balanced.
    pose proof (proj1 (Permutation_count_occ gcell_eq_dec _ _) balanced x) as equation.
    rewrite (part_app D true), part_repeat, !count_occ_app in equation. lia.
  - apply (count_occ_not_In gcell_eq_dec) in absent. rewrite count_packets, absent. lia.
Qed.

Local Lemma partition_copies (G : gcell) z :
  exists k tail, Forall (fun H => In H z /\ H <> G) tail /\
    Permutation z (repeat G k ++ tail).
Proof.
  induction z as [|H z IH]; [exists 0, []; split; constructor|].
  destruct IH as (k & tail & inside & permuted).
  assert (tail_inside : Forall (fun h => In h (H :: z) /\ h <> G) tail).
  { eapply Forall_impl; [|exact inside]. intros h [occurs different]. now split; [right|]. }
  destruct (gcell_eq_dec H G) as [-> | different].
  - exists (S k), tail. split; [exact tail_inside | now constructor].
  - exists k, (H :: tail). split.
    + constructor; [now split; [left|]|exact tail_inside].
    + transitivity (H :: repeat G k ++ tail); [now constructor|apply Permutation_middle].
Qed.

Local Definition matches_boundary D c :=
  candidate_negative c = part D true [candidate_generator c] /\
  candidate_positive c = part D false [candidate_generator c].

Local Definition generated cs G := In G (map candidate_generator cs).

Local Lemma search_candidates_sound D cs a b z :
  Forall (matches_boundary D) cs -> In z (search_candidates cs a b) ->
  Forall (generated cs) z /\ balances D a b z.
Proof.
  intros packets. revert a b z.
  induction packets as [|c cs [negative positive] packets IH]; intros a b z;
    cbn [search_candidates].
  - destruct (perm a b) eqn:same; [|contradiction].
    intros [<-|[]]. split; [constructor|now apply perm_sound].
  - intros found. apply in_flat_map in found as ([k residual] & quota & found).
    apply in_map_iff in found as (tail & <- & found).
    rewrite negative in quota. apply packet_options_sound in quota.
    rewrite positive in found.
    destruct (IH _ _ _ found) as [from_tail balanced].
    split.
    + apply Forall_app. split.
      * apply Forall_forall. intros H counted. apply repeat_spec in counted as ->. now left.
      * eapply Forall_impl; [|exact from_tail]. intros H occurs. now right.
    + exact (proj1 (balances_packet D a b (candidate_generator c) k residual tail quota) balanced).
Qed.

Local Lemma candidate_inputs_are_unsupplied D c cs k tail :
  matches_boundary D c -> Forall (matches_boundary D) cs ->
  no_supplied_input c c -> Forall (no_supplied_input c) cs ->
  Forall (generated cs) tail ->
  forall x, In x (part D true [candidate_generator c]) ->
    ~ In x (part D false (repeat (candidate_generator c) k ++ tail)).
Proof.
  intros [negative positive] matches self later used x incoming outgoing.
  rewrite <- negative in incoming. apply face_in_part in outgoing as (H & present & face).
  assert (output : In x (part D false [H])) by (apply face_in_part; exists H; now split; [left|]).
  apply in_app_or in present as [current | other].
  - apply repeat_spec in current as ->. rewrite <- positive in output.
    exact (self x incoming output).
  - rewrite Forall_forall in used, later, matches.
    specialize (used H other). unfold generated in used.
    apply in_map_iff in used as (d & <- & listed).
    destruct (matches d listed) as [_ positive_d]. rewrite <- positive_d in output.
    exact (later d listed x incoming output).
Qed.

Local Lemma search_candidates_complete D cs a b z :
  Forall (matches_boundary D) cs ->
  StronglySorted no_supplied_input cs ->
  Forall (fun c => no_supplied_input c c) cs ->
  Forall (fun c => candidate_negative c <> []) cs ->
  Forall (generated cs) z -> balances D a b z ->
  exists out, In out (search_candidates cs a b) /\ Permutation out z.
Proof.
  intros packets. revert a b z.
  induction packets as [|c cs [negative positive] packets IH]; intros a b z
    sorted self nonempty used balanced; cbn [search_candidates].
  - destruct z as [|G z]; [|inversion used; contradiction].
    change (Permutation a b) in balanced. rewrite (perm_complete a b balanced).
    exists []; split; [now left|reflexivity].
  - inversion sorted as [|? ? tail_sorted later]; subst.
    inversion self as [|? ? c_self tail_self]; subst.
    inversion nonempty as [|? ? c_nonempty tail_nonempty]; subst.
    destruct (partition_copies (candidate_generator c) z) as (k & tail & apart & permuted).
    assert (tail_used : Forall (generated cs) tail).
    { eapply Forall_impl; [|exact apart]. intros H [inside different].
      rewrite Forall_forall in used. specialize (used H inside).
      unfold generated in used. cbn [map In] in used.
      destruct used as [same|occurs]; [symmetry in same; contradiction|exact occurs]. }
    apply (balances_perm D a b _ _ permuted) in balanced.
    assert (available : forall x, count (concat (repeat (candidate_negative c) k)) x <= count (minus a b) x).
    { rewrite negative. apply packet_available with (tail := tail); [|exact balanced].
      eapply candidate_inputs_are_unsupplied; [now split|exact packets|exact c_self|exact later|exact tail_used]. }
    destruct (packet_options_complete_counts gcell_eq_dec _ _ _ c_nonempty available) as [residual listed].
    pose proof (packet_options_sound _ _ _ _ listed) as quota. rewrite negative in quota.
    apply (proj2 (balances_packet D a b (candidate_generator c) k residual tail quota)) in balanced.
    rewrite <- positive in balanced.
    destruct (IH _ _ _ tail_sorted tail_self tail_nonempty tail_used balanced) as
      (out & found & out_perm).
    exists (repeat (candidate_generator c) k ++ out). split.
    + apply in_flat_map. exists (k, residual). split; [exact listed|].
      apply in_map_iff. now exists out.
    + transitivity (repeat (candidate_generator c) k ++ tail);
        [now apply Permutation_app_head|now symmetry].
Qed.

Local Lemma candidate_generators_permute D Gs ordered :
  Permutation (map (candidate_of D) Gs) ordered ->
  Permutation Gs (map candidate_generator ordered).
Proof.
  intros moved. apply (Permutation_map candidate_generator) in moved.
  rewrite map_map in moved.
  replace (fun G => candidate_generator (candidate_of D G)) with (fun G : gcell => G) in moved by reflexivity.
  now rewrite map_id in moved.
Qed.

Local Lemma candidate_boundaries D Gs :
  Forall (matches_boundary D) (map (candidate_of D) Gs).
Proof. induction Gs; cbn [map]; constructor; [now split|assumption]. Qed.

Theorem cell_solutions_sound D Gs a b z :
  In z (cell_solutions (map (candidate_of D) Gs) a b) ->
  Forall (fun G => In G Gs) z /\ Permutation (part D false z ++ a) (part D true z ++ b).
Proof.
  unfold cell_solutions.
  destruct (order_candidates (map (candidate_of D) Gs)) as [ordered|] eqn:ordering; [|contradiction].
  apply order_candidates_sound in ordering as [ordered_perm _].
  assert (boundary : Forall (matches_boundary D) ordered).
  { eapply Permutation_Forall; [exact ordered_perm | apply candidate_boundaries]. }
  intros found. destruct (search_candidates_sound D ordered a b z boundary found) as [used balanced].
  split; [|exact balanced].
  pose proof (candidate_generators_permute D Gs ordered ordered_perm) as same.
  eapply Forall_impl; [|exact used]. intros G inside.
  eapply Permutation_in; [symmetry; exact same | exact inside].
Qed.

Theorem cell_solutions_complete D Gs a b z :
  (exists ordered, order_candidates (map (candidate_of D) Gs) = Some ordered) ->
  Forall (fun G => part D true [G] <> []) Gs ->
  Forall (fun G => In G Gs) z -> Permutation (part D false z ++ a) (part D true z ++ b) ->
  exists out, In out (cell_solutions (map (candidate_of D) Gs) a b) /\ Permutation out z.
Proof.
  intros [ordered ordering] nonempty used balanced.
  unfold cell_solutions. rewrite ordering.
  apply order_candidates_sound in ordering as (ordered_perm & sorted & self).
  assert (boundary : Forall (matches_boundary D) ordered).
  { eapply Permutation_Forall; [exact ordered_perm | apply candidate_boundaries]. }
  assert (negative : Forall (fun c => candidate_negative c <> []) ordered).
  { eapply Permutation_Forall; [exact ordered_perm | now apply Forall_map]. }
  assert (used_ordered : Forall (generated ordered) z).
  { eapply Forall_impl; [|exact used]. intros G inside.
    exact (Permutation_in G (candidate_generators_permute D Gs ordered ordered_perm) inside). }
  now apply (search_candidates_complete D ordered a b z boundary sorted self negative).
Qed.

Local Lemma minus_length_le a b : length (minus a b) <= length a.
Proof.
  revert a. induction b as [|G b IH]; intros a; cbn [minus].
  - reflexivity.
  - destruct (remove1 G a) as [tail|] eqn:removed; [|apply IH].
    apply remove1_sound, Permutation_length in removed. cbn [length] in removed.
    specialize (IH tail). lia.
Qed.

Local Lemma search_candidates_length_bound D cs a b z :
  Forall (matches_boundary D) cs ->
  In z (search_candidates cs a b) -> length z <= length cs * length a.
Proof.
  intros packets. revert a b z.
  induction packets as [|c cs [negative positive] packets IH]; intros a b z;
    cbn [search_candidates].
  - destruct (perm a b); [intros [<-|[]]; reflexivity|contradiction].
  - intros found. apply in_flat_map in found as ([k residual] & quota & found).
    apply in_map_iff in found as (tail & <- & found).
    pose proof (packet_options_bound _ _ _ _ quota) as copies.
    rewrite negative in quota. rewrite positive in found.
    pose proof (packet_replacement_size D (candidate_generator c) _ _ _ quota) as available.
    pose proof (minus_length_le a b) as remaining.
    set (next := residual ++ concat (repeat (part D false [candidate_generator c]) k)) in *.
    assert (next_bound : length next <= length a).
    { unfold next. rewrite length_app. rewrite length_app in available. lia. }
    specialize (IH next (minus b a) tail found).
    rewrite length_app, repeat_length. cbn [length]. nia.
Qed.

Theorem cell_solutions_length_bound D Gs a b z :
  In z (cell_solutions (map (candidate_of D) Gs) a b) ->
  length z <= length Gs * length a.
Proof.
  unfold cell_solutions.
  destruct (order_candidates (map (candidate_of D) Gs)) as [ordered|] eqn:ordering; [|contradiction].
  apply order_candidates_sound in ordering as [ordered_perm _].
  assert (boundary : Forall (matches_boundary D) ordered).
  { eapply Permutation_Forall; [exact ordered_perm|apply candidate_boundaries]. }
  apply Permutation_length in ordered_perm. rewrite length_map in ordered_perm.
  rewrite ordered_perm. exact (search_candidates_length_bound D ordered a b z boundary).
Qed.
