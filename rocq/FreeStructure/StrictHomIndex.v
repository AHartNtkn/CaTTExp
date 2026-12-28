From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting Weakening DerivedWithBase GraySupport StrictCell StrictComplex
  StrictInterpret StrictTypedMap StrictFaces StrictIntervals StrictTensorRows StrictPieceUpdate.
Import ListNotations.

Local Lemma flat_map_ext_members {A B} (f g : A -> list B) xs :
  (forall x, In x xs -> f x = g x) -> flat_map f xs = flat_map g xs.
Proof.
  induction xs as [|x xs IH]; intros same; [reflexivity|].
  cbn [flat_map]. rewrite (same x (or_introl eq_refl)).
  now rewrite IH by (intros a present; apply same; now right).
Qed.

Section HomIndex.
Context {K : Type}.

Lemma nodup_snoc {T} (xs : list T) x : NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
Proof.
  intros unique. induction unique as [|a xs apart unique IH]; intros fresh.
  - repeat constructor. tauto.
  - cbn [app]. constructor.
    + rewrite in_app_iff. cbn [In]. intros [found|[->|impossible]];
        [exact (apart found)|apply fresh; now left|contradiction].
    + apply IH. intros found. apply fresh. now right.
Qed.

Lemma objects_nodup (G : Ctx K) : NoDup (objects G).
Proof.
  induction G as [|G IH A]; [constructor|].
  rewrite objects_extend. destruct A; [|exact IH].
  apply nodup_snoc; [exact IH|]. intros found.
  apply objects_lookup in found. pose proof (lookup_bound _ _ _ found). lia.
Qed.

Lemma position_snoc_found v xs w i : position v xs = Some i ->
  position v (xs ++ [w]) = Some i.
Proof.
  revert i. induction xs as [|x xs IH]; intros i found; [discriminate|].
  cbn [app position] in *. destruct (Nat.eqb v x); [exact found|].
  destruct (position v xs) as [n|] eqn:looked; [|discriminate].
  injection found as <-. now rewrite (IH n eq_refl).
Qed.

Lemma position_of_last v xs : ~ In v xs -> position v (xs ++ [v]) = Some (length xs).
Proof.
  induction xs as [|x xs IH]; intros absent.
  - cbn [app position length]. now rewrite Nat.eqb_refl.
  - cbn [app position length]. destruct (Nat.eqb v x) eqn:same.
    + apply Nat.eqb_eq in same as ->. contradict absent. now left.
    + rewrite IH; [reflexivity|]. contradict absent. now right.
Qed.

Lemma position_sound v xs i : position v xs = Some i -> In v xs.
Proof.
  revert i. induction xs as [|x xs IH]; intros i found; [discriminate|].
  cbn [position] in found. destruct (Nat.eqb v x) eqn:same.
  - apply Nat.eqb_eq in same as ->. now left.
  - destruct (position v xs); [right; now eapply IH|discriminate].
Qed.

Lemma entry_cell_object_append (G : Ctx K) fresh i A :
  pasting_invariant G -> lookup G i = Some A ->
  entry_cell (objects G ++ [fresh]) (i, A) = entry_cell (objects G) (i, A).
Proof.
  intros inv found. destruct A as [|A t u]; [reflexivity|].
  destruct (pasting_variable_ends G inv i A t u found) as (s & v & ends).
  destruct (pasting_object_endpoints G inv i _ s v found ends) as [_ lookup_v].
  destruct (position_exists v (objects G) (proj2 (objects_lookup G v) lookup_v)) as [n index].
  unfold entry_cell. now rewrite ends, index, (position_snoc_found v (objects G) fresh n index).
Qed.

Definition hom_at (G : Ctx K) k :=
  hom_from_cells (filter (fun c => Nat.eqb (hom_index c) k) (cells G)).

Lemma homs_by_index (G : Ctx K) :
  homs G = map (hom_at G) (seq 1 (length (objects G) - 1)).
Proof. reflexivity. Qed.

Lemma old_cells_in_range (G : Ctx K) c : In c (cells G) -> level c < len G.
Proof.
  intros found. destruct (cell_entry G c found) as (A & lookup_A & _ & _).
  exact (lookup_bound _ _ _ lookup_A).
Qed.

Lemma cells_nodup (G : Ctx K) : NoDup (map level (cells G)).
Proof.
  unfold cells. generalize (objects G).
  intros os. induction G as [|G IH A]; [constructor|].
  cbn [entries]. rewrite flat_map_app, map_app. cbn [flat_map].
  rewrite app_nil_r. unfold entry_cell.
  destruct (endpoints A) as [[s [t| | |]]|]; try now rewrite app_nil_r.
  destruct (position t os) as [k|]; [|now rewrite app_nil_r].
  destruct (cell_boundary A) as [l u]. cbn [map level]. apply nodup_snoc; [exact IH|].
  intros found. apply in_map_iff in found as (c & eq_level & in_c).
  apply in_flat_map in in_c as ([v B] & present & constructed).
  destruct (endpoints B) as [[a [b| | |]]|]; try contradiction.
  destruct (position b os) as [m|]; [|contradiction].
  destruct (cell_boundary B). destruct constructed as [<-|none]; [|contradiction].
  cbn [level] in eq_level. subst v.
  apply entries_lookup in present. pose proof (lookup_bound _ _ _ present). lia.
Qed.

Lemma position_bound v xs i : position v xs = Some i -> i < length xs.
Proof.
  revert i. induction xs as [|x xs IH]; intros i found; [discriminate|].
  cbn [position length] in *. destruct (Nat.eqb v x).
  - now injection found as <-; lia.
  - destruct (position v xs) as [k|]; [|discriminate].
    injection found as <-. pose proof (IH _ eq_refl). lia.
Qed.

Lemma cell_index_bound (G : Ctx K) c :
  In c (cells G) -> hom_index c < length (objects G).
Proof.
  intros found. unfold cells in found.
  apply in_flat_map in found as ([v A] & _ & in_entry).
  unfold entry_cell in in_entry.
  destruct (endpoints A) as [[s [t| | |]]|]; try contradiction.
  destruct (position t (objects G)) as [k|] eqn:pos; try contradiction.
  destruct (cell_boundary A). destruct in_entry as [<-|none]; [|contradiction].
  exact (position_bound t (objects G) k pos).
Qed.

Definition add_pair (G : Ctx K) i A :=
  extend (extend G A) (arr A (var i) (var (len G))).

Lemma add_pair_objects G i A :
  objects (add_pair G i A) =
  match A with star => objects G ++ [len G] | arr _ _ _ => objects G end.
Proof. unfold add_pair. now rewrite !objects_extend. Qed.

Lemma cells_append_object G i :
  pasting_invariant G ->
  cells (add_pair G i star) =
    cells G ++ [{| level := S (len G); hom_index := length (objects G);
                   hom_dim := 0; cell_src := 0; cell_tgt := 0 |}].
Proof.
  intros inv. unfold cells at 1. rewrite add_pair_objects.
  unfold add_pair. cbn [entries len]. rewrite !flat_map_app.
  cbn [flat_map entry_cell endpoints cell_boundary dim].
  assert (fresh : ~ In (len G) (objects G)).
  { intros found. apply objects_lookup in found.
    pose proof (lookup_bound _ _ _ found). lia. }
  rewrite (position_of_last (len G) (objects G) fresh). cbn [app].
  f_equal. unfold cells. rewrite app_nil_r.
  apply flat_map_ext_members. intros [v A] present.
  eapply entry_cell_object_append; [exact inv|now apply entries_lookup].
Qed.

Lemma cells_append_arrow G i (A : Ty K) t u s v k :
  endpoints (arr A t u) = Some (var s, var v) ->
  position v (objects G) = Some k ->
  cells (add_pair G i (arr A t u)) =
    let '(a,b) := cell_boundary (arr A t u) in
    cells G ++
      [{| level := len G; hom_index := k; hom_dim := dim K A;
          cell_src := a; cell_tgt := b |};
       {| level := S (len G); hom_index := k; hom_dim := S (dim K A);
          cell_src := i; cell_tgt := len G |}].
Proof.
  intros ends pos. unfold cells at 1. rewrite add_pair_objects.
  unfold add_pair. cbn [entries len]. rewrite !flat_map_app. cbn [flat_map].
  unfold entry_cell. cbn [endpoints]. cbn [endpoints] in ends.
  rewrite ends, pos. destruct (cell_boundary (arr A t u)).
  cbn [dim]. replace (S (dim K A) - 1) with (dim K A) by lia.
  replace (S (S (dim K A)) - 1) with (S (dim K A)) by lia.
  now rewrite !app_nil_r, <- app_assoc.
Qed.

Lemma cell_at_index (G : Ctx K) c A s t k :
  In c (cells G) -> lookup G (level c) = Some A ->
  endpoints A = Some (var s, var t) ->
  position t (objects G) = Some k ->
  hom_index c = k.
Proof.
  unfold cells. intros found lookup_A ends pos.
  apply in_flat_map in found as ([v B] & present & built).
  unfold entry_cell in built.
  destruct (endpoints B) as [[u [w| | |]]|] eqn:ends_B; try contradiction.
  destruct (position w (objects G)) as [j|] eqn:pos_B; try contradiction.
  destruct (cell_boundary B). destruct built as [<-|none]; [|contradiction].
  cbn [level hom_index] in *.
  apply entries_lookup in present. rewrite present in lookup_A. injection lookup_A as <-.
  rewrite ends in ends_B. injection ends_B as <- <-. congruence.
Qed.

Lemma hom_cells_in (G : Ctx K) k c :
  In c (hom_cells (hom_at G k)) <-> In c (cells G) /\ hom_index c = k.
Proof.
  unfold hom_at, hom_from_cells. cbn [hom_cells].
  rewrite filter_In, Nat.eqb_eq. reflexivity.
Qed.

Lemma hom_cells_distinct (G : Ctx K) k : NoDup (map level (hom_cells (hom_at G k))).
Proof.
  unfold hom_at, hom_from_cells. cbn [hom_cells].
  apply filter_levels_nodup, cells_nodup.
Qed.

Lemma hom_at_over_bound (G : Ctx K) k :
  length (objects G) <= k -> hom_at G k = hom_from_cells [].
Proof.
  intros bound. unfold hom_at. f_equal.
  pose proof (cells_nodup G) as unique.
  remember (cells G) as cs eqn:known.
  assert (valid : forall c, In c cs -> hom_index c < length (objects G)).
  { intros c found. apply cell_index_bound. now rewrite <- known. }
  clear known unique.
  induction cs as [|c cs IH]; [reflexivity|].
  cbn [filter]. destruct (Nat.eqb (hom_index c) k) eqn:index.
  - apply Nat.eqb_eq in index. pose proof (valid c (or_introl eq_refl)). lia.
  - apply IH. intros w found. now apply valid; right.
Qed.

Lemma hom_at_new_object_old G i k :
  pasting_invariant G -> k < length (objects G) ->
  hom_at (add_pair G i star) k = hom_at G k.
Proof.
  intros inv below. unfold hom_at.
  rewrite (cells_append_object G i inv), filter_app. cbn [filter hom_index].
  assert (not_last : Nat.eqb (length (objects G)) k = false) by (apply Nat.eqb_neq; lia).
  now rewrite not_last, app_nil_r.
Qed.

Lemma hom_at_new_object_last G i :
  pasting_invariant G ->
  hom_at (add_pair G i star) (length (objects G)) =
  hom_from_cells [{| level := S (len G); hom_index := length (objects G);
                     hom_dim := 0; cell_src := 0; cell_tgt := 0 |}].
Proof.
  intros inv. unfold hom_at at 1.
  rewrite (cells_append_object G i inv), filter_app. cbn [filter hom_index].
  rewrite Nat.eqb_refl.
  pose proof (hom_at_over_bound G (length (objects G)) (Nat.le_refl _)) as old.
  pose proof (f_equal hom_cells old) as empty.
  change (filter (fun c => Nat.eqb (hom_index c) (length (objects G))) (cells G) = []) in empty.
  now rewrite empty.
Qed.

Lemma homs_append_object G i :
  pasting_invariant G -> 0 < length (objects G) ->
  homs (add_pair G i star) =
  homs G ++ [hom_at (add_pair G i star) (length (objects G))].
Proof.
  intros inv nonempty. rewrite !homs_by_index, add_pair_objects, length_app. cbn [length].
  replace (length (objects G) + 1 - 1) with (S (length (objects G) - 1)) by lia.
  rewrite seq_S, map_app. cbn [map].
  replace (1 + (length (objects G)-1)) with (length (objects G)) by lia.
  f_equal. apply map_ext_in. intros k at_index. apply in_seq in at_index as [_ below].
  apply hom_at_new_object_old; [exact inv|lia].
Qed.

Lemma hom_at_arrow_other G i (A : Ty K) t u s v k q :
  endpoints (arr A t u) = Some (var s, var v) ->
  position v (objects G) = Some k ->
  q <> k ->
  hom_at (add_pair G i (arr A t u)) q = hom_at G q.
Proof.
  intros ends pos different. unfold hom_at. rewrite (cells_append_arrow G i A t u s v k ends pos).
  destruct (cell_boundary (arr A t u)).
  rewrite filter_app. cbn [filter hom_index].
  assert (not_active : Nat.eqb k q = false) by (apply Nat.eqb_neq; congruence).
  now rewrite not_active, app_nil_r.
Qed.

Lemma hom_at_arrow_active G i (A : Ty K) t u s v k :
  endpoints (arr A t u) = Some (var s, var v) ->
  position v (objects G) = Some k ->
  hom_at (add_pair G i (arr A t u)) k =
    let '(a,b) := cell_boundary (arr A t u) in
    hom_from_cells (hom_cells (hom_at G k) ++
      [{| level := len G; hom_index := k; hom_dim := dim K A; cell_src := a; cell_tgt := b |};
       {| level := S (len G); hom_index := k; hom_dim := S (dim K A);
          cell_src := i; cell_tgt := len G |}]).
Proof.
  intros ends pos. unfold hom_at. rewrite (cells_append_arrow G i A t u s v k ends pos).
  destruct (cell_boundary (arr A t u)).
  rewrite filter_app. cbn [filter hom_index hom_from_cells hom_cells].
  now rewrite Nat.eqb_refl.
Qed.

End HomIndex.
