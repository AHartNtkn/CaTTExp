From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting GraySupport StrictCell StrictComplex StrictInterpret
  StrictSupports StrictOrder StrictFaces StrictCut StrictCutCell StrictDifferential StrictRadical
  StrictSubtowers StrictReconstruct StrictReach.
Import ListNotations.

Lemma subtower_trans n X m Y k Z :
  subtower n X m Y -> subtower m Y k Z -> subtower n X k Z.
Proof. induction 1; intros sub; [exact sub|apply source_tower|apply target_tower]; now apply IHsubtower. Qed.

Lemma set_top_parallel X Y c : tower_eq X Y -> parallel (set_top X c) Y.
Proof. destruct X, Y; simpl; tauto. Qed.

Lemma top_set_top X c : top (set_top X c) = c.
Proof. now destruct X. Qed.

Section TensorCells.
Context {T : Type} (G : Ctx T) (inv : pasting_invariant G) (x y : nat) (order : nat -> nat).
Hypothesis oriented : orients G order.
Local Abbreviation K := (tensor_complex G x y).
Local Abbreviation Cell := (is_cell K).
Local Abbreviation count := (count_occ tuple_eq_dec).

Lemma tensor_cut_cell n s u c a :
  Cell (S n) (cell_step s u c) ->
  Cell n (set_top s (tensor_cut G x y order a c (top s))).
Proof.
  unfold tensor_cut. apply cut_cell.
  - exact (tensor_lt_trans G order true).
  - exact (tensor_face_order G order oriented false).
  - intros w b face. apply (proj2 (tensor_reverse G order true w b)).
    exact (tensor_face_order G order oriented true w b face).
  - intros k sign w b [comp grade] face.
    destruct (tensor_boundary_graded G inv sign w b x y comp face) as [comp' grade'].
    split; [exact comp'|lia].
  - intros w [_ grade]. cbn [boundary_piece tensor_complex].
    now rewrite !(tensor_degree_one_boundary G inv _ w grade).
  - intros n' w _. exact (square_tuple G inv w).
Qed.

Lemma tensor_radical n X : Cell n X -> forall a, count (top X) a <= 1.
Proof.
  apply (cell_radical G x y order oriented).
  - intros k s u c a cell.
    exists (set_top s (tensor_cut G x y order a c (top s))).
    split; [exact (tensor_cut_cell k s u c a cell)|apply top_set_top].
  - intros k w [composes graded].
    apply (tensor_face_exists G inv true w x y composes). lia.
Qed.

Lemma tensor_boundary_bound n s u c : Cell (S n) (cell_step s u c) ->
  forall a,
  count (top s) a + count (boundary_bag K true c) a <= 1 /\
  count (top u) a + count (boundary_bag K false c) a <= 1.
Proof.
  apply (cell_boundary_bound G x y order oriented).
  - intros k s' u' c' a cell.
    exists (set_top s' (tensor_cut G x y order a c' (top s'))).
    split; [exact (tensor_cut_cell k s' u' c' a cell)|apply top_set_top].
  - intros k w [composes graded].
    apply (tensor_face_exists G inv true w x y composes). lia.
Qed.

Lemma in_cell_top n X w : Cell n X -> In w (top X) -> tensor_basis G x y n w.
Proof.
  intros cell found. exact (proj1 (Forall_forall _ _) (is_cell_top _ _ _ cell) w found).
Qed.

Definition lifted n X m Z :=
  Cell m Z /\ exists V, subtower n X m V /\ parallel Z V.

Lemma lift_face n X m Z w a :
  lifted n X m Z -> In w (top Z) -> face_step G w a ->
  exists k Y, lifted n X k Y /\ In a (top Y).
Proof.
  intros [cell (V & sub & par)] member face.
  apply (tuple_faces_exact G inv) in face.
  assert (step : exists sign, In a (tensor_boundary G sign w)) by
    (destruct face; [now exists false|now exists true]).
  destruct step as [sign step].
  destruct m as [|m], Z as [c|s u c]; try contradiction.
  - pose proof (in_cell_top 0 (base c) w cell member) as [_ grade].
    now rewrite (zero_tensor_boundary G sign w grade) in step.
  - destruct V as [c'|s' u' c']; [contradiction|].
    pose (cut := tensor_cut G x y order a c (top s)).
    exists m, (set_top s cut). split.
    + split; [exact (tensor_cut_cell m s u c a cell)|].
      exists s'. split.
      * eapply subtower_trans; [exact sub|]. apply source_tower. constructor.
      * exact (set_top_parallel s s' cut (proj1 par)).
    + rewrite top_set_top.
      exact (tensor_cut_keeps_face G x y order oriented a c (top s) (top u) w sign
        (proj1 (proj2 (proj2 (proj2 cell)))) member step).
Qed.

Lemma lift_path n X steps w a :
  face_path G steps w a ->
  forall m Z, lifted n X m Z -> In w (top Z) ->
  exists k Y, lifted n X k Y /\ In a (top Y).
Proof.
  induction 1 as [w|steps w v a first rest IH]; intros m Z inv_Z member.
  - eauto.
  - destruct (lift_face n X m Z w v inv_Z member first) as (k & Y & inv_Y & found).
    exact (IH k Y inv_Y found).
Qed.

Lemma lift_closed n X a : Cell n X -> In a (down G (flatten X)) ->
  exists m Z, lifted n X m Z /\ In a (top Z).
Proof.
  intros cell found. apply down_paths in found as (w & steps & seed & _ & path).
  destruct (flat_subtower K n X w cell seed) as (m & Z & sub & member).
  apply (lift_path n X steps w a path m Z); [|exact member].
  split; [exact (subtower_cell K n X m Z sub cell)|].
  exists Z. split; [exact sub|apply parallel_refl].
Qed.

Definition closed_support X a := In a (down G (flatten X)).

Lemma locate_row n X k s u c :
  Cell n X -> subtower n X (S k) (cell_step s u c) ->
  row_or_face G (closed_support X) k s u.
Proof.
  intros cell sub a closed grade.
  apply down_paths in closed as (seed & steps & seed_in & limit & path).
  destruct steps as [|steps].
  - assert (same : seed = a) by (inversion path; congruence). subst seed.
    destruct (flat_subtower K n X a cell seed_in) as (m & V & sub_V & in_V).
    pose proof (subtower_cell K n X m V sub_V cell) as cell_V.
    destruct (in_cell_top m V a cell_V in_V) as [_ level]. rewrite <- level, grade in sub_V.
    assert (below : k < n) by (pose proof (subtower_le _ _ _ _ sub); lia).
    destruct (subtower_parent n X k V sub_V below) as (l & r & c' & parent & [-> | ->]).
    + left.
      pose proof (subtowers_parallel K n X (S k) _ parent cell) as parallel1.
      pose proof (subtowers_parallel K n X (S k) _ sub cell) as parallel2.
      pose proof (parallel_trans _ _ _ parallel1 (parallel_sym _ _ parallel2)) as same.
      exact (Permutation_in a (tower_eq_top _ _ (proj1 same)) in_V).
    + right; left.
      pose proof (subtowers_parallel K n X (S k) _ parent cell) as parallel1.
      pose proof (subtowers_parallel K n X (S k) _ sub cell) as parallel2.
      pose proof (parallel_trans _ _ _ parallel1 (parallel_sym _ _ parallel2)) as same.
      exact (Permutation_in a (tower_eq_top _ _ (proj2 same)) in_V).
  - destruct (face_path_last G steps seed a path) as (b & prefix & face).
    assert (b_closed : closed_support X b).
    { apply down_paths. exists seed, steps. repeat split; auto; lia. }
    apply (tuple_faces_exact G inv) in face.
    right; right. destruct face as [face|face]; [exists b, false|exists b, true]; now split.
Qed.

Lemma shared_row_visible n X k s u c :
  Cell n X -> subtower n X (S k) (cell_step s u c) ->
  shared_row_is_exposed G (closed_support X) s u.
Proof.
  intros cell sub a b sign in_s in_u in_b face.
  pose proof (subtower_cell K n X (S k) _ sub cell) as [cell_s _].
  destruct (in_cell_top k s a cell_s in_s) as [_ a_grade].
  destruct (lift_closed n X b cell in_b) as (m & Z & [cell_Z (V & sub_V & par)] & in_Z).
  destruct (in_cell_top m Z b cell_Z in_Z) as [comp b_grade].
  pose proof (proj2 (tensor_boundary_graded G inv sign b a x y comp face)) as grade.
  assert (level : m = S k) by lia. rewrite level in cell_Z, sub_V. destruct Z as [z|s' u' c']; [contradiction|].
  pose proof (subtowers_parallel K n X (S k) _ sub cell) as par1.
  pose proof (subtowers_parallel K n X (S k) _ sub_V cell) as par2.
  pose proof (parallel_trans _ _ _ par1 (parallel_sym _ _ par2)) as par3.
  pose proof (parallel_trans _ _ _ par3 (parallel_sym _ _ par)) as rows.
  assert (in_s' : In a (top s')) by exact (Permutation_in a (tower_eq_top _ _ (proj1 rows)) in_s).
  assert (in_u' : In a (top u')) by exact (Permutation_in a (tower_eq_top _ _ (proj2 rows)) in_u).
  pose proof (tensor_boundary_bound k s' u' c' cell_Z a) as [positive negative].
  assert (face_count : 0 < count (boundary_bag K sign c') a).
  { apply (proj1 (count_occ_In tuple_eq_dec _ _)).
    apply in_flat_map. exists b. now split. }
  apply (proj1 (count_occ_In tuple_eq_dec _ _)) in in_s', in_u'.
  destruct sign; lia.
Qed.

Lemma closed_good n X m Z :
  Cell n X -> subtower n X m Z -> good_rows G (closed_support X) m Z.
Proof.
  revert Z. induction m as [|m IH]; intros [c|s u c] cell sub;
    pose proof (subtower_cell K _ _ _ _ sub cell) as cell_Z; try contradiction; [exact I|].
  cbn [good_rows]. split; [now apply (locate_row n X m s u c)|].
  split; [now apply (shared_row_visible n X m s u c)|].
  split.
  - intros a found. apply down_contains.
    eapply subtower_flatten; [eapply subtower_trans; [exact sub|apply source_tower; constructor]|].
    now apply top_in_flatten.
  - split.
    + intros a found. apply down_contains.
      eapply subtower_flatten; [exact sub|]. cbn [flatten].
      rewrite !in_app_iff. tauto.
    + split; apply IH; [exact cell| |exact cell|];
        eapply subtower_trans; [exact sub|apply source_tower; constructor|exact sub|apply target_tower; constructor].
Qed.

Theorem reconstruct_closed n X Y :
  Cell n X -> Cell n Y -> (forall a, closed_support X a <-> closed_support Y a) ->
  tower_eq X Y.
Proof.
  intros cell cell' same.
  apply (reconstruct_good G x y tensor_radical (closed_support X) n X Y cell cell').
  - exact (closed_good n X n X cell (self_tower n X)).
  - apply (good_rows_equivalent G (closed_support Y) (closed_support X)); [intros; symmetry; apply same|].
    exact (closed_good n Y n Y cell' (self_tower n Y)).
  - apply bag_counts. intros a.
    pose proof (tensor_radical n X cell a) as left.
    pose proof (tensor_radical n Y cell' a) as right.
    assert (member : In a (top X) <-> In a (top Y)).
    { rewrite (top_of_closed_support G inv x y n X cell),
        (top_of_closed_support G inv x y n Y cell').
      change (degree G a = n /\ closed_support X a <-> degree G a = n /\ closed_support Y a).
      now rewrite same. }
    rewrite !(count_occ_In tuple_eq_dec) in member. intuition lia.
Qed.

End TensorCells.

Theorem pasting_reconstruct {T} (G : Ctx T) x y n X Y :
  pasting G ->
  is_cell (tensor_complex G x y) n X ->
  is_cell (tensor_complex G x y) n Y ->
  (forall a, In a (down G (flatten X)) <-> In a (down G (flatten Y))) ->
  tower_eq X Y.
Proof.
  intros diagram left right same.
  destruct (pasting_order G diagram) as [order orientation].
  exact (reconstruct_closed G (pasting_context_invariant G diagram) x y order orientation
    n X Y left right same).
Qed.
