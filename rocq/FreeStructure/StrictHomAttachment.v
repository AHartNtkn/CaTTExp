From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting Weakening DerivedWithBase GraySupport StrictCell StrictComplex
  StrictInterpret StrictFaces StrictIntervals StrictFrontier StrictTensorRows StrictPieceUpdate
  StrictHomIndex StrictRowsWeaken StrictSigned StrictTensor StrictTensorMap StrictRowAttachment StrictCut.
Import ListNotations.

Lemma singleton_boundary_from_lookup {K} (G : Ctx K) i A sign :
  lookup G i = Some A ->
  tensor_boundary G sign [i] =
    match A with arr (arr _ _ _) (var l) (var r) => [[if sign then r else l]] | _ => [] end.
Proof.
  intros found. cbn [tensor_boundary map]. rewrite app_nil_r. unfold coordinate_face. now rewrite found.
Qed.

Section HomAttachment.
Context {K : Type} (G : Ctx K) (i : nat) (A : Ty K) (t u : Tm K).
Context (d : dangling G i (arr A t u)).
Local Abbreviation D := (add_pair G i (arr A t u)).
Local Abbreviation y := (len G).
Local Abbreviation f := (S (len G)).
Local Abbreviation r := (dim K A).

Lemma prefix_pair j B : lookup G j = Some B -> lookup D j = Some B.
Proof. intros lookup_j. now apply lookup_extend, lookup_extend. Qed.

Lemma lookup_added_target : lookup D y = Some (arr A t u).
Proof. apply lookup_extend, last_lookup. Qed.

Lemma lookup_added_cell : lookup D f = Some (arr (arr A t u) (var i) (var y)).
Proof. exact (last_lookup (extend G (arr A t u)) (arr (arr A t u) (var i) (var y))). Qed.

Lemma old_cell_faces_bounded c : In c (cells G) ->
  cell_src c < y /\ cell_tgt c < y.
Proof.
  intros present. destruct (cell_entry G c present) as (B & found & dim_c & faces).
  assert (positive_y : 0 < y) by (pose proof (lookup_bound G _ _ found); lia).
  destruct B as [|B s v]; [injection faces as -> ->; lia|].
  destruct B as [|B a b]; [injection faces as -> ->; lia|].
  pose proof (proj1 (pasting_dangling_invariant G i (arr A t u) d)) as inv.
  destruct (inv (level c) _ found) as (left & right & -> & -> & src & dst).
  injection faces as -> ->.
  split; eapply lookup_bound; eassumption.
Qed.

Lemma old_dangling_no_hit k old c :
  level old = i -> In c (cells G) -> hits_face k true old c = false.
Proof.
  intros at_i present. unfold hits_face.
  apply not_true_iff_false. intros hit.
  apply andb_true_iff in hit as [rank source].
  apply Nat.eqb_eq in rank, source. rewrite at_i in source.
  destruct (cell_entry G c present) as (B & found & dim_c & faces).
  destruct B as [|B s v]; [simpl in dim_c; lia|].
  destruct B as [|B a b]; [simpl in dim_c; lia|].
  pose proof (proj1 (pasting_dangling_invariant G i (arr A t u) d)) as inv.
  destruct (inv (level c) _ found) as (left & right & -> & -> & _ & _).
  injection faces as src _. subst left.
  apply (dangling_frontier G i (arr A t u) d i); [now left|].
  exists (level c), (arr B a b), (var right). now rewrite <- source.
Qed.

Lemma no_hit_fresh k sign c cs :
  (forall w, In w cs -> In w (cells G)) ->
  y <= level c -> existsb (hits_face k sign c) cs = false.
Proof.
  intros includes available.
  apply not_true_iff_false. intros hit.
  apply existsb_exists in hit as (v & present & face).
  unfold hits_face in face. apply andb_true_iff in face as [_ same].
  apply Nat.eqb_eq in same.
  destruct (old_cell_faces_bounded v (includes v present)).
  destruct sign; cbn in same; lia.
Qed.

Lemma hom_lookup_selected k old :
  In old (hom_cells (hom_at G k)) -> level old = i -> hom_dim old = r ->
  In [i] (hom_rows (hom_at G k) true r).
Proof.
  intros member at_i rank.
  change (In [i] (hom_rows (hom_from_cells (hom_cells (hom_at G k))) true r)).
  rewrite hom_rows_selected.
  apply in_map_iff. exists i. split; [reflexivity|]. unfold selected_levels.
  apply in_map_iff. exists old. split; [exact at_i|].
  apply filter_In. split; [exact member|]. rewrite rank, Nat.eqb_refl. cbn [andb].
  apply negb_true_iff, not_true_iff_false. intros hit.
  apply existsb_exists in hit as (w & in_h & tested).
  apply hom_cells_in in in_h as [in_G _].
  now rewrite (old_dangling_no_hit r old w at_i in_G) in tested.
Qed.

Theorem attached_hom_rows x z k :
  endpoints (arr A t u) = Some (var x, var z) ->
  position z (objects G) = Some k ->
  valid_hom G x z (hom_at G k) ->
  valid_hom D x z (hom_at D k) /\
  (forall sign n, hom_rows (hom_at D k) sign n =
    attach_rows (hom_rows (hom_at G k)) r [i] [y] [f] sign n).
Proof.
  intros ends pos old_hom.
  pose proof (proj1 (pasting_dangling_invariant G i (arr A t u) d)) as inv.
  pose proof (proj2 (pasting_dangling_invariant G i (arr A t u) d)) as found.
  pose proof (lookup_bound G i _ found) as index_i.
  destruct (find_cell G i _ x z inv found ends) as [old entry].
  apply find_some in entry as [member at_i]. apply Nat.eqb_eq in at_i.
  assert (old_h : hom_index old = k).
  { exact (cell_at_index G old (arr A t u) x z k member ltac:(now rewrite at_i) ends pos). }
  destruct (cell_entry G old member) as (B & lookup_B & rank_B & sides).
  rewrite at_i, found in lookup_B. injection lookup_B as same_B. subst B.
  cbn [dim] in rank_B. assert (rank_old : hom_dim old = r) by lia.
  set (cs := hom_cells (hom_at G k)).
  pose (right := {| level := y; hom_index := k; hom_dim := r;
                    cell_src := cell_src old; cell_tgt := cell_tgt old |}).
  pose (new := {| level := f; hom_index := k; hom_dim := S r; cell_src := i; cell_tgt := y |}).
  assert (updated : hom_at D k = hom_from_cells (cs ++ [right; new])).
  { rewrite (hom_at_arrow_active G i A t u x z k ends pos).
    rewrite <- sides. reflexivity. }
  assert (in_cs : In old cs) by (apply hom_cells_in; now split).
  assert (includes : forall w, In w cs -> In w (cells G)).
  { intros w w_in. exact (proj1 (proj1 (hom_cells_in G k w) w_in)). }
  assert (fresh_right : forall w, In w cs -> level w <> y).
  { intros w w_in. pose proof (old_cells_in_range G w (includes w w_in)). lia. }
  assert (zero_right : forall k' sign, existsb (hits_face k' sign right) cs = false).
  { intros k' sign. eapply no_hit_fresh; [exact includes|reflexivity]. }
  assert (zero_new : forall k' sign, existsb (hits_face k' sign new) cs = false).
  { intros k' sign. eapply no_hit_fresh; [exact includes|cbn [level new]; lia]. }
  assert (old_same : hom_from_cells cs = hom_at G k) by reflexivity.
  assert (selected : In [i] (hom_rows (hom_from_cells cs) true r)).
  { rewrite old_same. exact (hom_lookup_selected k old in_cs at_i rank_old). }
  destruct (valid_hom_weakening G D prefix_pair x z _ old_hom) as [graded [unit boundary]].
  rewrite <- old_same in graded, unit, boundary.
  assert (basis_i : tensor_basis D x z r [i]).
  { exact (variable_tensor_basis D i A t u x z (prefix_pair i _ found) ends). }
  assert (basis_y : tensor_basis D x z r [y]).
  { exact (variable_tensor_basis D y A t u x z lookup_added_target ends). }
  assert (basis_f : tensor_basis D x z (S r) [f]).
  { exact (variable_tensor_basis D f (arr A t u) (var i) (var y) x z lookup_added_cell ends). }
  assert (boundary_same : forall sign, tensor_boundary D sign [i] = tensor_boundary D sign [y]).
  { intros sign. now rewrite (singleton_boundary_from_lookup D i _ sign (prefix_pair i _ found)),
      (singleton_boundary_from_lookup D y _ sign lookup_added_target). }
  assert (face_l : tensor_boundary D false [f] = [[i]]).
  { exact (singleton_boundary_from_lookup D f _ false lookup_added_cell). }
  assert (face_r : tensor_boundary D true [f] = [[y]]).
  { exact (singleton_boundary_from_lookup D f _ true lookup_added_cell). }
  assert (rows_eq : forall sign n, hom_rows (hom_at D k) sign n =
      attach_rows (hom_rows (hom_from_cells cs)) r [i] [y] [f] sign n).
  { intros sign n. rewrite updated, !hom_rows_selected.
    unfold attach_rows. rewrite !hom_rows_selected.
    fold (attach_rows (fun sign k => map (fun i => [i]) (selected_levels cs sign k))
      r [i] [y] [f] sign n).
    rewrite <- at_i, <- rank_old.
    apply selected_levels_update.
    - exact in_cs.
    - exact (hom_cells_distinct G k).
    - exact (eq_sym rank_old).
    - now split.
    - cbn [new hom_dim]. now rewrite rank_old.
    - exact (eq_sym at_i).
    - reflexivity.
    - cbn [right level]. rewrite at_i. lia.
    - exact zero_right.
    - exact zero_new.
    - exact fresh_right. }
  split; [|intros sign n; now rewrite rows_eq, old_same].
  split.
  - intros sign n. rewrite rows_eq.
    destruct (Nat.eq_dec n (S r)) as [->|not_cell].
    + rewrite attach_at_new. apply Forall_app. split; [apply graded|constructor; [exact basis_f|constructor]].
    + destruct (Nat.eq_dec n r) as [->|not_target].
      * rewrite attach_at_boundary. destruct sign; [|apply graded].
        apply Forall_app. split; [apply remove_first_forall, graded|constructor; [exact basis_y|constructor]].
      * rewrite attach_elsewhere by assumption. apply graded.
  - split.
    + intros sign. rewrite rows_eq. destruct r as [|r].
      * rewrite attach_at_boundary. destruct sign; [|apply unit].
        destruct (unit true) as [w counts].
        assert (same : hom_rows (hom_from_cells cs) true 0 = [[i]]).
        { pose proof (Permutation_length counts) as length_one.
          destruct (hom_rows (hom_from_cells cs) true 0) as [|a [|b bs]]; cbn [length] in length_one;
            try lia.
          destruct selected as [->|none]; [reflexivity|contradiction]. }
        rewrite same. exists [y]. cbn [remove_first]. destruct (tuple_eq_dec [i] [i]); [reflexivity|congruence].
      * rewrite attach_elsewhere by lia. apply unit.
    + pose proof (attach_cellular_rows D _ _ _ _ _ boundary selected (proj2 basis_i)
        (proj2 basis_y) (proj2 basis_f) boundary_same face_l face_r) as [grade [zero step]].
      split.
      * intros sign n. rewrite rows_eq. apply grade.
      * split.
        -- intros sign. rewrite rows_eq. apply zero.
        -- intros sign n. unfold row_difference in *. rewrite !rows_eq. apply step.
Qed.


Theorem attached_hom_valid x z k :
  endpoints (arr A t u) = Some (var x, var z) ->
  position z (objects G) = Some k ->
  valid_hom G x z (hom_at G k) ->
  valid_hom D x z (hom_at D k).
Proof. intros ends pos valid. exact (proj1 (attached_hom_rows x z k ends pos valid)). Qed.

End HomAttachment.

Section Total.
Context {K : Type}.

Lemma last_snoc (xs : list nat) x : last (xs ++ [x]) 0 = x.
Proof.
  induction xs as [|y xs IH]; [reflexivity|].
  destruct xs; [reflexivity|exact IH].
Qed.

Lemma objects_last_position (G : Ctx K) before j :
  objects G = before ++ [j] -> position j (objects G) = Some (length before).
Proof.
  intros obj. rewrite obj. apply position_of_last.
  pose proof (objects_nodup G) as distinct. rewrite obj in distinct.
  pose proof (NoDup_remove_2 before [] j distinct) as fresh. now rewrite app_nil_r in fresh.
Qed.

Lemma new_object_hom (G : Ctx K) i :
  dangling G i star ->
  valid_hom (add_pair G i star) i (len G)
    (hom_at (add_pair G i star) (length (objects G))).
Proof.
  intros d. pose proof (proj1 (pasting_dangling_invariant G i star d)) as inv.
  rewrite (hom_at_new_object_last G i inv).
  assert (rows : forall sign k, hom_rows (hom_from_cells
      [{| level := S (len G); hom_index := length (objects G); hom_dim := 0;
          cell_src := 0; cell_tgt := 0 |}]) sign k =
      if Nat.eqb k 0 then [[S (len G)]] else []).
  { intros sign [|k]; [reflexivity|].
    unfold hom_rows, hom_from_cells, piece.
    cbn [hom_height hom_cells fold_right Nat.max Nat.eqb Nat.ltb]. reflexivity. }
  assert (grader : tensor_basis (add_pair G i star) i (len G) 0 [S (len G)]).
  { apply (variable_tensor_basis (add_pair G i star) (S (len G)) star (var i) (var (len G))).
    - exact (last_lookup (extend G star) (arr star (var i) (var (len G)))).
    - reflexivity. }
  split.
  - intros sign [|k]; rewrite rows; cbn [Nat.eqb]; [constructor; [exact grader|constructor]|constructor].
  - split.
    + intros sign. rewrite rows. now exists [S (len G)].
    + split.
      * intros sign [|k]; rewrite rows; cbn [Nat.eqb]; [now constructor; [apply grader|constructor]|constructor].
      * split.
        -- intros sign. rewrite rows. apply signed_components;
             cbn [Nat.eqb signed_boundary linear_boundary flat_map fst snd];
             now rewrite (zero_tensor_boundary _ _ _ (proj2 grader)).
        -- intros sign k. unfold row_difference. rewrite !rows.
           cbn [Nat.eqb signed_boundary linear_boundary flat_map].
           destruct (Nat.eqb k 0); intros a; unfold coefficient; cbn [fst snd];
             now rewrite !BinInt.Z.sub_diag.
Qed.

Lemma prefix_homs_arrow (G : Ctx K) i A t u x z b :
  objects G = b ++ [z] -> 0 < length b ->
  endpoints (arr A t u) = Some (var x, var z) ->
  let prefix := map (hom_at G) (seq 1 (length b - 1)) in
  homs G = prefix ++ [hom_at G (length b)] /\
  homs (add_pair G i (arr A t u)) = prefix ++ [hom_at (add_pair G i (arr A t u)) (length b)].
Proof.
  intros obj nonempty ends prefix.
  pose proof (objects_last_position G b z obj) as pos.
  assert (len_os : length (objects G) - 1 = S (length b - 1)).
  { rewrite obj, length_app. cbn [length]. lia. }
  assert (n_plus : 1 + (length b - 1) = length b) by lia.
  rewrite !homs_by_index, add_pair_objects, len_os, !seq_S, !map_app, n_plus.
  split; [reflexivity|]. f_equal. unfold prefix.
  apply map_ext_in. intros k found_k. apply in_seq in found_k as [_ upper].
  apply (hom_at_arrow_other G i A t u x z (length b) k ends pos). lia.
Qed.

Theorem dangling_hom_path (G : Ctx K) i A :
  dangling G i A ->
  hom_path G (hd 0 (objects G)) (last (objects G) 0) (homs G).
Proof.
  intros d. induction d as [|G i A d IH|G i A t u d IH]; [constructor| |exact IH].
  destruct (dangling_intervals G i A d) as [adjacent_G (before & j & objects_G & focus)].
  pose proof (proj1 (pasting_dangling_invariant G i A d)) as inv.
  pose proof (proj2 (pasting_dangling_invariant G i A d)) as found.
  assert (to_old_end : last (objects G) 0 = j) by now rewrite objects_G, last_snoc.
  change (hom_path (add_pair G i A) (hd 0 (objects (add_pair G i A)))
    (last (objects (add_pair G i A)) 0) (homs (add_pair G i A))).
  destruct A as [|A t u].
  - cbn [focus_target] in focus. subst j.
    rewrite homs_append_object by (try exact inv; rewrite objects_G, length_app; simpl; lia).
    rewrite add_pair_objects, last_snoc.
    assert (same_head : hd 0 (objects G ++ [len G]) = hd 0 (objects G)).
    { rewrite objects_G. now destruct before. }
    rewrite same_head.
    eapply hom_path_snoc; [|exact (new_object_hom G i d)].
    eapply (hom_path_weakening G (add_pair G i star)).
    + intros k B lookup_B. now apply lookup_extend, lookup_extend.
    + now rewrite <- to_old_end.
  - destruct focus as (x & endpoint).
    destruct (adjacent_G i _ found) as (a & b & same & near).
    rewrite endpoint in same. injection same as <- <-.
    assert (nonempty : 0 < length before).
    { destruct near as (l & r & shape). rewrite objects_G in shape.
      pose proof (f_equal (@length nat) shape) as count. rewrite !length_app in count.
      cbn [length] in count. lia. }
    destruct (prefix_homs_arrow G i A t u x j before objects_G nonempty endpoint) as [old_path new_path].
    rewrite old_path, to_old_end in IH. rewrite new_path, add_pair_objects, to_old_end.
    destruct (hom_path_unsnoc G _ _ _ _ IH) as (mid & first & old_hom).
    assert (endpoint_mid : endpoints (arr A t u) = Some (var mid, var j)).
    { assert (selected : exists old, In old (hom_cells (hom_at G (length before))) /\
        level old = i /\ hom_dim old = dim K A).
      { pose proof (objects_last_position G before j objects_G) as pos.
        destruct (find_cell G i _ x j inv found endpoint) as [old entry].
        apply find_some in entry as [member at_i]. apply Nat.eqb_eq in at_i.
        exists old. split.
        - apply hom_cells_in. split; [exact member|].
          exact (cell_at_index G old (arr A t u) x j (length before) member
            ltac:(now rewrite at_i) endpoint pos).
        - split; [exact at_i|].
          destruct (cell_entry G old member) as (B & lookup_B & rank & _).
          rewrite at_i, found in lookup_B. injection lookup_B as same_B. subst B. cbn [dim] in rank. lia. }
      destruct selected as (old & member & level_i & grade_i).
      pose proof (hom_lookup_selected G i A t u d (length before) old member level_i grade_i) as selected.
      destruct old_hom as (typed & _).
      pose proof (proj1 (Forall_forall _ _) (typed true (dim K A)) [i] selected) as [composes _].
      destruct composes as (z & inspected & same_z). cbn [composable] in same_z. subst z.
      unfold variable_endpoints in inspected. rewrite found, endpoint in inspected.
      injection inspected as ->. exact endpoint. }
    eapply hom_path_snoc.
    + eapply (hom_path_weakening G (add_pair G i (arr A t u))); [|exact first].
      intros k B lookup_B. now apply lookup_extend, lookup_extend.
    + exact (attached_hom_valid G i A t u d mid j (length before) endpoint_mid
        (objects_last_position G before j objects_G) old_hom).
Qed.

Theorem pasting_hom_path (G : Ctx K) :
  pasting G -> hom_path G (hd 0 (objects G)) (last (objects G) 0) (homs G).
Proof. intros [D i d]. exact (dangling_hom_path D i star d). Qed.

End Total.
