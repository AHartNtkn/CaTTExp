From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting GrayBasis GraySupport GraySupportFacts DesArity
  DesIdentity StrictCell StrictComplex StrictSubstitution StrictTensorRows StrictRowAttachment StrictHomAttachment StrictHomIndex
  StrictIntervals StrictCut StrictPieceUpdate StrictInterpret StrictFaces OneCellCases DerivedWithBase Weakening.
Import ListNotations.

Section Composition.
Context {K : Type}.

Definition disk_levels n (sign : bool) k :=
  if Nat.ltb k n then [[2 + (k+k) + if sign then 1 else 0]]
  else if Nat.eqb k n then [[2 + (n+n)]] else [].

Lemma disk_next n :
  disk (K:=K) (S (S n)) =
    add_pair (disk (K:=K) (S n)) (2 + (n+n)) (disk_ty (S n)).
Proof.
  unfold add_pair. rewrite disk_len. cbn [disk disk_ty].
  replace (S n + S n) with (2 + (n+n)) by lia.
  reflexivity.
Qed.

Lemma disk_arc n : valid_hom (disk (K:=K) (S n)) 0 1 (hom_at (disk (K:=K) (S n)) 1).
Proof.
  pose proof (pasting_hom_path _ (disk_pasting (K:=K) (S n))) as path.
  rewrite homs_by_index, disk_objects in path.
  change (hom_path (disk (K:=K) (S n)) 0 1 ([hom_at (disk (K:=K) (S n)) 1])) in path.
  destruct (hom_path_unsnoc _ _ _ [] _ path) as (x & prefix & valid).
  inversion prefix; subst. exact valid.
Qed.

Lemma disk_row_formula n sign k :
  hom_rows (hom_at (disk (K:=K) (S n)) 1) sign k = disk_levels n sign k.
Proof.
  revert sign k. induction n as [|n IH]; intros sign k.
  - destruct k; reflexivity.
  - rewrite disk_next.
    pose proof (disk_dangling (K:=K) (S n)) as d.
    replace (S n + S n) with (2+(n+n)) in d by lia.
    cbn [disk_ty] in d.
    assert (pos : position 1 (objects (disk (K:=K) (S n))) = Some 1)
      by (rewrite disk_objects; reflexivity).
    assert (ends : endpoints (disk_ty (K:=K) (S n)) = Some (var 0, var 1)) by apply disk_endpoints.
    pose proof (proj2 (attached_hom_rows _ _ _ _ _ d 0 1 1 ends pos (disk_arc n)) sign k) as update.
    change (hom_rows (hom_at (add_pair (disk (K:=K) (S n)) (2+(n+n))
      (arr (disk_ty n) (var (n+n)) (var (S (n+n))))) 1) sign k = disk_levels (S n) sign k).
    rewrite update, disk_dim, disk_len. unfold attach_rows, disk_levels in *.
    rewrite !IH. destruct (Nat.eq_dec k (S n)) as [->|not_upper].
    + rewrite Nat.eqb_refl. rewrite !Nat.ltb_irrefl, ?Nat.eqb_refl.
      assert (no : (S n <? n) = false) by (apply Nat.ltb_ge; lia).
      assert (different : (S n =? n) = false) by (apply Nat.eqb_neq; lia).
      rewrite no, different. cbn. replace (S (S (S n + S n))) with (2 + (S n + S n)) by lia.
      reflexivity.
    + apply Nat.eqb_neq in not_upper. rewrite !not_upper.
      destruct (Nat.lt_trichotomy k n) as [below|[->|above]].
      * assert (a : (k <? n) = true) by (apply Nat.ltb_lt; lia).
        assert (b : (k <? S n) = true) by (apply Nat.ltb_lt; lia).
        assert (different : (k =? n) = false) by (apply Nat.eqb_neq; lia).
        now rewrite a, b, different, andb_false_r.
      * rewrite Nat.eqb_refl, Nat.ltb_irrefl. rewrite andb_true_r.
        assert (below : (n <? S n) = true) by (apply Nat.ltb_lt; lia).
        rewrite below. destruct sign.
        -- cbn [remove_first]. destruct (tuple_eq_dec [2+(n+n)] [2+(n+n)]); [|congruence].
           cbn. f_equal. f_equal. lia.
        -- now rewrite Nat.add_0_r.
      * assert (b : (k <? S n) = false) by (apply Nat.ltb_ge; lia).
        assert (a : (k <? n) = false) by (apply Nat.ltb_ge; lia).
        assert (different : (k =? n) = false) by (apply Nat.eqb_neq; lia).
        now rewrite a, b, different, andb_false_r.
Qed.

Definition composition_levels n (sign : bool) k :=
  if Nat.ltb k n then [[2 + (k+k) + if sign then 1 else 0]]
  else if Nat.eqb k n then [[(if sign then 5 else 2) + (n+n)]]
  else if Nat.eqb k (S n) then [[4+(n+n)]; [6+(n+n)]]
  else [].

Lemma composition_as_pair n :
  composition_context (K:=K) (S n) =
  add_pair (disk (K:=K) (S (S n))) (3+(n+n)) (disk_ty (S n)).
Proof.
  unfold composition_context, add_pair. rewrite disk_len.
  replace (S (S n + S n)) with (3+(n+n)) by lia.
  replace (S (S (S n) + S (S n))) with (3+(S n + S n)) by lia.
  reflexivity.
Qed.

Lemma composition_row_formula n sign k :
  hom_rows (hom_at (composition_context (K:=K) (S n)) 1) sign k = composition_levels n sign k.
Proof.
  rewrite composition_as_pair.
  pose proof (psd _ _ (disk_ty (S n)) (S n + S n) (S (S n + S n))
    (disk_dangling (K:=K) (S (S n)))) as d.
  replace (S (S n + S n)) with (3+(n+n)) in d by lia.
  cbn [disk_ty] in d.
  assert (pos : position 1 (objects (disk (K:=K) (S (S n)))) = Some 1)
    by (rewrite disk_objects; reflexivity).
  assert (ends : endpoints (disk_ty (K:=K) (S n)) = Some (var 0, var 1)) by apply disk_endpoints.
  pose proof (proj2 (attached_hom_rows _ _ _ _ _ d 0 1 1 ends pos (disk_arc (S n))) sign k) as update.
  change (hom_rows (hom_at (add_pair (disk (K:=K) (S (S n))) (3+(n+n))
    (arr (disk_ty n) (var (n+n)) (var (S (n+n))))) 1) sign k = composition_levels n sign k).
  rewrite update, disk_dim, disk_len. unfold attach_rows, composition_levels, disk_levels in *.
  rewrite !disk_row_formula. unfold disk_levels.
  destruct (Nat.eq_dec k (S n)) as [->|not_upper].
  - rewrite Nat.eqb_refl, Nat.ltb_irrefl. rewrite ?Nat.eqb_refl.
    assert (lower : (S n <? n) = false) by (apply Nat.ltb_ge; lia).
    assert (different : (S n =? n) = false) by (apply Nat.eqb_neq; lia).
    rewrite lower, different, ?Nat.eqb_refl. cbn.
    repeat f_equal; lia.
  - apply Nat.eqb_neq in not_upper. rewrite !not_upper.
    destruct (Nat.lt_trichotomy k n) as [below|[->|above]].
    + assert (a : (k <? n) = true) by (apply Nat.ltb_lt; lia).
      assert (b : (k <? S n) = true) by (apply Nat.ltb_lt; lia).
      assert (different : (k =? n) = false) by (apply Nat.eqb_neq; lia).
      now rewrite a, b, different, andb_false_r.
    + rewrite Nat.eqb_refl, Nat.ltb_irrefl, andb_true_r.
      assert (b : (n <? S n) = true) by (apply Nat.ltb_lt; lia).
      rewrite b. destruct sign.
      * replace (2+(n+n)+1) with (3+(n+n)) by lia.
        cbn [remove_first]. destruct (tuple_eq_dec [3+(n+n)] [3+(n+n)]); [|congruence].
        cbn. repeat f_equal; lia.
      * now rewrite Nat.add_0_r.
    + assert (a : (k <? n) = false) by (apply Nat.ltb_ge; lia).
      assert (b : (k <? S n) = false) by (apply Nat.ltb_ge; lia).
      assert (different : (k =? n) = false) by (apply Nat.eqb_neq; lia).
      now rewrite a, b, different, andb_false_r.
Qed.

Lemma chain_single_hom h sign k : chain sign k [h] = hom_rows h sign k.
Proof.
  rewrite chain_tensor_rows. unfold tensor_rows.
  rewrite seq_S, flat_map_app. cbn [flat_map].
  replace (0+k) with k by lia. rewrite Nat.sub_diag. cbn [chain Nat.eqb].
  rewrite product_right_unit, app_nil_r.
  assert (empty : forall xs,
    (forall i, In i xs -> i < k) ->
    flat_map (fun i => product_support (hom_rows h sign i)
      (chain (flip i sign) (k-i) [])) xs = []).
  { intros xs fits. induction xs as [|i xs IH]; [reflexivity|].
    cbn [flat_map chain].
    assert (test : Nat.eqb (k - i) 0 = false) by
      (apply Nat.eqb_neq; pose proof (fits i (or_introl eq_refl)); lia).
    rewrite test, product_empty_right. apply IH. firstorder. }
  rewrite empty; [reflexivity|]. intros q found. apply in_seq in found. lia.
Qed.

Lemma composition_homs n :
  homs (composition_context (K:=K) (S n)) = [hom_at (composition_context (K:=K) (S n)) 1].
Proof.
  rewrite homs_by_index, composition_as_pair, add_pair_objects, disk_objects.
  reflexivity.
Qed.

Lemma max_height_present cs : cs <> [] ->
  exists c, In c cs /\ hom_dim c = hom_height (hom_from_cells cs).
Proof.
  induction cs as [|c cs IH]; [tauto|]. intros _.
  destruct cs as [|d cs].
  - exists c. split; [now left|]. cbn [hom_from_cells hom_height fold_right]. lia.
  - destruct (IH ltac:(discriminate)) as (e & at_cs & grade).
    change (exists w, In w (c :: d :: cs) /\
      hom_dim w = Nat.max (hom_dim c) (hom_height (hom_from_cells (d :: cs)))).
    destruct (Nat.le_ge_cases (hom_dim c) (hom_height (hom_from_cells (d :: cs)))).
    + exists e. split; [now right|]. now rewrite Nat.max_r.
    + exists c. split; [now left|]. symmetry. now apply Nat.max_l.
Qed.

Lemma composition_height n : tensor_dim (homs (composition_context (K:=K) (S n))) = S n.
Proof.
  rewrite composition_homs. cbn [tensor_dim fold_right]. rewrite Nat.add_0_r.
  set (h := hom_at (composition_context (K:=K) (S n)) 1).
  assert (greatest : hom_rows h true (S n) <> []).
  { unfold h. rewrite composition_row_formula. unfold composition_levels.
    assert (a : (S n <? n) = false) by (apply Nat.ltb_ge; lia).
    assert (b : (S n =? n) = false) by (apply Nat.eqb_neq; lia).
    rewrite a, b, Nat.eqb_refl. discriminate. }
  assert (bound : S n <= hom_height h).
  { destruct (Nat.lt_ge_cases (hom_height h) (S n)) as [contradiction|ok]; [|exact ok].
    exfalso. apply greatest. unfold hom_rows. now rewrite piece_above. }
  assert (nonempty : hom_cells h <> []).
  { intros cells_empty. apply greatest.
    unfold hom_rows, piece. rewrite cells_empty.
    destruct (Nat.eqb (S n) (hom_height h)), (Nat.ltb (S n) (hom_height h)); reflexivity. }
  assert (exists c, In c (hom_cells h) /\ hom_dim c = hom_height h) as (c & present & grade).
  { apply (max_height_present (hom_cells h) nonempty). }
  assert (at_top : In [level c] (hom_rows h true (hom_height h))).
  { unfold hom_rows, piece. rewrite Nat.eqb_refl.
    apply in_map_iff. exists (level c). split; [reflexivity|].
    apply in_map_iff. exists c. split; [reflexivity|].
    apply filter_In. split; [exact present|now apply Nat.eqb_eq]. }
  destruct (Nat.lt_ge_cases (S n) (hom_height h)) as [above|ok]; [|lia].
  unfold h at 1 in at_top. rewrite composition_row_formula in at_top. unfold composition_levels in at_top.
  assert (a : (hom_height h <? n) = false) by (apply Nat.ltb_ge; lia).
  assert (b : (hom_height h =? n) = false) by (apply Nat.eqb_neq; lia).
  assert (c' : (hom_height h =? S n) = false) by (apply Nat.eqb_neq; lia).
  rewrite a, b, c' in at_top. contradiction.
Qed.

Lemma composition_lower n :
  forall k, k <= n ->
  lower_chains k (homs (composition_context (K:=K) (S n))) = type_support (disk_ty (K:=K) (S k)).
Proof.
  induction k as [|k IH]; intros bound; [reflexivity|].
  cbn [lower_chains disk_ty type_support]. rewrite IH by lia.
  rewrite composition_homs, !chain_single_hom, !composition_row_formula.
  unfold composition_levels.
  assert (below : (k <? n) = true) by (apply Nat.ltb_lt; lia).
  rewrite below. cbn [type_support disk_ty].
  replace (2+(k+k)+0) with (S k+S k) by lia.
  replace (2+(k+k)+1) with (S (S k+S k)) by lia.
  reflexivity.
Qed.

Lemma composition_ends_cells n : cell_term (composition_context (K:=K) n) (var (n+n)) (disk_ty n) /\ cell_term (composition_context (K:=K) n) (var (3+(n+n))) (disk_ty n).
Proof.
  split; (apply variable_cell; [exact (pasting_context_invariant _ (composition_pasting n))|]); unfold composition_context.
  - cbn [disk]. do 4 apply lookup_extend. apply disk_top_lookup.
  - apply lookup_extend. replace (3+(n+n)) with (len (disk (K:=K) (S n))) by (rewrite disk_len; lia). apply last_lookup.
Qed.
Theorem composition_total n : let G := composition_context (K:=K) (S n) in let A := disk_ty (S n) in total_case G A (term_support (var (S n+S n)) A) (term_support (var (3+(S n+S n))) A) = true.
Proof.
  intros G A. subst G A. unfold total_case. cbv zeta.
  repeat rewrite andb_true_iff.
  pose proof (composition_height n) as height.
  split.
  - change (ends_ok (composition_context (K:=K) (S n)) (disk_ty (S n)) = true).
    unfold ends_ok. rewrite disk_endpoints.
    rewrite composition_as_pair, add_pair_objects, disk_objects. reflexivity.
  - split.
    + apply Nat.eqb_eq. rewrite height. exact (disk_dim (K:=K) (S n)).
    + assert (boundary_formula : forall sign,
        GrayBasis.boundary sign (homs (composition_context (K:=K) (S n))) =
        type_support (disk_ty (K:=K) (S n)) ++ [[(if sign then 5 else 2)+(n+n)]]).
      { intros sign. unfold GrayBasis.boundary. rewrite height, Nat.sub_1_r.
        cbn [Nat.pred]. rewrite composition_lower by lia.
        rewrite composition_homs, chain_single_hom, composition_row_formula.
        unfold composition_levels. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. }
      fold (disk_ty (K:=K) (S n)). rewrite !boundary_formula.
      replace (S n + S n) with (2+(n+n)) by lia.
      replace (3+(2+(n+n))) with (5+(n+n)) by lia.
      split; apply support_eqb_spec; intros w; apply down_congr;
        intros a; unfold term_support; cbn [top_support]; rewrite !in_app_iff; tauto.
Qed.

Theorem composition_gray_side n :
  gray_side (composition_context (K:=K) n) (disk_ty n) (var (n+n)) (var (3+(n+n))) = true.
Proof.
  destruct n as [|n]; [reflexivity|]. destruct (composition_ends_cells (S n)) as [ct cu].
  apply total_accepted; [apply composition_pasting|exact ct|exact cu|discriminate|apply composition_total].
Qed.
End Composition.
