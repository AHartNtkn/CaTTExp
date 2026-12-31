(* Def 24 on kernel cell chains. The arity of a typed node is the number
   of its children. The offset of a reflected child counts leaves on
   the other side of it. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces BoundarySlots CertifiedPointPlug
  ChainCorrespondence CoherenceDomain GraftBoundary PastingDuality PastingDualityGenerators.
Import ListNotations.

Local Abbreviation mirror := (orient_generator Mirror).
Local Abbreviation reflected := (orient_lookup Mirror).
Local Definition mirror_forest Gs := rev (map mirror Gs).

Local Lemma mirror_forest_app left right :
  mirror_forest (left ++ right) = mirror_forest right ++ mirror_forest left.
Proof. unfold mirror_forest. now rewrite map_app, rev_app_distr. Qed.

Local Lemma mirror_sum f f' Gs :
  (forall G, f' (mirror G) = f G) ->
  sum f' (mirror_forest Gs) = sum f Gs.
Proof.
  intros weight. change (sum f' (orient_inputs Mirror (map mirror Gs)) = sum f Gs).
  rewrite PastingDualityGenerators.orient_sum. unfold sum.
  induction Gs; cbn [map fold_right]; [reflexivity|now rewrite weight, IHGs].
Qed.

Local Lemma mirror_leaves G : leaves (mirror G) = leaves G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  change (sum leaves (orient_inputs Mirror (map mirror Gs)) = sum leaves Gs).
  rewrite PastingDualityGenerators.orient_sum. unfold sum.
  induction IH as [|G Gs head _ tail]; cbn [map fold_right]; [reflexivity|now rewrite head, tail].
Qed.

Local Lemma mirror_leaf_sum Gs : sum leaves (mirror_forest Gs) = sum leaves Gs.
Proof. apply mirror_sum, mirror_leaves. Qed.

Local Lemma mirror_degree_sum D Gs :
  sum (degree (reflected D)) (mirror_forest Gs) = sum (degree D) Gs.
Proof. apply mirror_sum, orient_degree. Qed.

Local Lemma mirror_prefix f f' Gs h :
  (forall G, f' (mirror G) = f G) ->
  sum f' (firstn (length Gs - h) (mirror_forest Gs)) = sum f (skipn h Gs).
Proof.
  intros weight. unfold mirror_forest. rewrite firstn_rev, length_map.
  replace (length Gs - (length Gs - h)) with (Nat.min h (length Gs)) by lia.
  rewrite skipn_map.
  change (sum f' (mirror_forest (skipn (Nat.min h (length Gs)) Gs)) = sum f (skipn h Gs)).
  rewrite (mirror_sum f f') by exact weight.
  destruct (Nat.le_gt_cases h (length Gs)) as [bound|bound]; [now rewrite Nat.min_l|].
  rewrite Nat.min_r by lia. now rewrite skipn_all, skipn_all2 by lia.
Qed.

Local Lemma mirror_positive_gap A :
  levels A <> 0 ->
  gap_of (view (orient_declaration Mirror A)) = declaration_arity A - gap_of (view A).
Proof.
  destruct A as [|xs y|k g A x y]; [contradiction|contradiction|].
  rewrite PastingDuality.declaration_arity_cell. cbn [orient_declaration view gap_of].
  destruct A; cbn [levels exchange_faces orient_gap]; try destruct (Nat.odd _); reflexivity.
Qed.

Local Lemma pieces_width D names Gs ins roots :
  pieces D names Gs ins roots -> length Gs = length roots.
Proof. induction 1; cbn [length]; congruence. Qed.

Local Lemma node_arity D c Gs names ins roots Z :
  base_of (view (D c)) = Some (map var roots, Z) ->
  pieces D names Gs ins roots ->
  declaration_arity (D c) = length Gs.
Proof.
  intros base typed. unfold declaration_arity, inputs. rewrite base. cbn [fst].
  rewrite length_map. symmetry. eapply pieces_width; exact typed.
Qed.

Local Lemma mirror_forest_stands D Gs g size :
  Forall (fun G => forall o,
    o + leaves G <= size ->
    stands D g o G ->
    stands (reflected D) (size - g) (size - (o + leaves G)) (mirror G)) Gs ->
  forall o,
  o + sum leaves Gs <= size ->
  forest_stands D g o Gs ->
  forest_stands (reflected D) (size - g)
    (size - (o + sum leaves Gs)) (mirror_forest Gs).
Proof.
  induction 1 as [|G Gs head _ tail]; intros o bound fitted; [exact I|].
  destruct fitted as [fits_head fits_tail].
  change (o + (leaves G + sum leaves Gs) <= size) in bound.
  change (forest_stands (reflected D) (size - g)
    (size - (o + (leaves G + sum leaves Gs))) (mirror_forest Gs ++ [mirror G])).
  apply forest_stands_app. split.
  - replace (o + (leaves G + sum leaves Gs)) with (o + leaves G + sum leaves Gs) by lia.
    apply tail; [lia|exact fits_tail].
  - rewrite mirror_leaf_sum.
    replace (size - (o + (leaves G + sum leaves Gs)) + sum leaves Gs)
      with (size - (o + leaves G)) by lia.
    split; [apply head; [lia|exact fits_head]|exact I].
Qed.

Theorem mirror_stands D names G ins Z g size o :
  piece D names G ins Z ->
  o + leaves G <= size ->
  stands D g o G ->
  stands (reflected D) (size - g) (size - (o + leaves G)) (mirror G).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in ins, Z, o |- *;
    intros typed bounded fits; [exact I|].
  inversion typed as [|? roots ? ? ? _ _ base _ children]; subst.
  pose proof (node_arity _ _ _ _ _ _ _ base children) as width.
  pose proof (PastingDualityGenerators.pieces_members _ _ _ _ _ children) as members.
  apply node_stands in fits as [local children_fit].
  change (o + sum leaves Gs <= size) in bounded.
  change (stands (reflected D) (size - g) (size - (o + sum leaves Gs))
    (GN c (mirror_forest Gs))).
  apply node_stands. split.
  - change (reflected D c) with (orient_declaration Mirror (D c)).
    rewrite PastingDualityGenerators.orient_declaration_levels.
    destruct local as [empty|location]; [now left|].
    destruct (Nat.eq_dec (levels (D c)) 0) as [empty|positive]; [now left|right].
    rewrite mirror_positive_gap by exact positive. rewrite width.
    rewrite (mirror_prefix leaves leaves) by apply mirror_leaves.
    pose proof (sum_app leaves
      (firstn (gap_of (view (D c))) Gs) (skipn (gap_of (view (D c))) Gs)) as total.
    rewrite firstn_skipn in total. lia.
  - apply mirror_forest_stands; [|exact bounded|exact children_fit].
    apply Forall_forall. rewrite Forall_forall in IH, members. intros H inside offset bound fit.
    destruct (members H inside) as [source [target child]].
    exact (IH H inside _ _ _ child bound fit).
Qed.

Local Definition reverse_slot {A} (slot : list A * A * list A) :=
  let '(pre, G, post) := slot in (rev post, G, rev pre).

Local Lemma list_slots_reverse {A} (Gs : list A) :
  list_slots (rev Gs) = rev (map reverse_slot (list_slots Gs)).
Proof.
  induction Gs as [|G Gs IH]; [reflexivity|].
  cbn [rev]. rewrite list_slots_app, IH. cbn [list_slots map].
  rewrite map_rev, !map_map. cbn [rev reverse_slot]. rewrite app_nil_r. f_equal. f_equal.
  apply map_ext. intros [[pre current] post]. reflexivity.
Qed.

Local Definition mirror_slot (slot : list gcell * gcell * list gcell) :=
  let '(pre, G, post) := slot in (mirror_forest post, mirror G, mirror_forest pre).

Local Lemma list_slots_mirror Gs :
  list_slots (mirror_forest Gs) = rev (map mirror_slot (list_slots Gs)).
Proof.
  unfold mirror_forest at 1. rewrite list_slots_reverse, list_slots_map, map_map.
  f_equal. apply map_ext. now intros [[pre current] post].
Qed.

Local Lemma mirror_node c pre G post :
  mirror (GN c (pre ++ G :: post)) =
  GN c (mirror_forest post ++ mirror G :: mirror_forest pre).
Proof.
  change (GN c (mirror_forest (pre ++ G :: post)) =
    GN c (mirror_forest post ++ mirror G :: mirror_forest pre)).
  rewrite mirror_forest_app. unfold mirror_forest. cbn [map rev].
  now rewrite <- app_assoc.
Qed.

(* When the tensor word reverses, the two prefixes are complementary
   to the chosen factor. The local flip at even degree then gives the
   flip at even total degree, independent of the chosen factor. *)
Local Lemma mirror_prefix_sign before after factor n :
  before + after + factor = n ->
  xorb (Nat.even factor) (Nat.odd after) = xorb (Nat.odd before) (Nat.even n).
Proof.
  intros <-. rewrite <- !Nat.negb_odd, !Nat.odd_add.
  now destruct (Nat.odd before), (Nat.odd after), (Nat.odd factor).
Qed.

Local Lemma mirror_child_prefix D c pre G post :
  declaration_arity (D c) = length (pre ++ G :: post) ->
  child_prefix_degree D c pre +
  child_prefix_degree (reflected D) c (mirror_forest post) + degree D G =
  degree D (GN c (pre ++ G :: post)).
Proof.
  intros width.
  unfold child_prefix_degree.
  rewrite mirror_degree_sum. unfold mirror_forest at 1. rewrite length_rev, length_map.
  change (levels (reflected D c)) with (levels (orient_declaration Mirror (D c))).
  rewrite PastingDualityGenerators.orient_declaration_levels.
  change (degree D (GN c (pre ++ G :: post))) with
    (levels (D c) + sum (degree D) (pre ++ G :: post)).
  rewrite sum_app.
  change (sum (degree D) (G :: post)) with (degree D G + sum (degree D) post).
  destruct (Nat.eq_dec (levels (D c)) 0) as [zero|positive].
  - rewrite zero. destruct (_ <? _), (_ <? _); lia.
  - change (reflected D c) with (orient_declaration Mirror (D c)).
    rewrite mirror_positive_gap by exact positive.
    rewrite width, length_app. cbn [length].
    destruct (length pre <? gap_of (view (D c))) eqn:order.
    + apply Nat.ltb_lt in order.
      assert (reverse_order : (length post <? length pre + S (length post) - gap_of (view (D c))) = false)
        by (apply Nat.ltb_ge; lia).
      rewrite reverse_order. lia.
    + apply Nat.ltb_ge in order.
      assert (reverse_order : (length post <? length pre + S (length post) - gap_of (view (D c))) = true)
        by (apply Nat.ltb_lt; lia).
      rewrite reverse_order. lia.
Qed.

Local Lemma mirror_embedded_boundary D c pre G post :
  declaration_arity (D c) = length (pre ++ G :: post) ->
  Permutation (boundary (reflected D) (mirror G))
    (shift_faces (Nat.even (degree D G)) mirror (boundary D G)) ->
  Permutation (embedded_boundary (reflected D) c (mirror_slot (pre,G,post)))
    (shift_faces (Nat.even (degree D (GN c (pre ++ G :: post)))) mirror
      (embedded_boundary D c (pre,G,post))).
Proof.
  intros width child. cbn [mirror_slot]. rewrite !child_faces_shift.
  transitivity (shift_faces
    (Nat.odd (child_prefix_degree (reflected D) c (mirror_forest post)))
    (fun H => GN c (mirror_forest post ++ H :: mirror_forest pre))
    (shift_faces (Nat.even (degree D G)) mirror (boundary D G))).
  { apply Permutation_map. exact child. }
  rewrite !shift_faces_compose.
  rewrite (mirror_prefix_sign _ _ _ _ (mirror_child_prefix D c pre G post width)).
  apply Permutation_refl'. unfold shift_faces. apply map_ext. intros [sign H].
  now rewrite mirror_node.
Qed.

Local Definition shift_name_sign b (p : bool * nat) := (xorb (fst p) b, snd p).

Local Lemma mirror_name_boundary D c :
  all_to (D c) ->
  Permutation (name_boundary (reflected D) c)
    (map (shift_name_sign (Nat.even (levels (D c)))) (name_boundary D c)).
Proof.
  unfold name_boundary, orient_lookup. destruct (D c) as [|Xs Z|k g A x y];
    intros directed; [contradiction|reflexivity|].
  assert (based : A <> star) by (intros ->; destruct directed; contradiction).
  rewrite PastingDuality.orient_declaration_cell by exact based.
  cbn [levels Nat.even_succ exchange_faces].
  rewrite Nat.even_succ.
  destruct (Nat.odd (levels A)); destruct x, y;
    try reflexivity; apply perm_swap.
Qed.

Local Lemma mirror_local_boundary D c Gs :
  all_to (D c) ->
  declaration_arity (D c) = length Gs ->
  Permutation (local_boundary (reflected D) c (mirror_forest Gs))
    (shift_faces (Nat.even (degree D (GN c Gs))) mirror (local_boundary D c Gs)).
Proof.
  intros directed width.
  unfold local_boundary. etransitivity.
  { apply Permutation_map, mirror_name_boundary. exact directed. }
  rewrite !map_map. unfold shift_faces. rewrite map_map.
  destruct (Nat.eq_dec (levels (D c)) 0) as [zero|positive].
  - destruct (D c) eqn:decl; cbn [all_to levels] in *; try contradiction; try discriminate.
    unfold name_boundary. now rewrite decl.
  - change (reflected D c) with (orient_declaration Mirror (D c)).
    rewrite mirror_positive_gap by exact positive. rewrite width.
    rewrite (mirror_prefix (degree D) (degree (reflected D))) by apply orient_degree.
    assert (degrees :
      sum (degree D) (firstn (gap_of (view (D c))) Gs) +
      sum (degree D) (skipn (gap_of (view (D c))) Gs) + levels (D c) =
      degree D (GN c Gs)).
    { rewrite <- sum_app, firstn_skipn. change (sum (degree D) Gs + levels (D c) =
        levels (D c) + sum (degree D) Gs). lia. }
    apply Permutation_refl'. apply map_ext. intros [sign name]; cbn [shift_name_sign fst snd].
    change (mirror (GN name Gs)) with (GN name (mirror_forest Gs)).
    f_equal.
    rewrite xorb_assoc, (mirror_prefix_sign _ _ _ _ degrees), <- xorb_assoc.
    reflexivity.
Qed.

Theorem mirror_boundary D names G ins Z :
  piece D names G ins Z ->
  Permutation (boundary (reflected D) (mirror G))
    (shift_faces (Nat.even (degree D G)) mirror (boundary D G)).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in ins, Z |- *;
    intros typed; [reflexivity|].
  inversion typed as [|? roots ? ? ? _ _ base directed children]; subst.
  pose proof (node_arity _ _ _ _ _ _ _ base children) as width.
  pose proof (PastingDualityGenerators.pieces_members _ _ _ _ _ children) as members.
  change (mirror (GN c Gs)) with (GN c (mirror_forest Gs)).
  rewrite !boundary_node_slots. unfold shift_faces at 1. rewrite map_app.
  apply Permutation_app; [now apply mirror_local_boundary|].
  rewrite list_slots_mirror.
  etransitivity.
  { apply Permutation_flat_map. symmetry. apply Permutation_rev. }
  rewrite flat_map_mapped, (flat_map_concat_map (embedded_boundary D c)),
    concat_map, map_map, <- flat_map_concat_map.
  apply CoherenceDomain.flat_map_permutation_on. intros [[pre G] post] slot.
  apply list_slot_shape in slot. subst Gs.
  apply mirror_embedded_boundary; [exact width|].
  assert (inside : In G (pre ++ G :: post)) by (apply in_or_app; right; now left).
  rewrite Forall_forall in members, IH.
  destruct (members G inside) as [source [target child]].
  exact (IH G inside _ _ child).
Qed.

Local Lemma filter_mirror_boundary b flip faces :
  map snd (filter (fun p => eqb (fst p) b) (shift_faces flip mirror faces)) =
  map mirror (map snd (filter (fun p => eqb (fst p) (xorb b flip)) faces)).
Proof.
  induction faces as [|[sign G] faces IH]; [reflexivity|].
  unfold shift_faces in IH.
  destruct b, flip, sign; cbn [shift_faces map filter fst snd eqb xorb] in *;
    now rewrite IH.
Qed.

Local Lemma mirror_part D names ins Z n z b :
  Forall (fun G => piece D names G ins Z /\ degree D G = n) z ->
  Permutation (part (reflected D) b (map mirror z))
    (map mirror (part D (xorb b (Nat.even n)) z)).
Proof.
  intros pieces. induction pieces as [|G Gs [shape dimension] _ IH]; [reflexivity|].
  unfold part in *. cbn [map flat_map]. rewrite map_app.
  apply Permutation_app; [|exact IH].
  rewrite <- filter_mirror_boundary. apply Permutation_map, permutation_filter.
  rewrite <- dimension. exact (mirror_boundary D _ _ _ _ shape).
Qed.

Theorem mirror_cell D names g ins Z n a b z :
  is_cell D names g ins Z n a b z ->
  is_cell (reflected D) names (length ins - g) (rev ins) Z n
    (map mirror (if Nat.even n then b else a)) (map mirror (if Nat.even n then a else b))
    (map mirror z).
Proof.
  intros (inputs & output & pieces & boundary_equation).
  split; [now apply Forall_rev|]. split; [exact output|]. split.
  - apply Forall_map, Forall_forall. rewrite Forall_forall in pieces. intros G present.
    destruct (pieces G present) as [shape [dimension gap]].
    split; [exact (orient_piece Mirror _ _ _ _ _ shape)|].
    split; [now rewrite orient_degree|].
    pose proof (Logic.proj1 (generator_input_length D names) _ _ _ shape) as width.
    pose proof (mirror_stands D names G ins Z g (length ins) 0 shape ltac:(cbn; lia) gap) as reflected_gap.
    now rewrite Nat.add_0_l, width, Nat.sub_diag in reflected_gap.
  - assert (shapes : Forall (fun G => piece D names G ins Z /\ degree D G = n) z).
    { eapply Forall_impl; [|exact pieces]. now intros G [shape [dimension _]]. }
    pose proof (mirror_part D names ins Z n z false shapes) as negative.
    pose proof (mirror_part D names ins Z n z true shapes) as positive.
    destruct (Nat.even n); cbn [xorb] in *.
    + transitivity (map mirror (part D true z) ++ map mirror b).
      * now apply Permutation_app_tail.
      * transitivity (map mirror (part D false z) ++ map mirror a).
        -- rewrite <- !map_app. apply Permutation_map. now symmetry.
        -- symmetry. now apply Permutation_app_tail.
    + transitivity (map mirror (part D false z) ++ map mirror a).
      * now apply Permutation_app_tail.
      * transitivity (map mirror (part D true z) ++ map mirror b).
        -- rewrite <- !map_app. now apply Permutation_map.
        -- symmetry. now apply Permutation_app_tail.
Qed.
