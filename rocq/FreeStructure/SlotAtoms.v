From Stdlib Require Import Arith.PeanoNat Lists.List Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms TensorAtoms
  TensorTables TensorComposition BasisTransport GlobeComplex PlanarPieces PlanarComplexOrder SlotGeometry SlotPadding SlotLabels.

Lemma injective_basis_map_atom K L (f : dc_basis K -> dc_basis L) b x :
  basis_map K L f -> (forall a b, f a = f b -> a = b) ->
  basis_atom K b x -> basis_atom L (f b) (map_table K L f x).
Proof.
  intros morphism injective [valid top disjoint]. constructor.
  - rewrite (basis_map_degree _ _ _ morphism). now apply map_table_cell.
  - intro s. unfold map_table. now rewrite (basis_map_degree _ _ _ morphism), top.
  - intros i low a neg pos.
    rewrite (basis_map_degree _ _ _ morphism) in low.
    apply in_map_iff in neg as (c & <- & neg).
    apply in_map_iff in pos as (d & same & pos).
    apply injective in same. subst d. exact (disjoint i low c neg pos).
Qed.

Lemma slot_tensor_atom left right output (layout : padding (left ++ right) output)
    (injective : forall a b, slot_layout_basis left right output layout a =
                             slot_layout_basis left right output layout b -> a = b)
    a b x y (xa : basis_atom (tensor_product left) a x)
            (ya : basis_atom (tensor_product right) b y) :
  basis_atom (tensor_product output) (slot_layout_basis left right output layout (a,b))
    (proj1_sig (slot_tensor_cells left right output layout
       (dc_degree a) (dc_degree b)
       (exist _ x (atom_cell _ _ _ xa)) (exist _ y (atom_cell _ _ _ ya)))).
Proof.
  apply injective_basis_map_atom.
  - apply slot_layout_basis_map.
  - exact injective.
  - now apply tensor_basis_atom.
Qed.

Theorem slot_tensor_recovers_atom left right output (layout : padding (left ++ right) output)
    (decide : forall a b : dc_basis (tensor_product output), {a = b} + {a <> b})
    (injective : forall a b, slot_layout_basis left right output layout a =
                             slot_layout_basis left right output layout b -> a = b)
    a b x y (xa : basis_atom (tensor_product left) a x)
            (ya : basis_atom (tensor_product right) b y) c z :
  slot_layout_basis left right output layout (a,b) = c ->
  basis_atom (tensor_product output) c z ->
  table_eq (tensor_product output)
    (proj1_sig (slot_tensor_cells left right output layout
       (dc_degree a) (dc_degree b)
       (exist _ x (atom_cell _ _ _ xa)) (exist _ y (atom_cell _ _ _ ya)))) z.
Proof.
  intros <- atom. eapply basis_atom_unique; [exact decide| |exact atom].
  now apply slot_tensor_atom.
Qed.

Local Lemma append_basis_inj ks ls : forall a b,
  append_basis ks ls a = append_basis ks ls b -> a = b.
Proof.
  induction ks as [|K ks IH].
  - intros [[] a] [[] b] same. exact (f_equal (fun z => (tt,z)) same).
  - intros [[a x] y] [[b x'] y'] same.
    change ((a, append_basis ks ls (x,y)) = (b, append_basis ks ls (x',y'))) in same.
    injection same as head tail. apply IH in tail. now injection tail as -> ->; subst b.
Qed.

Local Fixpoint slot_globe_dec (P Q : globe) {struct P} : {P = Q} + {P <> Q}.
Proof.
  destruct P as [x ps], Q as [y qs].
  destruct (Nat.eq_dec x y) as [->|different]; [|right; congruence].
  assert (lists : {ps = qs} + {ps <> qs}).
  { revert qs. induction ps as [|[p a] ps IH]; intros [|[q b] qs]; try (left; reflexivity);
      try (right; discriminate).
    destruct (slot_globe_dec p q) as [->|different]; [|right; congruence].
    destruct (Nat.eq_dec a b) as [->|different]; [|right; congruence].
    destruct (IH qs) as [->|different]; [left; reflexivity|right; congruence]. }
  destruct lists as [->|different]; [left; reflexivity|right; congruence].
Defined.

Local Lemma stable_vertex_basis_inj D V W typed typed' same : forall a b,
  proj1_sig (stable_vertex_basis D V W typed typed' same) a =
  proj1_sig (stable_vertex_basis D V W typed typed' same) b -> a = b.
Proof.
  destruct V as [X|P g Y Ts], W as [X'|Q h Z Us]; try contradiction.
  cbn [local_vertex_globe] in same. injection same as same_globe.
  subst Q. intros a b H.
  assert (same = eq_refl) by (apply UIP_dec; decide equality; apply slot_globe_dec).
  subst same. exact H.
Qed.

Local Lemma vertex_slot_padding_inj D labels from into (layout : vertex_slot_layout from into) :
  forall typed typed' zeroes a b,
  pad_basis _ _ (vertex_slot_padding D labels from into layout typed typed' zeroes) a =
  pad_basis _ _ (vertex_slot_padding D labels from into layout typed typed' zeroes) b -> a = b.
Proof.
  induction layout as [|V W from into stable tail IH|W from into tail IH].
  - intros typed typed' zeroes [] []; reflexivity.
  - intros typed typed' zeroes [a ar] [b br] H.
    cbn [vertex_slot_padding pad_basis fst snd] in H.
    injection H as head tail_eq. apply stable_vertex_basis_inj in head.
    apply IH in tail_eq. now subst.
  - intros typed typed' zeroes a b H. apply (IH typed (Forall_inv_tail typed') (Forall_inv_tail zeroes)).
    exact (f_equal snd H).
Qed.

Local Lemma vertex_relabel_inj D vs : forall t u a b,
  pad_basis _ _ (vertex_complexes_relabel D vs t u) a =
  pad_basis _ _ (vertex_complexes_relabel D vs t u) b -> a = b.
Proof.
  induction vs as [|V vs IH].
  - intros t u [] []; reflexivity.
  - intros t u [a ar] [b br] H. cbn [vertex_complexes_relabel pad_basis fst snd] in H.
    injection H as head tail. apply stable_vertex_basis_inj in head. apply IH in tail. now subst.
Qed.

Local Lemma vertex_concat_inj D left right : forall tl tr tu a b,
  pad_basis _ _ (vertex_complexes_concat D left right tl tr tu) a =
  pad_basis _ _ (vertex_complexes_concat D left right tl tr tu) b -> a = b.
Proof.
  induction left as [|V left IH].
  - intros tl tr tu a b H. now apply vertex_relabel_inj in H.
  - intros tl tr tu [a ar] [b br] H. cbn [vertex_complexes_concat pad_basis fst snd] in H.
    injection H as head tail. apply stable_vertex_basis_inj in head. apply IH in tail. now subst.
Qed.

Definition vertex_slot_basis D labels left right output tl tr tu layout zeroes :=
  let both := proj2 (Forall_app _ _ _) (conj tl tr) in
  let concat := vertex_complexes_concat D left right tl tr both in
  let route := vertex_slot_padding D labels _ output layout both tu zeroes in
  fun a => pad_basis _ _ route (slot_layout_basis _ _ _ concat a).

Theorem vertex_slot_tensor_atom D labels left right output tl tr tu layout zeroes
    a b x y (xa : basis_atom (tensor_product (vertex_complexes D left tl)) a x)
            (ya : basis_atom (tensor_product (vertex_complexes D right tr)) b y) :
  basis_atom (tensor_product (vertex_complexes D output tu))
    (vertex_slot_basis D labels left right output tl tr tu layout zeroes (a,b))
    (proj1_sig (vertex_slot_tensor D labels left right output tl tr tu layout zeroes
       (dc_degree a) (dc_degree b)
       (exist _ x (atom_cell _ _ _ xa)) (exist _ y (atom_cell _ _ _ ya)))).
Proof.
  unfold vertex_slot_tensor, vertex_slot_nu.
  eapply (injective_basis_map_atom _ _
    (proj1_sig (vertex_slot_map D labels left right output tl tr tu layout zeroes))).
  - exact (proj2_sig (vertex_slot_map D labels left right output tl tr tu layout zeroes)).
  - intros p q same. apply append_basis_inj. eapply vertex_concat_inj.
    eapply vertex_slot_padding_inj. exact same.
  - now apply tensor_basis_atom.
Qed.

Local Lemma vertex_coordinate_name_inj D V typed
    (x y : dc_basis (vertex_complex D V typed)) :
  vertex_basis_name D V typed x = vertex_basis_name D V typed y -> x = y.
Proof.
  destruct V; [contradiction|]. apply basis_name_injective.
Qed.

Theorem fixed_basis_names_inj D vs typed (x y : fixed_basis (vertex_complexes D vs typed)) :
  fixed_basis_names D vs typed x = fixed_basis_names D vs typed y -> x = y.
Proof.
  revert typed x y.
  induction vs as [|V vs IH]; intros typed.
  - intros [] []; reflexivity.
  - intros [[a da] x] [[b db] y] same.
    cbn [fixed_basis_names fst snd proj1_sig] in same.
    injection same as head tail.
    apply vertex_coordinate_name_inj in head. subst b.
    assert (da = db) by (apply UIP_dec; exact Nat.eq_dec).
    subst db. apply IH in tail. now subst y.
Qed.

Theorem fixed_basis_labels_roundtrip D vs typed labels selected
    (fixed : fixed_basis (vertex_complexes D vs typed)) :
  map (fun V => labels (root V)) vs = fixed_basis_names D vs typed fixed ->
  fixed_basis_from_labels D vs typed labels selected = fixed.
Proof.
  intros reads. apply fixed_basis_names_inj.
  rewrite <- reads. clear reads fixed.
  revert typed selected. induction vs as [|V vs IH]; intros typed selected; [reflexivity|].
  cbn [fixed_basis_names fixed_basis_from_labels map fst snd proj1_sig].
  rewrite IH. destruct V; [pose proof (Forall_inv typed); contradiction|].
  destruct (Forall_inv selected). reflexivity.
Qed.

Section PluggedAtoms.
Context (D : look) (insert old new : tree)
  (ityped : planar D insert) (otyped : planar D old) (ntyped : planar D new)
  (ig og ng : nat) (ib : (ig <= length (tree_inputs insert))%nat)
  (ob : (og <= length (tree_inputs old))%nat) (nb : (ng <= length (tree_inputs new))%nat)
  (plug : slot_plug insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new))
  (layout : vertex_slot_layout (gap_factors old og ++ gap_factors insert ig) (gap_factors new ng)).
Context a b x y
  (xa : basis_atom (piece_complex D old otyped og) a x)
  (ya : basis_atom (piece_complex D insert ityped ig) b y)
  (outer_fixed : piece_components D old otyped og)
  (inner_fixed : piece_components D insert ityped ig).
Local Definition outer_atom : piece_cells D old otyped og ob (dc_degree a) :=
  (outer_fixed, exist _ x (atom_cell _ _ _ xa)).
Local Definition inner_atom : piece_cells D insert ityped ig ib (dc_degree b) :=
  (inner_fixed, exist _ y (atom_cell _ _ _ ya)).
Local Definition output_atom := plug_piece_by_vertex_layout D insert old new ityped otyped ntyped
  ig og ng ib ob nb _ _ outer_atom inner_atom plug outer_distinct inner_distinct distinct layout.
Local Definition output_labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
  true true _ _ outer_atom inner_atom plug outer_distinct inner_distinct distinct.
Local Definition output_choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig output_labels).
Local Definition output_basis := vertex_slot_basis D (proj1_sig output_labels) _ _ _
  (gap_factors_typed D old og otyped) (gap_factors_typed D insert ig ityped)
  (gap_factors_typed D new ng ntyped) layout (proj1 output_choices) (a,b).

Theorem vertex_layout_recovers_piece_atom c z target_fixed :
  output_basis = c ->
  basis_atom (piece_complex D new ntyped ng) c z ->
  map (fun V => proj1_sig output_labels (root V)) (gap_fixed new ng) =
    fixed_basis_names D _ (gap_fixed_typed D new ng ntyped) target_fixed ->
  fst output_atom = target_fixed /\ table_eq (piece_complex D new ntyped ng)
    (proj1_sig (snd output_atom)) z.
Proof.
  intros <- valid fixed_names. split.
  - unfold output_atom, plug_piece_by_vertex_layout, piece_component_from_labels.
    now apply fixed_basis_labels_roundtrip.
  - apply (basis_atom_unique _ (piece_basis_eq_dec D new ntyped ng) output_basis).
    + unfold output_atom, output_basis, output_choices, output_labels, plug_piece_by_vertex_layout.
      apply vertex_slot_tensor_atom.
    + exact valid.
Qed.

End PluggedAtoms.

(* With no shaped vertices a single edge contributes the tensor unit and
   has no independent choices in its fixed tuple. *)
Definition edge_piece_unit D X (typed : planar D (Edge X)) g bound :
  piece_cells D (Edge X) typed g bound O :=
  (tt, nu_tensor_unit).

Theorem edge_piece_atom_unique D X (typed : planar D (Edge X)) g bound b x
    (atom : basis_atom (piece_complex D (Edge X) typed g) b x)
    (fixed : piece_components D (Edge X) typed g) :
  fst (edge_piece_unit D X typed g bound) = fixed /\
  table_eq (piece_complex D (Edge X) typed g)
    (proj1_sig (snd (edge_piece_unit D X typed g bound))) x.
Proof.
  destruct b, fixed. split; [reflexivity|].
  exact (basis_atom_unique _ (piece_basis_eq_dec D (Edge X) typed g) tt _ _
    (point_basis_atom tt) atom).
Qed.

Theorem edge_piece_atom_is_point D X (typed : planar D (Edge X)) g bound b x
    (atom : basis_atom (piece_complex D (Edge X) typed g) b x)
    (fixed : piece_components D (Edge X) typed g) :
  dc_degree b = 0 /\
  fst (edge_piece_unit D X typed g bound) = fixed /\
  table_eq (piece_complex D (Edge X) typed g)
    (proj1_sig (snd (edge_piece_unit D X typed g bound))) x.
Proof.
  split; [now destruct b|].
  exact (edge_piece_atom_unique D X typed g bound b x atom fixed).
Qed.

Local Lemma stable_vertex_basis_surj D V W typed typed' same : forall b,
  exists a, proj1_sig (stable_vertex_basis D V W typed typed' same) a = b.
Proof.
  destruct V as [X|P g Y Ts], W as [X'|Q h Z Us]; try contradiction.
  cbn [local_vertex_globe] in same. injection same as same_globe.
  subst Q. assert (same = eq_refl) by (apply UIP_dec; decide equality; apply slot_globe_dec).
  subst same. intro b. now exists b.
Qed.

(* A target coordinate has a preimage exactly when its padded slots carry
   the prescribed zero coordinates. This predicate ignores retained slots. *)
Fixpoint padding_agrees ks ls (layout : padding ks ls) :
  dc_basis (tensor_product ls) -> Prop :=
  match layout with
  | padding_done => fun _ => True
  | padding_keep _ _ _ tail => fun b => padding_agrees _ _ tail (snd b)
  | padding_relabel _ _ _ _ _ _ tail => fun b => padding_agrees _ _ tail (snd b)
  | padding_fixed _ _ _ a _ _ tail => fun b =>
      fst b = a /\ padding_agrees _ _ tail (snd b)
  end.

Theorem vertex_slot_padding_preimage D labels from into (layout : vertex_slot_layout from into) :
  forall typed typed' zeroes b,
  padding_agrees _ _ (vertex_slot_padding D labels from into layout typed typed' zeroes) b ->
  exists a, pad_basis _ _ (vertex_slot_padding D labels from into layout typed typed' zeroes) a = b.
Proof.
  induction layout as [|V W from into stable tail IH|W from into tail IH].
  - intros typed typed' zeroes [] _. now exists tt.
  - intros typed typed' zeroes [b bs] agrees.
    destruct (stable_vertex_basis_surj D V W (Forall_inv typed) (Forall_inv typed') stable b)
      as (a & head).
    destruct (IH _ _ _ bs agrees) as (rest & equal).
    exists (a, rest). cbn [vertex_slot_padding pad_basis fst snd]. now rewrite head, equal.
  - intros typed typed' zeroes [b bs] [fixed agrees].
    destruct (IH _ _ _ bs agrees) as (rest & equal).
    cbn [fst snd] in fixed, agrees. exists rest. cbn [vertex_slot_padding pad_basis fst snd]. now rewrite fixed, equal.
Qed.

Local Lemma append_basis_surj ks ls : forall b,
  exists a, append_basis ks ls a = b.
Proof.
  induction ks as [|K ks IH].
  - intro b. now exists (tt,b).
  - intros [b bs]. destruct (IH bs) as ([a c] & same).
    exists ((b,a),c). cbn [append_basis fst snd]. exact (f_equal (fun t => (b,t)) same).
Qed.

Local Lemma vertex_relabel_surj D vs : forall t u b,
  exists a, pad_basis _ _ (vertex_complexes_relabel D vs t u) a = b.
Proof.
  induction vs as [|V vs IH].
  - intros t u []. now exists tt.
  - intros t u [b bs].
    destruct (stable_vertex_basis_surj D V V (Forall_inv t) (Forall_inv u) eq_refl b) as (a & head).
    destruct (IH (Forall_inv_tail t) (Forall_inv_tail u) bs) as (rest & tail).
    exists (a,rest). cbn [vertex_complexes_relabel pad_basis fst snd]. now rewrite head, tail.
Qed.

Local Lemma vertex_concat_surj D left right : forall tl tr tu b,
  exists a, pad_basis _ _ (vertex_complexes_concat D left right tl tr tu) a = b.
Proof.
  induction left as [|V left IH].
  - intros tl tr tu b. apply vertex_relabel_surj.
  - intros tl tr tu [b bs].
    destruct (stable_vertex_basis_surj D V V (Forall_inv tl) (Forall_inv tu) eq_refl b) as (a & head).
    destruct (IH (Forall_inv_tail tl) tr (Forall_inv_tail tu) bs) as (rest & tail).
    exists (a,rest). cbn [vertex_complexes_concat pad_basis fst snd]. now rewrite head, tail.
Qed.

Theorem vertex_slot_basis_preimage D labels left right output tl tr tu layout zeroes b :
  let both := proj2 (Forall_app _ _ _) (conj tl tr) in
  padding_agrees _ _
    (vertex_slot_padding D labels (left ++ right) output layout both tu zeroes) b ->
  exists a c, vertex_slot_basis D labels left right output tl tr tu layout zeroes (a,c) = b.
Proof.
  intros both agrees.
  destruct (vertex_slot_padding_preimage D labels _ _ layout _ _ _ b agrees) as (pre & reached).
  destruct (vertex_concat_surj D left right tl tr both pre) as (p & grouped).
  destruct (append_basis_surj (vertex_complexes D left tl) (vertex_complexes D right tr) p)
    as ([a c] & appended).
  exists a, c. unfold vertex_slot_basis, slot_layout_basis. fold both.
  now rewrite appended, grouped.
Qed.

Lemma stable_vertex_basis_name D V W typed typed' same a :
  vertex_basis_name D W typed' (proj1_sig (stable_vertex_basis D V W typed typed' same) a) =
  vertex_basis_name D V typed a.
Proof.
  destruct V as [X|P g Y Ts], W as [X'|Q h Z Us]; try contradiction.
  cbn [local_vertex_globe] in same. injection same as same_globe.
  subst Q. assert (same = eq_refl) by (apply UIP_dec; decide equality; apply slot_globe_dec).
  subst same. reflexivity.
Qed.

Fixpoint layout_aligned_labels from into (layout : vertex_slot_layout from into)
    (read_source read_target : tree -> nat) : Prop :=
  match layout with
  | vertex_slot_empty => True
  | vertex_slot_keep V W _ _ _ tail =>
    read_source V = read_target W /\ layout_aligned_labels _ _ tail read_source read_target
  | vertex_slot_pad _ _ _ tail => layout_aligned_labels _ _ tail read_source read_target
  end.

Fixpoint layout_pad_labels from into (layout : vertex_slot_layout from into)
    (provided desired : tree -> nat) : Prop :=
  match layout with
  | vertex_slot_empty => True
  | vertex_slot_keep _ _ _ _ _ tail => layout_pad_labels _ _ tail provided desired
  | vertex_slot_pad W _ _ tail =>
    provided W = desired W /\ layout_pad_labels _ _ tail provided desired
  end.

Lemma vertex_slot_padding_named D labels from into (layout : vertex_slot_layout from into)
    (source target : tree -> nat) :
  layout_aligned_labels _ _ layout source target ->
  layout_pad_labels _ _ layout (fun V => labels (root V)) target ->
  forall typed typed' zeroes a,
  tensor_basis_names D from typed a = map source from ->
  tensor_basis_names D into typed'
    (pad_basis _ _ (vertex_slot_padding D labels from into layout typed typed' zeroes) a) =
  map target into.
Proof.
  induction layout as [|V W from into stable tail IH|W from into tail IH].
  - intros. reflexivity.
  - intros [head aligned] pads typed typed' zeroes [a ar] listed.
    cbn [vertex_slot_padding pad_basis tensor_basis_names fst snd map] in *.
    injection listed as given rest. f_equal.
    + rewrite stable_vertex_basis_name. congruence.
    + eapply IH; eauto.
  - intros aligned [fixed pads] typed typed' zeroes a listed.
    cbn [vertex_slot_padding pad_basis tensor_basis_names fst snd map].
    f_equal.
    + rewrite <- fixed. destruct W as [X|P g Y Ts].
      * pose proof (Forall_inv typed'). contradiction.
      * destruct (Forall_inv zeroes). reflexivity.
    + eapply IH; eauto.
Qed.

Local Lemma vertex_relabel_names D vs : forall t u a,
  tensor_basis_names D vs u (pad_basis _ _ (vertex_complexes_relabel D vs t u) a) =
  tensor_basis_names D vs t a.
Proof.
  induction vs as [|V vs IH]; intros t u a; [reflexivity|].
  destruct a as [a ar]. cbn [vertex_complexes_relabel pad_basis tensor_basis_names fst snd].
  now rewrite stable_vertex_basis_name, IH.
Qed.

Local Lemma vertex_concat_names D left right : forall tl tr tu a b,
  tensor_basis_names D (left ++ right) tu
    (slot_layout_basis _ _ _ (vertex_complexes_concat D left right tl tr tu) (a,b)) =
  tensor_basis_names D left tl a ++ tensor_basis_names D right tr b.
Proof.
  induction left as [|V left IH]; intros tl tr tu a b.
  - unfold slot_layout_basis. apply vertex_relabel_names.
  - destruct a as [a ar]. unfold slot_layout_basis.
    cbn [app append_basis vertex_complexes_concat pad_basis tensor_basis_names fst snd].
    rewrite stable_vertex_basis_name. f_equal.
    apply (IH (Forall_inv_tail tl) tr (Forall_inv_tail tu) ar b).
Qed.

Theorem vertex_slot_basis_names D labels left right output tl tr tu layout zeroes a b
    (source target : tree -> nat) :
  layout_aligned_labels _ _ layout source target ->
  layout_pad_labels _ _ layout (fun V => labels (root V)) target ->
  tensor_basis_names D left tl a = map source left ->
  tensor_basis_names D right tr b = map source right ->
  tensor_basis_names D output tu
    (vertex_slot_basis D labels left right output tl tr tu layout zeroes (a,b)) =
  map target output.
Proof.
  intros aligned pads left_names right_names. unfold vertex_slot_basis.
  eapply vertex_slot_padding_named; [exact aligned|exact pads|].
  now rewrite vertex_concat_names, left_names, right_names, map_app.
Qed.

Lemma vertex_slot_descriptor_root V W :
  vertex_slot_descriptor V = vertex_slot_descriptor W -> root V = root W.
Proof. destruct V, W; cbn [vertex_slot_descriptor slot_item_of root]; congruence. Qed.

Theorem vertex_slot_layout_block_aligned target source prefix suffix ordered labels :
  layout_aligned_labels _ _ (vertex_slot_layout_block target source prefix suffix ordered)
    (fun V => labels (root V)) (fun V => labels (root V)).
Proof.
  revert source prefix suffix ordered.
  induction target as [|W into IH]; intros source prefix suffix ordered.
  - destruct prefix, source; cbn [map app] in ordered; try discriminate. exact I.
  - destruct prefix as [|item prefix].
    + destruct source as [|V from].
      * cbn [vertex_slot_layout_block layout_aligned_labels]. apply IH.
      * cbn [vertex_slot_layout_block layout_aligned_labels]. split.
        -- f_equal. apply vertex_slot_descriptor_root. cbn [map app] in ordered. congruence.
        -- apply IH.
    + cbn [vertex_slot_layout_block layout_aligned_labels]. apply IH.
Qed.

Theorem vertex_slot_layout_block_pads target source prefix suffix ordered given wanted :
  (forall V, In (vertex_slot_descriptor V) (prefix ++ suffix) -> given V = wanted V) ->
  layout_pad_labels _ _ (vertex_slot_layout_block target source prefix suffix ordered) given wanted.
Proof.
  revert source prefix suffix ordered.
  induction target as [|W into IH]; intros source prefix suffix ordered agrees.
  - destruct prefix, source; cbn [map app] in ordered; try discriminate. exact I.
  - destruct prefix as [|item prefix].
    + destruct source as [|V from].
      * cbn [vertex_slot_layout_block layout_pad_labels]. split.
        -- apply agrees. cbn [app map] in ordered. rewrite <- ordered. now left.
        -- apply IH. intros U occurs. apply agrees.
           cbn [app map] in ordered. rewrite <- ordered. now right.
      * cbn [vertex_slot_layout_block layout_pad_labels]. apply IH. exact agrees.
    + cbn [vertex_slot_layout_block layout_pad_labels]. split.
      * apply agrees. cbn [map app] in ordered. injection ordered as <- _. now left.
      * apply IH. intros U occurs. apply agrees. now right.
Qed.
