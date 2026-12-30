From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces PlanarMaps SlotLabels.
Import ListNotations.

Local Lemma filters_nodup {A B} (f : A -> B) (p q : A -> bool) xs :
  (forall a, p a = true -> q a = false) ->
  NoDup (map f xs) -> NoDup (map f (filter p xs) ++ map f (filter q xs)).
Proof.
  intro exclusive. induction xs as [|a xs IH]; intro unique; [constructor|].
  inversion unique as [|? ? absent rest]; subst.
  assert (fresh : ~ In (f a) (map f (filter p xs) ++ map f (filter q xs))).
  { intros [first|second]%in_app_or; apply absent.
    - apply in_map_iff in first as (b & <- & listed). apply in_map. now apply filter_In in listed as [listed _].
    - apply in_map_iff in second as (b & <- & listed). apply in_map. now apply filter_In in listed as [listed _]. }
  cbn [filter]. destruct (p a) eqn:selected, (q a) eqn:outside; cbn [map app].
  - pose proof (exclusive a selected). congruence.
  - constructor; [exact fresh|now apply IH].
  - eapply Permutation_NoDup.
    + apply Permutation_middle.
    + constructor; [exact fresh|now apply IH].
  - now apply IH.
Qed.

Lemma piece_root_coordinates_nodup T g :
  NoDup (tree_vars T) -> NoDup (map root (gap_fixed T g ++ gap_factors T g)).
Proof.
  intro distinct. unfold gap_fixed, gap_factors.
  rewrite map_app, !map_map.
  apply filters_nodup.
  - intros [i V]. unfold shape_outside_gap, shape_in_gap; cbn [fst snd].
    destruct (has_shape V), (i =? g); cbn; congruence.
  - rewrite <- map_map. unfold gap_vertices. rewrite gap_vertices_exact.
    apply (Permutation_NoDup (Permutation_map root (Permutation_sym (word_vertices_exact T)))).
    destruct (tree_root_remainders T) as [unused order].
    exact (NoDup_app_remove_r _ unused (Permutation_NoDup order distinct)).
Qed.

Local Definition label_lookup (base : nat -> nat) (entries : list (nat * nat)) k :=
  match find (fun pair => k =? fst pair) entries with
  | Some (_, c) => c
  | None => base k
  end.

Local Lemma label_lookup_exact fallback keys values :
  NoDup keys -> length keys = length values ->
  map (label_lookup fallback (combine keys values)) keys = values.
Proof.
  intros unique. revert values.
  induction unique as [|k keys fresh unique IH]; intros [|v values] length_match;
    cbn in length_match; try discriminate; [reflexivity|].
  cbn [combine map]. unfold label_lookup at 1. cbn [find fst]. rewrite Nat.eqb_refl.
  f_equal. transitivity (map (label_lookup fallback (combine keys values)) keys);
    [|apply IH; now injection length_match].
  apply map_ext_in. intros k' listed. unfold label_lookup.
  cbn [find fst]. destruct (k' =? k) eqn:same; [|reflexivity].
  apply Nat.eqb_eq in same. now subst.
Qed.

Definition piece_atom_labels D T typed g
    (a : dc_basis (piece_complex D T typed g))
    (fixed : piece_components D T typed g) :=
  label_lookup (fun k => k)
    (combine (map root (gap_fixed T g ++ gap_factors T g))
      (fixed_basis_names D _ (gap_fixed_typed D T g typed) fixed ++
       piece_basis_names D T typed g a)).

Local Lemma forall2_same_length {A B} (R : A -> B -> Prop) xs ys :
  Forall2 R xs ys -> length xs = length ys.
Proof. induction 1; cbn; congruence. Qed.

Theorem piece_atom_labels_read D T typed g a fixed :
  NoDup (tree_vars T) ->
  map (fun V => piece_atom_labels D T typed g a fixed (root V))
    (gap_fixed T g ++ gap_factors T g) =
    fixed_basis_names D _ (gap_fixed_typed D T g typed) fixed ++ piece_basis_names D T typed g a.
Proof.
  intro distinct. unfold piece_atom_labels. rewrite <- map_map.
  apply label_lookup_exact; [now apply piece_root_coordinates_nodup|].
  rewrite length_map, !length_app.
  pose proof (forall2_same_length _ _ _ (fixed_basis_names_spec D _ _ fixed)) as fixed_length.
  pose proof (forall2_same_length _ _ _ (tensor_basis_names_spec D _ _ a)) as active_length.
  unfold piece_basis_names, piece_complex in *. now rewrite fixed_length, active_length.
Qed.

Theorem piece_atom_labels_read_split D T typed g a fixed :
  NoDup (tree_vars T) ->
  map (fun V => piece_atom_labels D T typed g a fixed (root V)) (gap_fixed T g) =
    fixed_basis_names D _ (gap_fixed_typed D T g typed) fixed /\
  map (fun V => piece_atom_labels D T typed g a fixed (root V)) (gap_factors T g) =
    piece_basis_names D T typed g a.
Proof.
  intro distinct.
  pose proof (piece_atom_labels_read D T typed g a fixed distinct) as read.
  rewrite map_app in read.
  pose proof (forall2_same_length _ _ _ (fixed_basis_names_spec D _ _ fixed)) as count.
  assert (prefix : forall (l r l' r' : list nat), length l = length l' ->
    l ++ r = l' ++ r' -> l = l' /\ r = r').
  { induction l as [|x xs IH]; intros r [|y ys] r' length_match same; try discriminate.
    - split; [reflexivity|exact same].
    - cbn [app] in same. injection same as head tail.
      injection length_match as remaining.
      destruct (IH r ys r' remaining tail) as [same_prefix same_suffix]. now subst. }
  apply prefix with (2 := read). now rewrite length_map.
Qed.

Theorem piece_atom_labels_fixed_zero D T typed g a fixed :
  NoDup (tree_vars T) ->
  Forall (fun V => vertex_zero_at D (piece_atom_labels D T typed g a fixed (root V)) V)
    (gap_fixed T g).
Proof.
  intro distinct. destruct (piece_atom_labels_read_split D T typed g a fixed distinct) as [read _].
  pose proof (fixed_basis_names_spec D _ _ fixed) as chosen.
  rewrite <- read in chosen.
  assert (pairs : forall vs,
    Forall2 (vertex_zero_at D) (map (fun V => piece_atom_labels D T typed g a fixed (root V)) vs) vs ->
    Forall (fun V => vertex_zero_at D (piece_atom_labels D T typed g a fixed (root V)) V) vs).
  { induction vs as [|V vs IH]; intro good; [constructor|].
    inversion good. constructor; [assumption|now apply IH]. }
  now apply pairs.
Qed.

Definition named_vertex_coordinate D V (typed : vertex_globular D V) label :
  In label (vertex_variables V) -> dc_basis (vertex_complex D V typed).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  intro occurs. apply name_present_spec in occurs. exact (exist _ label occurs).
Defined.

Lemma named_vertex_coordinate_name D V typed label occurs :
  vertex_basis_name D V typed (named_vertex_coordinate D V typed label occurs) = label.
Proof. destruct V; [contradiction|reflexivity]. Qed.

Fixpoint tensor_coordinates_from_labels D vs typed labels
    (chosen : Forall (fun V => In (labels (root V)) (vertex_variables V)) vs) :
    dc_basis (tensor_product (vertex_complexes D vs typed)).
Proof.
  destruct vs as [|V rest].
  - exact tt.
  - exact (named_vertex_coordinate D V (Forall_inv typed) _ (Forall_inv chosen),
      tensor_coordinates_from_labels D rest (Forall_inv_tail typed) labels (Forall_inv_tail chosen)).
Defined.

Lemma tensor_coordinates_from_labels_names D vs typed labels chosen :
  tensor_basis_names D vs typed (tensor_coordinates_from_labels D vs typed labels chosen) =
  map (fun V => labels (root V)) vs.
Proof.
  induction vs as [|V rest IH]; [reflexivity|].
  cbn [tensor_coordinates_from_labels tensor_basis_names fst snd map].
  now rewrite named_vertex_coordinate_name, IH.
Qed.

Theorem tensor_basis_names_inj D vs typed
    (x y : dc_basis (tensor_product (vertex_complexes D vs typed))) :
  tensor_basis_names D vs typed x = tensor_basis_names D vs typed y -> x = y.
Proof.
  revert typed x y. induction vs as [|V vs IH].
  - intros typed [] []; reflexivity.
  - intros typed [x xs] [y ys] same. cbn [tensor_basis_names fst snd] in same.
    injection same as head tail. f_equal.
    + destruct V; [pose proof (Forall_inv typed); contradiction|].
      now apply basis_name_injective.
    + now apply IH.
Qed.

Corollary tensor_coordinates_from_labels_roundtrip D vs typed labels chosen x :
  map (fun V => labels (root V)) vs = tensor_basis_names D vs typed x ->
  tensor_coordinates_from_labels D vs typed labels chosen = x.
Proof. intro names. apply tensor_basis_names_inj. now rewrite tensor_coordinates_from_labels_names. Qed.


Local Lemma find_key_map (entries : list (tree * nat)) Y :
  option_map snd (find (fun entry => Y =? root (fst entry)) entries) =
  option_map snd (find (fun entry => Y =? fst entry)
    (map (fun entry => (root (fst entry), snd entry)) entries)).
Proof.
  induction entries as [|[V c] entries IH]; [reflexivity|].
  cbn [map find fst snd]. now destruct (Y =? root V).
Qed.

Local Lemma combine_mapped_pairs {A B C} (f : A -> C) (entries : list (A * B)) :
  combine (map f (map fst entries)) (map snd entries) =
  map (fun entry => (f (fst entry), snd entry)) entries.
Proof. induction entries as [|[a b] entries IH]; cbn; [reflexivity|now rewrite IH]. Qed.

Theorem piece_point_labels_read D T typed g bound
    (x : piece_cells D T typed g bound 0) :
  NoDup (tree_vars T) ->
  map (fun V => piece_labels_at_root D T typed g bound x (root V))
    (gap_fixed T g ++ gap_factors T g) =
  map snd (piece_point_labels D T typed g bound x).
Proof.
  intro distinct.
  set (entries := piece_point_labels D T typed g bound x).
  pose proof (proj1 (piece_point_labels_spec D T typed g bound x)) as vertices.
  fold entries in vertices. rewrite <- vertices. rewrite <- map_map.
  transitivity (map (label_lookup (fun k => k)
    (combine (map root (map fst entries)) (map snd entries))) (map root (map fst entries))).
  - apply map_ext_in. intros Y occurs.
    unfold label_lookup. rewrite combine_mapped_pairs.
    unfold piece_labels_at_root. fold entries.
    pose proof (find_key_map entries Y) as finds.
    destruct (find (fun entry => Y =? root (fst entry)) entries) as [[V c]|] eqn:found.
    + destruct (find (fun entry => Y =? fst entry)
        (map (fun entry => (root (fst entry), snd entry)) entries)) as [[Z d]|];
        cbn in finds |- *; congruence.
    + apply in_map_iff in occurs as (V & <- & listed).
      apply in_map_iff in listed as ([W c] & <- & listed).
      pose proof (find_none _ _ found (W,c) listed) as missing.
      cbn [fst] in missing. now rewrite Nat.eqb_refl in missing.
  - apply label_lookup_exact.
    + rewrite vertices. now apply piece_root_coordinates_nodup.
    + now rewrite !length_map.
Qed.

Theorem piece_point_fixed_labels_read D T typed g bound
    (x : piece_cells D T typed g bound 0) :
  NoDup (tree_vars T) ->
  map (fun V => piece_labels_at_root D T typed g bound x (root V)) (gap_fixed T g) =
    fixed_basis_names D _ (gap_fixed_typed D T g typed) (fst x).
Proof.
  intro distinct. pose proof (piece_point_labels_read D T typed g bound x distinct) as read.
  unfold piece_point_labels in read. rewrite !map_app in read.
  set (fixed := gap_fixed T g) in *.
  set (names := fixed_basis_names D fixed (gap_fixed_typed D T g typed) (fst x)) in *.
  assert (length names = length fixed) as count.
  { unfold names. apply (forall2_same_length _ _ _ (fixed_basis_names_spec D _ _ _)). }
  assert (list_projection : forall (A B : Type) (xs : list A) (ys : list B),
    length xs = length ys -> map snd (combine xs ys) = ys).
  { intros A B xs. induction xs as [|a xs IH]; intros [|b ys] length_match;
      try discriminate; [reflexivity|]. cbn [combine map snd]. f_equal. apply IH.
    now injection length_match. }
  rewrite list_projection in read by now symmetry.
  assert (prefix : forall (l r l' r' : list nat), length l = length l' ->
    l ++ r = l' ++ r' -> l = l').
  { induction l as [|c xs IH]; intros r [|y ys] r' length_match same; try discriminate.
    - reflexivity.
    - cbn [app] in same. injection same as head tail. injection length_match as remains.
      subst y. f_equal. exact (IH r ys r' remains tail). }
  eapply prefix; [rewrite length_map; symmetry; exact count|exact read].
Qed.

Corollary piece_face_fixed_labels_read D T typed g bound n side
    (x : piece_cells D T typed g bound n) :
  NoDup (tree_vars T) ->
  map (fun V => piece_labels_at_root D T typed g bound
    (piece_point_face D T typed g bound n side x) (root V)) (gap_fixed T g) =
  fixed_basis_names D _ (gap_fixed_typed D T g typed) (fst x).
Proof. apply piece_point_fixed_labels_read. Qed.

Local Lemma zero_tensor_labels_read D vs typed labels selected :
  tensor_basis_names D vs typed (proj1_sig (zero_tensor_from_labels D vs typed labels selected)) =
  map (fun V => labels (root V)) vs.
Proof.
  revert typed selected. induction vs as [|V vs IH]; intros typed selected; [reflexivity|].
  cbn [tensor_basis_names zero_tensor_from_labels proj1_sig fst snd map].
  rewrite IH. destruct V as [X|P g Y Ts].
  - pose proof (Forall_inv typed). contradiction.
  - destruct (Forall_inv selected). reflexivity.
Qed.

Theorem piece_point_from_labels_read D T typed g bound labels active fixed :
  NoDup (tree_vars T) ->
  let x := piece_point_from_labels D T typed g bound labels active fixed in
  map (fun V => piece_labels_at_root D T typed g bound x (root V))
    (gap_factors T g) =
  map (fun V => labels (root V)) (gap_factors T g).
Proof.
  intros distinct x.
  pose proof (piece_point_labels_read D T typed g bound x distinct) as read.
  pose proof (piece_point_fixed_labels_read D T typed g bound x distinct) as fixed_read.
  set (fixed_vertices := gap_fixed T g) in *.
  set (active_vertices := gap_factors T g) in *.
  unfold piece_point_labels in read.
  unfold x, piece_point_from_labels in read. cbv zeta in read.
  rewrite piece_zero_cell_top in read.
  assert (combine_values : forall (A B : Type) (vs : list A) (values : list B),
    length vs = length values -> map snd (combine vs values) = values).
  { intros A B vs. induction vs as [|a vs IH]; intros [|b bs] count; try discriminate;
      [reflexivity|]. cbn. f_equal. apply IH. now injection count. }
  unfold x, piece_point_from_labels in fixed_read. cbv zeta in fixed_read.
  rewrite !map_app, fixed_read in read.
  rewrite !combine_values in read.
  - apply app_inv_head in read. etransitivity; [exact read|].
    unfold piece_basis_names. apply zero_tensor_labels_read.
  - unfold piece_basis_names. rewrite zero_tensor_labels_read, length_map. reflexivity.
  - symmetry. apply (forall2_same_length _ _ _ (fixed_basis_names_spec D _ _ _)).
Qed.
