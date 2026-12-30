From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt Lia Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex Nu PlanarPieces PlanarMaps SlotGeometry BasisTransport TensorComposition SlotPadding.
Import ListNotations.

Definition vertex_zero_at D (label : nat) V :=
  In label (vertex_variables V) /\ levels (D label) = 0.

Definition named_vertex_zero D V (typed : vertex_globular D V) label :
  vertex_zero_at D label V ->
  {a : dc_basis (vertex_complex D V typed) | dc_degree a = 0 /\ dc_augmentation a = 1%Z}.
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  intros [present zero]. apply name_present_spec in present.
  exists (exist _ label present).
  cbn [vertex_complex lambda_complex dc_degree dc_augmentation].
  unfold globe_augmentation, globe_degree, basis_name.
  cbn [proj1_sig levels]. now rewrite Nat.sub_0_r, zero.
Defined.

Fixpoint fixed_basis_from_labels D vs typed (labels : nat -> nat)
    (selected : Forall (fun V => vertex_zero_at D (labels (root V)) V) vs) :
    fixed_basis (vertex_complexes D vs typed) :=
  match vs as vs return forall typed,
    Forall (fun V => vertex_zero_at D (labels (root V)) V) vs ->
    fixed_basis (vertex_complexes D vs typed) with
  | [] => fun _ _ => tt
  | V :: rest => fun typed selected =>
      let a := named_vertex_zero D V (Forall_inv typed) _ (Forall_inv selected) in
      (exist _ (proj1_sig a) (proj1 (proj2_sig a)),
       fixed_basis_from_labels D rest (Forall_inv_tail typed) labels (Forall_inv_tail selected))
  end typed selected.

Definition piece_component_from_labels D T typed g (labels : nat -> nat)
    (selected : Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_fixed T g)) :
    piece_components D T typed g :=
  fixed_basis_from_labels D _ (gap_fixed_typed D T g typed) labels selected.

Fixpoint zero_tensor_from_labels D vs typed (labels : nat -> nat)
    (selected : Forall (fun V => vertex_zero_at D (labels (root V)) V) vs) :
    {a : dc_basis (tensor_product (vertex_complexes D vs typed)) | dc_degree a = 0}.
Proof.
  destruct vs as [|V rest].
  - exists tt. reflexivity.
  - pose (head := named_vertex_zero D V (Forall_inv typed) _ (Forall_inv selected)).
    pose (tail := zero_tensor_from_labels D rest (Forall_inv_tail typed) labels (Forall_inv_tail selected)).
    exists (proj1_sig head, proj1_sig tail).
    change (dc_degree (proj1_sig head) + dc_degree (proj1_sig tail) = 0).
    now rewrite (proj1 (proj2_sig head)), (proj2_sig tail).
Defined.

Definition piece_point_from_labels D T (typed : planar D T) g bound (labels : nat -> nat)
    (active : Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_factors T g))
    (fixed : Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_fixed T g)) :
    piece_cells D T typed g bound 0 :=
  let a := zero_tensor_from_labels D _ (gap_factors_typed D T g typed) labels active in
  piece_zero_cell D T typed g bound (piece_component_from_labels D T typed g labels fixed)
    (proj1_sig a) (proj2_sig a).

Lemma gap_shapes_use_zero_labels D T g labels :
  zero_vertex_labels D T labels ->
  Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_factors T g) /\
  Forall (fun V => vertex_zero_at D (labels (root V)) V) (gap_fixed T g).
Proof.
  intro selected. split; apply Forall_forall; intros V occurs.
  - apply gap_factors_spec in occurs as [occurs _].
    apply selected, (Permutation_in V (word_vertices_exact T)), (gap_vertex_word T g V), occurs.
  - apply gap_fixed_spec in occurs as (i & occurs & _).
    apply selected, (Permutation_in V (word_vertices_exact T)), (gap_vertex_word T i V), occurs.
Qed.

Definition piece_point_from_planar_map D T ins out
    (f : planar_map D T ins out) typed g bound :
    piece_cells D (planar_map_tree f) typed g bound 0 :=
  let fields := gap_shapes_use_zero_labels D (planar_map_tree f) g
    (planar_map_labels f) (planar_map_labels_zero f) in
  piece_point_from_labels D _ typed g bound (planar_map_labels f) (proj1 fields) (proj2 fields).

Fixpoint fixed_basis_names D vs typed
    (a : fixed_basis (vertex_complexes D vs typed)) : list nat :=
  match vs as vs return forall typed, fixed_basis (vertex_complexes D vs typed) -> list nat with
  | [] => fun _ _ => []
  | V :: rest => fun typed a =>
      vertex_basis_name D V (Forall_inv typed) (proj1_sig (fst a)) ::
      fixed_basis_names D rest (Forall_inv_tail typed) (snd a)
  end typed a.

Lemma fixed_basis_names_spec D vs typed a :
  Forall2 (vertex_zero_at D) (fixed_basis_names D vs typed a) vs.
Proof.
  induction vs as [|V rest IH]; [constructor|].
  cbn [fixed_basis_names]. constructor; [|apply IH].
  split; [apply vertex_basis_declared|].
  rewrite <- vertex_basis_degree. apply (proj2_sig (fst a)).
Qed.

Lemma zero_tensor_names_spec D vs typed (a : dc_basis (tensor_product (vertex_complexes D vs typed))) :
  dc_degree a = 0 -> Forall2 (vertex_zero_at D) (tensor_basis_names D vs typed a) vs.
Proof.
  revert typed a. induction vs as [|V rest IH]; intros typed a at_zero; [constructor|].
  destruct a as [head tail]. cbn [tensor_basis_names fst snd].
  change (dc_degree head + dc_degree tail = 0) in at_zero.
  constructor.
  - split; [apply vertex_basis_declared|]. rewrite <- vertex_basis_degree. lia.
  - apply IH. lia.
Qed.

(* Reading a point combines its single degree-zero basis with the
   choices outside its current gap. *)
Definition piece_point_labels D T typed g bound
    (x : piece_cells D T typed g bound 0) : list (tree * nat) :=
  combine (gap_fixed T g)
    (fixed_basis_names D _ (gap_fixed_typed D T g typed) (fst x)) ++
  match proj1_sig (snd x) 0 false with
  | [a] => combine (gap_factors T g) (piece_basis_names D T typed g a)
  | _ => []
  end.

Local Lemma zero_names_pairs D vs labels :
  Forall2 (vertex_zero_at D) labels vs ->
  Forall (fun pair => vertex_zero_at D (snd pair) (fst pair)) (combine vs labels).
Proof. induction 1; cbn; now constructor. Qed.

Local Lemma zero_names_vertices D vs labels :
  Forall2 (vertex_zero_at D) labels vs -> map fst (combine vs labels) = vs.
Proof. induction 1; cbn; congruence. Qed.

Theorem piece_point_labels_spec D T typed g bound (x : piece_cells D T typed g bound 0) :
  map fst (piece_point_labels D T typed g bound x) = gap_fixed T g ++ gap_factors T g /\
  Forall (fun pair => vertex_zero_at D (snd pair) (fst pair)) (piece_point_labels D T typed g bound x).
Proof.
  destruct (piece_zero_cell_basis D T typed g bound x) as (a & zero & top).
  unfold piece_point_labels. rewrite top.
  pose proof (fixed_basis_names_spec D _ _ (fst x)) as fixed.
  pose proof (zero_tensor_names_spec D _ _ a zero) as active.
  split.
  - rewrite map_app, (zero_names_vertices D _ _ fixed).
    unfold piece_basis_names. now rewrite (zero_names_vertices D _ _ active).
  - apply Forall_app. split; [now apply (zero_names_pairs D _ _ fixed)|].
    unfold piece_basis_names. exact (zero_names_pairs D _ _ active).
Qed.

Definition slot_roots (word : list slot_item) :=
  flat_map (fun item => match item with
    | slot_input _ => []
    | slot_shape _ _ Y _ => [Y]
    end) word.

Lemma slot_roots_app x y : slot_roots (x ++ y) = slot_roots x ++ slot_roots y.
Proof. apply flat_map_app. Qed.

Lemma slot_root_occurs w P g Y ins :
  In (slot_shape P g Y ins) w -> In Y (slot_roots w).
Proof.
  intro inside. unfold slot_roots. apply in_flat_map.
  exists (slot_shape P g Y ins). split; [assumption|now left].
Qed.

Definition word_zero_labels D (word : list slot_item) (labels : nat -> nat) : Prop :=
  forall P g Y ins, In (slot_shape P g Y ins) word ->
    In (labels Y) (globe_vars P) /\ levels (D (labels Y)) = 0.

Local Lemma word_vertex_in T V :
  In (word_vertex V) (input_word T) <-> In V (tree_vertices T).
Proof.
  split.
  - intro occurs. apply (Permutation_in _ (word_vertices_exact T)).
    unfold word_vertices. apply in_flat_map.
    exists (word_vertex V). split; [assumption|now left].
  - intro occurs. apply (Permutation_in _ (Permutation_sym (word_vertices_exact T))) in occurs.
    unfold word_vertices in occurs. apply in_flat_map in occurs as ([X|U] & item & found).
    + contradiction.
    + cbn in found. now destruct found as [->|[]].
Qed.

Lemma slot_word_labels D T labels :
  word_zero_labels D (slot_word T) labels <-> zero_vertex_labels D T labels.
Proof.
  split.
  - intros word V occurs. apply word_vertex_in in occurs.
    destruct V as [X|P g Y Ts].
    + pose proof (vertices_are_slots T) as valid. rewrite Forall_forall in valid.
      exfalso. exact (valid _ occurs).
    + apply (word P g Y (map root Ts)). unfold slot_word.
      apply in_map_iff. exists (word_vertex (Vertex P g Y Ts)). now split.
  - intros tree P g Y ins occurs. unfold slot_word in occurs.
    apply in_map_iff in occurs as ([X|[X|P' g' Y' Ts]] & same & inside); try discriminate.
    inversion same; subst. exact (tree (Vertex P g Y Ts) (proj1 (word_vertex_in T _) inside)).
Qed.

Definition plug_word_labels (inner : list slot_item) (outer_labels inner_labels : nat -> nat) : nat -> nat :=
  fun Y => if existsb (Nat.eqb Y) (slot_roots inner) then inner_labels Y else outer_labels Y.

Local Lemma slot_roots_disjoint (x y : list nat) r :
  NoDup (x ++ y) -> In r x -> In r y -> False.
Proof.
  intros distinct [pre [post ->]]%in_split inside.
  rewrite <- app_assoc in distinct.
  apply (NoDup_remove_2 pre (post ++ y) r distinct).
  apply in_or_app. right. now apply in_or_app; right.
Qed.

Lemma plug_word_labels_zero D left inner right X outer_labels inner_labels :
  NoDup (slot_roots (left ++ inner ++ right)) ->
  word_zero_labels D (left ++ slot_input X :: right) outer_labels ->
  word_zero_labels D inner inner_labels ->
  word_zero_labels D (left ++ inner ++ right) (plug_word_labels inner outer_labels inner_labels).
Proof.
  intros distinct good_outer good_inner P g Y ins occurs.
  unfold plug_word_labels.
  assert (inside : forall w, In (slot_shape P g Y ins) w -> In Y (slot_roots w))
    by (intros; eapply slot_root_occurs; eauto).
  assert (inner_test : existsb (Nat.eqb Y) (slot_roots inner) = true <-> In Y (slot_roots inner)).
  { rewrite existsb_exists. setoid_rewrite Nat.eqb_eq. firstorder congruence. }
  destruct (existsb (Nat.eqb Y) (slot_roots inner)) eqn:selected.
  - pose proof (proj1 inner_test eq_refl) as in_inner. apply (good_inner P g Y ins).
    rewrite !in_app_iff in occurs. destruct occurs as [outer|[inserted|outer]]; [|exact inserted|].
    all: exfalso; rewrite !slot_roots_app in distinct.
    + exact (slot_roots_disjoint _ _ _ distinct (inside _ outer)
        (in_or_app _ _ _ (or_introl in_inner))).
    + apply (NoDup_app_remove_l (slot_roots left)) in distinct.
      exact (slot_roots_disjoint _ _ _ distinct in_inner (inside _ outer)).
  - apply (good_outer P g Y ins). rewrite !in_app_iff in occurs. apply in_or_app.
    destruct occurs as [outer|[inserted|outer]]; [now left| |now right; right].
    apply inside, inner_test in inserted. congruence.
Qed.

Lemma slot_roots_exact T :
  Permutation (slot_roots (slot_word T)) (map root (tree_vertices T)).
Proof.
  assert (same : slot_roots (slot_word T) = map root (word_vertices (input_word T))).
  { unfold slot_roots, slot_word, word_vertices.
    rewrite !flat_map_concat_map, !concat_map, !map_map, <- !flat_map_concat_map.
    apply flat_map_congr. eapply Forall_impl; [|apply vertices_are_slots].
    intros [X|[X|P g Y Ts]]; cbn [slot_item_of]; tauto. }
  rewrite same. apply Permutation_map, word_vertices_exact.
Qed.

Lemma tree_root_remainders T :
  exists unused, Permutation (tree_vars T) (map root (tree_vertices T) ++ unused).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - exists [X]. reflexivity.
  - assert (forest : exists unused, Permutation (flat_map tree_vars Ts)
      (flat_map (fun t => map root (tree_vertices t)) Ts ++ unused)).
    { induction IH as [|t ts [local head] _ [unused rest]].
      - exists []. reflexivity.
      - exists (local ++ unused). cbn [flat_map].
        etransitivity; [exact (Permutation_app head rest)|].
        rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app. }
    destruct forest as [unused orders]. exists (globe_vars P ++ unused).
    cbn [tree_vars tree_vertices map app]. apply perm_skip.
    rewrite flat_map_concat_map with (f := tree_vertices), concat_map, map_map, <- flat_map_concat_map.
    etransitivity; [exact (Permutation_app_head (globe_vars P) orders)|].
    apply Permutation_app_swap_app.
Qed.

Theorem slot_roots_nodup T : NoDup (tree_vars T) -> NoDup (slot_roots (slot_word T)).
Proof.
  intros distinct. apply (Permutation_NoDup (Permutation_sym (slot_roots_exact T))).
  destruct (tree_root_remainders T) as [unused layout].
  apply (NoDup_app_remove_r _ unused), (Permutation_NoDup layout distinct).
Qed.

Lemma plug_planar_labels_zero D insert old new outer_labels inner_labels :
  slot_plug insert old new -> NoDup (tree_vars new) ->
  zero_vertex_labels D old outer_labels -> zero_vertex_labels D insert inner_labels ->
  zero_vertex_labels D new (plug_word_labels (slot_word insert) outer_labels inner_labels).
Proof.
  intros [left [right [before after]]]%slot_plug_word distinct outer inner.
  apply slot_word_labels. rewrite after. apply plug_word_labels_zero with (X := root insert).
  - rewrite <- after. now apply slot_roots_nodup.
  - rewrite <- before. now apply slot_word_labels.
  - now apply slot_word_labels.
Qed.

Definition plug_points_from_labels D insert old new typed g bound outer_labels inner_labels
    (plug : slot_plug insert old new) (distinct : NoDup (tree_vars new))
    (outer : zero_vertex_labels D old outer_labels) (inner : zero_vertex_labels D insert inner_labels) :
    piece_cells D new typed g bound 0 :=
  let selected := plug_planar_labels_zero D insert old new outer_labels inner_labels plug distinct outer inner in
  let choices := gap_shapes_use_zero_labels D new g _ selected in
  piece_point_from_labels D new typed g bound _ (proj1 choices) (proj2 choices).

Lemma tree_roots_injective T :
  NoDup (tree_vars T) -> forall V W,
  In V (tree_vertices T) -> In W (tree_vertices T) -> root V = root W -> V = W.
Proof.
  intro distinct.
  destruct (tree_root_remainders T) as [unused order].
  pose proof (NoDup_app_remove_r _ unused (Permutation_NoDup order distinct)) as roots.
  revert roots. generalize (tree_vertices T). intros vs roots.
  induction vs as [|head tail IH]; intros V W in_v in_w same; [contradiction|].
  inversion roots as [|? ? absent rest]; subst.
  destruct in_v as [<-|in_v], in_w as [<-|in_w]; [reflexivity| | |now apply IH].
  - exfalso. apply absent. rewrite same. now apply in_map.
  - exfalso. apply absent. rewrite <- same. now apply in_map.
Qed.

Lemma shaped_vertex_in_gap_partition T V g :
  In V (tree_vertices T) -> has_shape V = true ->
  In V (gap_fixed T g ++ gap_factors T g).
Proof.
  intros occurs shaped.
  apply (Permutation_in _ (Permutation_sym (word_vertices_exact T))) in occurs.
  rewrite <- (gap_vertices_exact 0) in occurs.
  apply in_map_iff in occurs as ([i W] & same & inside). cbn in same. subst W.
  apply in_or_app. destruct (Nat.eq_dec i g) as [->|different].
  - right. now apply gap_factors_spec.
  - left. apply gap_fixed_spec. now exists i.
Qed.

Definition first_vertex_label V :=
  match V with Vertex (Glob c _) _ _ _ => c | Edge X => X end.

Lemma trivial_vertex_zero D V :
  vertex_globular D V -> has_shape V = false -> vertex_zero_at D (first_vertex_label V) V.
Proof.
  destruct V as [X|[c [|pair rest]] g Y Ts]; cbn; try discriminate; [contradiction|].
  intros typed _. inversion typed as [A x Ps kind children]; subst.
  split; [now left|now rewrite kind].
Qed.

Definition piece_labels_at_root D T typed g bound
    (x : piece_cells D T typed g bound 0) (Y : nat) : nat :=
  match find (fun pair => Nat.eqb Y (root (fst pair))) (piece_point_labels D T typed g bound x) with
  | Some entry => snd entry
  | None =>
      match find (fun V => Nat.eqb Y (root V)) (tree_vertices T) with
      | Some V => first_vertex_label V
      | None => Y
      end
  end.

Local Lemma point_label_pair_vertex D T typed g bound (x : piece_cells D T typed g bound 0) W c :
  In (W, c) (piece_point_labels D T typed g bound x) -> In W (tree_vertices T).
Proof.
  intro inside.
  pose proof (in_map fst _ _ inside) as vertices. cbn in vertices.
  rewrite (proj1 (piece_point_labels_spec D T typed g bound x)) in vertices.
  apply (Permutation_in _ (word_vertices_exact T)).
  apply in_app_or in vertices as [fixed|active].
  - apply gap_fixed_spec in fixed as (i & occurs & _). now apply (gap_vertex_word T i W).
  - apply gap_factors_spec in active as [occurs _]. now apply (gap_vertex_word T g W).
Qed.

Theorem piece_labels_at_root_zero D T typed g bound
    (x : piece_cells D T typed g bound 0) :
  NoDup (tree_vars T) -> zero_vertex_labels D T (piece_labels_at_root D T typed g bound x).
Proof.
  intros distinct V occurs. unfold piece_labels_at_root.
  destruct (find (fun entry => Nat.eqb (root V) (root (fst entry)))
    (piece_point_labels D T typed g bound x)) as [[W c]|] eqn:selected.
  - apply find_some in selected as (inside & same). cbn in same. apply Nat.eqb_eq in same.
    assert (V = W) by (eapply tree_roots_injective; eauto using point_label_pair_vertex). subst W.
    pose proof (proj2 (piece_point_labels_spec D T typed g bound x)) as valid.
    now apply (proj1 (Forall_forall _ _)) with (x := (V,c)) in valid.
  - destruct (find (fun W => Nat.eqb (root V) (root W)) (tree_vertices T)) as [W|] eqn:fallback.
    2: pose proof (find_none _ _ fallback V occurs) as missing;
       cbn in missing; now rewrite Nat.eqb_refl in missing.
    apply find_some in fallback as (inside & same). apply Nat.eqb_eq in same.
    assert (V = W) by (eapply tree_roots_injective; eauto). subst W.
    apply trivial_vertex_zero.
    + eapply (proj1 (Forall_forall _ _)); [apply tree_vertices_typed, typed|exact occurs].
    + destruct (has_shape V) eqn:shaped; [|reflexivity].
      exfalso. pose proof (shaped_vertex_in_gap_partition T V g occurs shaped) as present.
      rewrite <- (proj1 (piece_point_labels_spec D T typed g bound x)) in present.
      apply in_map_iff in present as ([W c] & equal & inside'). cbn in equal. subst W.
      pose proof (find_none _ _ selected (V,c) inside') as absent.
      cbn in absent. now rewrite Nat.eqb_refl in absent.
Qed.

Definition plug_piece_points D insert old new ityped otyped ntyped ig og ng ib ob nb
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib 0)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new)) :
    piece_cells D new ntyped ng nb 0 :=
  plug_points_from_labels D insert old new ntyped ng nb _ _ plug distinct
    (piece_labels_at_root_zero D old otyped og ob x outer_distinct)
    (piece_labels_at_root_zero D insert ityped ig ib y inner_distinct).

Definition piece_point_face D T typed g bound n (s : bool)
    (x : piece_cells D T typed g bound n) : piece_cells D T typed g bound 0 :=
  (fst x, nu_face _ n 0 s (snd x)).

(* The zero-face supplies a label at every vertex. When the source's
   active group is retained, only the already fixed labels are used for
   the output component and for padding that group. *)
Definition plug_piece_labels D insert old new ityped otyped ig og ib ob n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new)) :
    {labels : nat -> nat | zero_vertex_labels D new labels} :=
  let outer := piece_point_face D old otyped og ob n false x in
  let inner := piece_point_face D insert ityped ig ib m false y in
  exist _ _ (plug_planar_labels_zero D insert old new _ _ plug distinct
    (piece_labels_at_root_zero D old otyped og ob outer outer_distinct)
    (piece_labels_at_root_zero D insert ityped ig ib inner inner_distinct)).

Definition plug_piece_fixed_from_faces D insert old new ityped otyped ntyped ig og ng ib ob n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new)) :
    piece_components D new ntyped ng :=
  let labels := plug_piece_labels D insert old new ityped otyped ig og ib ob n m
    x y plug outer_distinct inner_distinct distinct in
  piece_component_from_labels D new ntyped ng (proj1_sig labels)
    (proj2 (gap_shapes_use_zero_labels D new ng _ (proj2_sig labels))).

Definition local_vertex_globe (V : tree) : option globe :=
  match V with Edge _ => None | Vertex P _ _ _ => Some P end.

(* Local coordinates use the same globe after grafting. The globular
   proofs and the tree terms themselves may change. *)
Definition stable_vertex_basis D V W (typed : vertex_globular D V)
    (typed' : vertex_globular D W) (same : local_vertex_globe V = local_vertex_globe W) :
    { f : dc_basis (vertex_complex D V typed) -> dc_basis (vertex_complex D W typed') |
      basis_map _ _ f }.
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  destruct W as [X|Q h Z Us]; [contradiction|].
  cbn [local_vertex_globe] in same. injection same as ->.
  exists (fun a => a). constructor; intros; reflexivity.
Defined.

(* This certifies the factor order alone. A pad obtains its zero
   coordinate from the labels selected in the source cells. *)
Inductive vertex_slot_layout : list tree -> list tree -> Type :=
| vertex_slot_empty : vertex_slot_layout [] []
| vertex_slot_keep V W from into :
    local_vertex_globe V = local_vertex_globe W ->
    vertex_slot_layout from into -> vertex_slot_layout (V :: from) (W :: into)
| vertex_slot_pad W from into :
    vertex_slot_layout from into -> vertex_slot_layout from (W :: into).

Fixpoint vertex_slot_padding D labels from into
    (layout : vertex_slot_layout from into) :
    forall from_typed into_typed,
    Forall (fun V => vertex_zero_at D (labels (root V)) V) into ->
    padding (vertex_complexes D from from_typed) (vertex_complexes D into into_typed).
Proof.
  destruct layout as [|V W from into same layout|W from into layout].
  - intros. exact padding_done.
  - intros from_typed into_typed zeroes.
    pose (stable := stable_vertex_basis D V W (Forall_inv from_typed) (Forall_inv into_typed) same).
    exact (padding_relabel _ _ _ _ (proj1_sig stable) (proj2_sig stable)
      (vertex_slot_padding D labels from into layout (Forall_inv_tail from_typed)
        (Forall_inv_tail into_typed) (Forall_inv_tail zeroes))).
  - intros from_typed into_typed zeroes.
    pose (a := named_vertex_zero D W (Forall_inv into_typed) _ (Forall_inv zeroes)).
    exact (padding_fixed _ _ _ (proj1_sig a) (proj1 (proj2_sig a)) (proj2 (proj2_sig a))
      (vertex_slot_padding D labels from into layout from_typed
        (Forall_inv_tail into_typed) (Forall_inv_tail zeroes))).
Defined.

Fixpoint vertex_complexes_relabel D vs typed typed' :
    padding (vertex_complexes D vs typed) (vertex_complexes D vs typed').
Proof.
  destruct vs as [|V rest]; [exact padding_done|].
  pose (stable := stable_vertex_basis D V V (Forall_inv typed) (Forall_inv typed') eq_refl).
  exact (padding_relabel _ _ _ _ (proj1_sig stable) (proj2_sig stable)
    (vertex_complexes_relabel D rest (Forall_inv_tail typed) (Forall_inv_tail typed'))).
Defined.

Fixpoint vertex_complexes_concat D left right ltyped rtyped typed {struct left} :
    padding (vertex_complexes D left ltyped ++ vertex_complexes D right rtyped)
      (vertex_complexes D (left ++ right) typed).
Proof.
  destruct left as [|V rest].
  - exact (vertex_complexes_relabel D right rtyped typed).
  - pose (stable := stable_vertex_basis D V V (Forall_inv ltyped) (Forall_inv typed) eq_refl).
    exact (padding_relabel _ _ _ _ (proj1_sig stable) (proj2_sig stable)
      (vertex_complexes_concat D rest right (Forall_inv_tail ltyped) rtyped (Forall_inv_tail typed))).
Defined.

Definition vertex_slot_map D labels left right output
    (ltyped : Forall (vertex_globular D) left) (rtyped : Forall (vertex_globular D) right)
    (typed : Forall (vertex_globular D) output)
    (layout : vertex_slot_layout (left ++ right) output)
    (zeroes : Forall (fun V => vertex_zero_at D (labels (root V)) V) output) :
    { f : dc_basis (tensor_complex (tensor_product (vertex_complexes D left ltyped))
                                   (tensor_product (vertex_complexes D right rtyped))) ->
          dc_basis (tensor_product (vertex_complexes D output typed)) |
      basis_map _ _ f } :=
  let both := proj2 (Forall_app _ _ _) (conj ltyped rtyped) in
  let concat := vertex_complexes_concat D left right ltyped rtyped both in
  let route := vertex_slot_padding D labels _ _ layout both typed zeroes in
  exist _ _ (basis_map_compose _ _ _ _ _
    (slot_layout_basis_map _ _ _ concat) (pad_basis_map _ _ route)).

Definition vertex_slot_nu D labels left right output ltyped rtyped typed layout zeroes n :=
  let selected := vertex_slot_map D labels left right output ltyped rtyped typed layout zeroes in
  transport_nu _ _ (proj1_sig selected) (proj2_sig selected) n.

Definition vertex_slot_tensor D labels left right output
    (ltyped : Forall (vertex_globular D) left) (rtyped : Forall (vertex_globular D) right)
    (typed : Forall (vertex_globular D) output)
    (layout : vertex_slot_layout (left ++ right) output)
    (zeroes : Forall (fun V => vertex_zero_at D (labels (root V)) V) output)
    n m (x : nu (tensor_product (vertex_complexes D left ltyped)) n)
    (y : nu (tensor_product (vertex_complexes D right rtyped)) m) :
    nu (tensor_product (vertex_complexes D output typed)) (n + m) :=
  vertex_slot_nu D labels left right output ltyped rtyped typed layout zeroes (n+m)
    (nu_tensor _ _ n m x y).

Lemma first_vertex_label_zero D V :
  vertex_globular D V -> vertex_zero_at D (first_vertex_label V) V.
Proof.
  destruct V as [X|[c rest] g Y Ts]; cbn; [contradiction|].
  intro typed. inversion typed as [A x Ps kind children]; subst.
  split; [now left|now rewrite kind].
Qed.

Fixpoint zero_tensor_first D vs typed :
    {a : dc_basis (tensor_product (vertex_complexes D vs typed)) | dc_degree a = 0}.
Proof.
  destruct vs as [|V rest].
  - exists tt. reflexivity.
  - pose (head := named_vertex_zero D V (Forall_inv typed) _
      (first_vertex_label_zero D V (Forall_inv typed))).
    pose (tail := zero_tensor_first D rest (Forall_inv_tail typed)).
    exists (proj1_sig head, proj1_sig tail).
    change (dc_degree (proj1_sig head) + dc_degree (proj1_sig tail) = 0).
    now rewrite (proj1 (proj2_sig head)), (proj2_sig tail).
Defined.

Definition piece_reference_point D T typed gap bound (component : piece_components D T typed gap) :
    piece_cells D T typed gap bound 0 :=
  let a := zero_tensor_first D _ (gap_factors_typed D T gap typed) in
  piece_zero_cell D T typed gap bound component (proj1_sig a) (proj2_sig a).

(* Retained coordinates are carried by the tensor input. Their labels
   are immaterial to the padding, so the reference uses only the fixed
   component. An input used as a point supplies its own actual labels. *)
Definition piece_slot_reference D T typed gap bound (retained : bool) n
    (x : piece_cells D T typed gap bound n) : piece_cells D T typed gap bound 0 :=
  if retained then piece_reference_point D T typed gap bound (fst x)
  else piece_point_face D T typed gap bound n false x.

Definition plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new)) :
    {labels : nat -> nat | zero_vertex_labels D new labels} :=
  plug_piece_labels D insert old new ityped otyped ig og ib ob 0 0
    (piece_slot_reference D old otyped og ob ox n x)
    (piece_slot_reference D insert ityped ig ib iy m y)
    plug outer_distinct inner_distinct distinct.

Definition plug_piece_by_vertex_layout D insert old new ityped otyped ntyped ig og ng ib ob nb n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new))
    (layout : vertex_slot_layout (gap_factors old og ++ gap_factors insert ig) (gap_factors new ng)) :
    piece_cells D new ntyped ng nb (n + m) :=
  let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob true true n m
    x y plug outer_distinct inner_distinct distinct in
  let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
  (piece_component_from_labels D new ntyped ng _ (proj2 choices),
   vertex_slot_tensor D (proj1_sig labels) _ _ _
     (gap_factors_typed D old og otyped) (gap_factors_typed D insert ig ityped)
     (gap_factors_typed D new ng ntyped) layout (proj1 choices) n m (snd x) (snd y)).

(* A point contributes only fixed labels. Its factors can lie in a
   different gap from the positive-dimensional input. *)
Definition plug_piece_outer_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib 0)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new))
    (layout : vertex_slot_layout (gap_factors old og) (gap_factors new ng)) :
    piece_cells D new ntyped ng nb n :=
  let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob true false n 0
    x y plug outer_distinct inner_distinct distinct in
  let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
  (piece_component_from_labels D new ntyped ng _ (proj2 choices),
   vertex_slot_tensor D (proj1_sig labels) [] _ _
     (Forall_nil _) (gap_factors_typed D old og otyped)
     (gap_factors_typed D new ng ntyped) layout (proj1 choices) 0 n nu_tensor_unit (snd x)).

Definition plug_piece_inner_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new))
    (layout : vertex_slot_layout (gap_factors insert ig) (gap_factors new ng)) :
    piece_cells D new ntyped ng nb n :=
  let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob false true 0 n
    x y plug outer_distinct inner_distinct distinct in
  let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
  (piece_component_from_labels D new ntyped ng _ (proj2 choices),
   vertex_slot_tensor D (proj1_sig labels) [] _ _
     (Forall_nil _) (gap_factors_typed D insert ig ityped)
     (gap_factors_typed D new ng ntyped) layout (proj1 choices) 0 n nu_tensor_unit (snd y)).

Definition retained_vertices (source target : list tree) : list tree :=
  filter (fun V => existsb (Nat.eqb (root V)) (map root source)) target.

(* A route is synthesized by marking target vertices whose output names
   occur in the source group list. The order equation expresses the
   geometric alignment and keeps the route independent of proof fields. *)
Fixpoint vertex_slot_layout_of_selection (target : list tree) (keep : tree -> bool)
    (source : list tree)
    (ordered : map local_vertex_globe source = map local_vertex_globe (filter keep target)) :
    vertex_slot_layout source target.
Proof.
  destruct target as [|W into].
  - destruct source as [|V from]; [exact vertex_slot_empty|discriminate].
  - cbn [filter] in ordered. destruct (keep W).
    + destruct source as [|V from]; [discriminate|].
      injection ordered as same rest.
      exact (vertex_slot_keep V W from into same (vertex_slot_layout_of_selection into keep from rest)).
    + exact (vertex_slot_pad W source into (vertex_slot_layout_of_selection into keep source ordered)).
Defined.

Definition vertex_slot_layout_of_retained source target
    (ordered : map local_vertex_globe source = map local_vertex_globe (retained_vertices source target)) :
    vertex_slot_layout source target :=
  vertex_slot_layout_of_selection target
    (fun V => existsb (Nat.eqb (root V)) (map root source)) source ordered.

Definition plug_piece_by_reversed_vertex_layout D insert old new ityped otyped ntyped ig og ng ib ob nb n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (plug : slot_plug insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new))
    (layout : vertex_slot_layout (gap_factors insert ig ++ gap_factors old og) (gap_factors new ng)) :
    piece_cells D new ntyped ng nb (m + n) :=
  let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob true true n m
    x y plug outer_distinct inner_distinct distinct in
  let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
  (piece_component_from_labels D new ntyped ng _ (proj2 choices),
   vertex_slot_tensor D (proj1_sig labels) _ _ _
     (gap_factors_typed D insert ig ityped) (gap_factors_typed D old og otyped)
     (gap_factors_typed D new ng ntyped) layout (proj1 choices) m n (snd y) (snd x)).

Definition vertex_slot_descriptor (V : tree) : slot_item :=
  slot_item_of (word_vertex V).

Lemma vertex_slot_descriptor_globe V W :
  vertex_slot_descriptor V = vertex_slot_descriptor W ->
  local_vertex_globe V = local_vertex_globe W.
Proof. destruct V, W; cbn [vertex_slot_descriptor slot_item_of local_vertex_globe]; congruence. Qed.

Fixpoint vertex_slot_layout_block target source prefix suffix
    (ordered : map vertex_slot_descriptor target =
      prefix ++ map vertex_slot_descriptor source ++ suffix) {struct target} :
    vertex_slot_layout source target.
Proof.
  destruct target as [|W into].
  - destruct prefix; [|discriminate]. destruct source; [exact vertex_slot_empty|discriminate].
  - destruct prefix as [|item prefix].
    + destruct source as [|V from].
      * exact (vertex_slot_pad W [] into (vertex_slot_layout_block into [] [] _
          (eq_refl (map vertex_slot_descriptor into)))).
      * cbn [map app] in ordered. injection ordered as same rest.
        exact (vertex_slot_keep V W from into (vertex_slot_descriptor_globe V W (eq_sym same))
          (vertex_slot_layout_block into from [] suffix rest)).
    + cbn [map app] in ordered. injection ordered as _ rest.
      exact (vertex_slot_pad W source into (vertex_slot_layout_block into source prefix suffix rest)).
Defined.

Local Lemma fixed_label_find D T typed g (component : piece_components D T typed g) V :
  In V (gap_fixed T g) ->
  exists entry,
    find (fun pair : tree * nat => Nat.eqb (root V) (root (fst pair)))
      (combine (gap_fixed T g) (fixed_basis_names D _ (gap_fixed_typed D T g typed) component)) =
      Some entry.
Proof.
  intro occurs.
  pose proof (zero_names_vertices D _ _
    (fixed_basis_names_spec D _ _ component)) as names.
  rewrite <- names in occurs. apply in_map_iff in occurs as ([W c] & same & member).
  cbn in same. subst W.
  destruct (find _ _) as [entry|] eqn:failed; [now exists entry|].
  pose proof (find_none _ _ failed (V,c) member) as denied. cbn in denied.
  now rewrite Nat.eqb_refl in denied.
Qed.

Local Lemma find_with_fixed_prefix {A} (f : A -> bool) prefix suffix entry :
  find f prefix = Some entry -> find f (prefix ++ suffix) = Some entry.
Proof.
  induction prefix as [|x xs IH]; [discriminate|].
  cbn [app find]. destruct (f x); [trivial|apply IH].
Qed.

Theorem piece_fixed_labels_face_independent D T typed g bound n m s t
    (x : piece_cells D T typed g bound n) (y : piece_cells D T typed g bound m) V :
  fst x = fst y -> In V (gap_fixed T g) ->
  piece_labels_at_root D T typed g bound (piece_point_face D T typed g bound n s x) (root V) =
  piece_labels_at_root D T typed g bound (piece_point_face D T typed g bound m t y) (root V).
Proof.
  intros same inactive.
  destruct (fixed_label_find D T typed g (fst x) V inactive) as [entry found].
  unfold piece_labels_at_root, piece_point_labels.
  cbn [piece_point_face fst snd]. rewrite <- same.
  do 2 rewrite (find_with_fixed_prefix _ _ _ _ found).
  reflexivity.
Qed.

Lemma piece_point_labels_equal D T typed g bound (x y : piece_cells D T typed g bound 0) :
  piece_cell_equal D T typed g bound 0 x y ->
  piece_point_labels D T typed g bound x = piece_point_labels D T typed g bound y.
Proof.
  rewrite piece_zero_cell_equal_iff. intros [component top].
  unfold piece_point_labels. now rewrite component, top.
Qed.

Theorem piece_point_label_lookup_equal D T typed g bound (x y : piece_cells D T typed g bound 0) :
  piece_cell_equal D T typed g bound 0 x y ->
  piece_labels_at_root D T typed g bound x = piece_labels_at_root D T typed g bound y.
Proof.
  intro same. unfold piece_labels_at_root.
  now rewrite (piece_point_labels_equal D T typed g bound x y same).
Qed.

Theorem plug_retained_references_independent D insert old new ityped otyped ig og ib ob n m n' m'
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    (x' : piece_cells D old otyped og ob n') (y' : piece_cells D insert ityped ig ib m')
    plug outer_distinct inner_distinct distinct :
  fst x = fst x' -> fst y = fst y' ->
  plug_piece_component_labels D insert old new ityped otyped ig og ib ob true true n m
    x y plug outer_distinct inner_distinct distinct =
  plug_piece_component_labels D insert old new ityped otyped ig og ib ob true true n' m'
    x' y' plug outer_distinct inner_distinct distinct.
Proof.
  intros outer inner. unfold plug_piece_component_labels, piece_slot_reference.
  now rewrite outer, inner.
Qed.

Lemma named_vertex_zero_same D V typed x y px py :
  x = y ->
  proj1_sig (named_vertex_zero D V typed x px) =
  proj1_sig (named_vertex_zero D V typed y py).
Proof.
  intros ->. destruct V as [X|P g Y Ts]; [contradiction|].
  destruct px as [p z], py as [p' z'].
  apply basis_name_injective. reflexivity.
Qed.

Lemma fixed_basis_from_labels_congr D vs typed f g pf pg :
  (forall V, In V vs -> f (root V) = g (root V)) ->
  fixed_basis_from_labels D vs typed f pf = fixed_basis_from_labels D vs typed g pg.
Proof.
  revert typed pf pg. induction vs as [|V rest IH]; intros typed pf pg same; [reflexivity|].
  cbn [fixed_basis_from_labels]. f_equal.
  - apply eq_sig_hprop.
    + intros. apply UIP_dec, Nat.eq_dec.
    + apply named_vertex_zero_same. now apply same; left.
  - apply IH. intros W member. apply same. now right.
Qed.

Theorem piece_component_from_labels_congr D T typed gap f g pf pg :
  (forall V, In V (gap_fixed T gap) -> f (root V) = g (root V)) ->
  piece_component_from_labels D T typed gap f pf = piece_component_from_labels D T typed gap g pg.
Proof. apply fixed_basis_from_labels_congr. Qed.

Fixpoint vertex_slot_pads from into (layout : vertex_slot_layout from into) : list tree :=
  match layout with
  | vertex_slot_empty => []
  | vertex_slot_keep _ _ _ _ _ tail => vertex_slot_pads _ _ tail
  | vertex_slot_pad W _ _ tail => W :: vertex_slot_pads _ _ tail
  end.

Theorem vertex_slot_padding_labels_agree D source target
    (layout : vertex_slot_layout source target) ltyped rtyped f g pf pg :
  (forall V, In V (vertex_slot_pads _ _ layout) -> f (root V) = g (root V)) ->
  forall a,
    pad_basis _ _ (vertex_slot_padding D f _ _ layout ltyped rtyped pf) a =
    pad_basis _ _ (vertex_slot_padding D g _ _ layout ltyped rtyped pg) a.
Proof.
  revert ltyped rtyped pf pg.
  induction layout as [|V W source target same tail IH|W source target tail IH];
    intros ltyped rtyped pf pg labels a.
  - reflexivity.
  - cbn [vertex_slot_padding pad_basis]. f_equal. now apply IH.
  - cbn [vertex_slot_padding pad_basis]. f_equal.
    + apply named_vertex_zero_same. now apply labels; left.
    + apply IH. intros V inside. apply labels. now right.
Qed.

Theorem slot_shape_origin insert old new P g Y inputs :
  slot_plug insert old new -> NoDup (tree_vars new) ->
  In (slot_shape P g Y inputs) (slot_word new) ->
  if existsb (Nat.eqb Y) (slot_roots (slot_word insert))
  then In (slot_shape P g Y inputs) (slot_word insert)
  else In (slot_shape P g Y inputs) (slot_word old).
Proof.
  intros [prefix [suffix [old_word new_word]]]%slot_plug_word distinct contains.
  assert (roots : NoDup (slot_roots (prefix ++ slot_word insert ++ suffix))).
  { rewrite <- new_word. now apply slot_roots_nodup. }
  rewrite new_word, !in_app_iff in contains.
  rewrite !slot_roots_app in roots.
  assert (tests : existsb (Nat.eqb Y) (slot_roots (slot_word insert)) = true <->
      In Y (slot_roots (slot_word insert))).
  { rewrite existsb_exists. setoid_rewrite Nat.eqb_eq. firstorder congruence. }
  destruct (existsb _) eqn:which.
  - pose proof (proj1 tests eq_refl) as inside.
    destruct contains as [before|[inserted|after]]; [|exact inserted|].
    + exfalso. eapply slot_roots_disjoint; [exact roots|eapply slot_root_occurs; exact before|].
      apply in_or_app. now left.
    + exfalso. apply (NoDup_app_remove_l (slot_roots prefix)) in roots.
      eapply slot_roots_disjoint; [exact roots|exact inside|eapply slot_root_occurs; exact after].
  - rewrite old_word. apply in_or_app.
    destruct contains as [before|[inserted|after]]; [now left| |now right; right].
    apply slot_root_occurs in inserted. apply tests in inserted. discriminate.
Qed.

Lemma piece_point_face_labels D T typed gap bound (x : piece_cells D T typed gap bound 0) :
  piece_point_labels D T typed gap bound (piece_point_face D T typed gap bound 0 false x) =
  piece_point_labels D T typed gap bound x.
Proof. reflexivity. Qed.

Lemma piece_slot_reference_at_inactive D T typed gap bound retained n
    (x : piece_cells D T typed gap bound n) V :
  (retained = false \/ In V (gap_fixed T gap)) ->
  piece_labels_at_root D T typed gap bound
    (piece_point_face D T typed gap bound 0 false
       (piece_slot_reference D T typed gap bound retained n x)) (root V) =
  piece_labels_at_root D T typed gap bound (piece_point_face D T typed gap bound n false x) (root V).
Proof.
  destruct retained.
  - intros [bad|fixed]; [discriminate|].
    eapply piece_fixed_labels_face_independent; [reflexivity|exact fixed].
  - intros _. unfold piece_slot_reference, piece_labels_at_root.
    now rewrite piece_point_face_labels.
Qed.

Lemma slot_descriptor_shaped_origin insert old new V :
  slot_plug insert old new -> NoDup (tree_vars new) ->
  In V (tree_vertices new) -> has_shape V = true ->
  exists W, vertex_slot_descriptor W = vertex_slot_descriptor V /\
    if existsb (Nat.eqb (root V)) (slot_roots (slot_word insert))
    then In W (tree_vertices insert)
    else In W (tree_vertices old).
Proof.
  intros plug distinct occurs shaped.
  assert (in_word : In (vertex_slot_descriptor V) (slot_word new)).
  { unfold slot_word. apply in_map_iff. exists (word_vertex V).
    split; [reflexivity|now apply word_vertex_in]. }
  destruct V as [X|P g Y inputs]; [discriminate|].
  cbn [vertex_slot_descriptor slot_item_of root] in in_word |- *.
  pose proof (slot_shape_origin insert old new P g Y (map root inputs) plug distinct in_word) as source.
  destruct (existsb (Nat.eqb Y) (slot_roots (slot_word insert)));
    unfold slot_word in source;
    apply in_map_iff in source as ([X|W] & same & appears); try discriminate.
  all: exists W; split; [exact same|now apply word_vertex_in].
Qed.

Lemma vertex_slot_descriptor_has_shape V :
  slot_has_shape (vertex_slot_descriptor V) = has_shape V.
Proof. destruct V as [X|[c [|p rest]] g Y Ts]; reflexivity. Qed.

Lemma vertex_slot_descriptor_root V W :
  has_shape V = true -> vertex_slot_descriptor V = vertex_slot_descriptor W -> root V = root W.
Proof.
  destruct V as [X|P g Y Ts]; [discriminate|].
  destruct W as [X|Q h Z Us]; cbn [vertex_slot_descriptor slot_item_of root]; congruence.
Qed.

(* Canonical references and actual zero faces agree wherever the
   composite coordinate is outside every retained input group. *)
Theorem plug_piece_reference_at_unretained D insert old new ityped otyped ig og ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct V :
  In V (tree_vertices new) -> has_shape V = true ->
  (ox = false \/ ~ In (root V) (map root (gap_factors old og))) ->
  (iy = false \/ ~ In (root V) (map root (gap_factors insert ig))) ->
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
     x y plug outer_distinct inner_distinct distinct) (root V) =
  proj1_sig (plug_piece_labels D insert old new ityped otyped ig og ib ob n m
     x y plug outer_distinct inner_distinct distinct) (root V).
Proof.
  intros occurs shaped no_outer no_inner.
  destruct (slot_descriptor_shaped_origin insert old new V plug distinct occurs shaped)
    as (W & same & origin).
  assert (same_root : root V = root W) by (eapply vertex_slot_descriptor_root; [exact shaped|symmetry; exact same]).
  assert (shaped_w : has_shape W = true) by (rewrite <- !vertex_slot_descriptor_has_shape, same; now rewrite vertex_slot_descriptor_has_shape).
  unfold plug_piece_component_labels, plug_piece_labels. cbn [proj1_sig]. unfold plug_word_labels.
  destruct (existsb (Nat.eqb (root V)) (slot_roots (slot_word insert))).
  - rewrite same_root. apply piece_slot_reference_at_inactive.
    destruct no_inner as [disabled|no_inner]; [now left|right].
    apply shaped_vertex_in_gap_partition with (g := ig) in origin; [|exact shaped_w].
    apply in_app_or in origin as [fixed|active]; [exact fixed|].
    exfalso. apply no_inner. rewrite same_root. now apply in_map.
  - rewrite same_root. apply piece_slot_reference_at_inactive.
    destruct no_outer as [disabled|no_outer]; [now left|right].
    apply shaped_vertex_in_gap_partition with (g := og) in origin; [|exact shaped_w].
    apply in_app_or in origin as [fixed|active]; [exact fixed|].
    exfalso. apply no_outer. rewrite same_root. now apply in_map.
Qed.

Local Lemma map_nodup_injective {A B} (f : A -> B) xs :
  NoDup (map f xs) -> forall a b, In a xs -> In b xs -> f a = f b -> a = b.
Proof.
  induction xs as [|h rest IH]; intros distinct a b a_in b_in same; [contradiction|].
  inversion distinct as [|? ? missing tail]; subst.
  destruct a_in as [<-|a_in], b_in as [<-|b_in]; [reflexivity| | |now apply IH].
  - exfalso. apply missing. rewrite same. now apply in_map.
  - exfalso. apply missing. rewrite <- same. now apply in_map.
Qed.

Lemma gap_roots_nodup T :
  NoDup (tree_vars T) -> NoDup (map (fun entry => root (snd entry)) (gap_vertices T)).
Proof.
  intro distinct. rewrite <- map_map. unfold gap_vertices. rewrite gap_vertices_exact.
  apply (Permutation_NoDup (Permutation_map root (Permutation_sym (word_vertices_exact T)))).
  destruct (tree_root_remainders T) as [unused order].
  apply (NoDup_app_remove_r _ unused), (Permutation_NoDup order distinct).
Qed.

Lemma gap_fixed_root_not_active T g V :
  NoDup (tree_vars T) -> In V (gap_fixed T g) -> ~ In (root V) (map root (gap_factors T g)).
Proof.
  intros distinct fixed [W [same active]]%in_map_iff.
  apply gap_fixed_spec in fixed as (i & outside & _ & away).
  apply gap_factors_spec in active as [inside _].
  assert ((i,V) = (g,W)).
  { eapply (map_nodup_injective (fun entry => root (snd entry)) (gap_vertices T));
      [now apply gap_roots_nodup|exact outside|exact inside|now cbn]. }
  inversion H. contradiction.
Qed.

Lemma vertex_slot_descriptor_retained_root source target V :
  has_shape V = true -> In V source ->
  incl (map vertex_slot_descriptor source) (map vertex_slot_descriptor target) ->
  In (root V) (map root target).
Proof.
  intros shape appears included.
  pose proof (included _ (in_map vertex_slot_descriptor _ _ appears)) as target_has.
  apply in_map_iff in target_has as (W & equal & retained).
  apply in_map_iff. exists W. split; [|exact retained].
  symmetry. now apply vertex_slot_descriptor_root.
Qed.

Local Lemma retained_vertex_fixed_root_from_geometry T g source V :
  NoDup (tree_vars T) -> In V (gap_fixed T g) ->
  Forall (fun W => has_shape W = true) source ->
  incl (map vertex_slot_descriptor source) (map vertex_slot_descriptor (gap_factors T g)) ->
  ~ In (root V) (map root source).
Proof.
  intros distinct fixed shaped retained [W [same occurs]]%in_map_iff.
  apply (gap_fixed_root_not_active T g V distinct fixed).
  rewrite <- same. apply (vertex_slot_descriptor_retained_root source (gap_factors T g) W); auto.
  now apply (proj1 (Forall_forall _ _) shaped).
Qed.

Lemma gap_factors_shaped T g : Forall (fun W => has_shape W = true) (gap_factors T g).
Proof. apply Forall_forall. intros W [inside shape]%gap_factors_spec. exact shape. Qed.

Theorem geometric_fixed_component_reference_independent D insert old new ityped otyped ntyped
    ig og ng ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct
    (outer_layout : ox = false \/ incl (map vertex_slot_descriptor (gap_factors old og))
      (map vertex_slot_descriptor (gap_factors new ng)))
    (inner_layout : iy = false \/ incl (map vertex_slot_descriptor (gap_factors insert ig))
      (map vertex_slot_descriptor (gap_factors new ng))) :
  let canonical := plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
    x y plug outer_distinct inner_distinct distinct in
  let actual := plug_piece_labels D insert old new ityped otyped ig og ib ob n m
    x y plug outer_distinct inner_distinct distinct in
  piece_component_from_labels D new ntyped ng (proj1_sig canonical)
    (proj2 (gap_shapes_use_zero_labels D new ng _ (proj2_sig canonical))) =
  piece_component_from_labels D new ntyped ng (proj1_sig actual)
    (proj2 (gap_shapes_use_zero_labels D new ng _ (proj2_sig actual))).
Proof.
  intros canonical actual. apply piece_component_from_labels_congr.
  intros V fixed.
  assert (shape_and_vertex : has_shape V = true /\ In V (tree_vertices new)).
  { apply gap_fixed_spec in fixed as (i & outside & shape & _).
    split; [exact shape|]. apply (Permutation_in _ (word_vertices_exact new)).
    now apply (gap_vertex_word new i). }
  destruct shape_and_vertex as [shape vertex].
  apply plug_piece_reference_at_unretained; [exact vertex|exact shape| |].
  - destruct outer_layout as [disabled|retained]; [now left|right].
    eapply retained_vertex_fixed_root_from_geometry; eauto using gap_factors_shaped.
  - destruct inner_layout as [disabled|retained]; [now left|right].
    eapply retained_vertex_fixed_root_from_geometry; eauto using gap_factors_shaped.
Qed.

Lemma vertex_slot_pads_target source target (layout : vertex_slot_layout source target) :
  incl (vertex_slot_pads source target layout) target.
Proof.
  induction layout; cbn [vertex_slot_pads].
  - apply incl_refl.
  - apply incl_tl, IHlayout.
  - intros V [<-|pad]; [now left|right; now apply IHlayout].
Qed.

Lemma vertex_slot_block_pads target source prefix suffix order :
  map vertex_slot_descriptor (vertex_slot_pads _ _
    (vertex_slot_layout_block target source prefix suffix order)) = prefix ++ suffix.
Proof.
  revert source prefix suffix order.
  induction target as [|W rest IH]; intros source prefix suffix order.
  - destruct prefix; [|discriminate]. destruct source; [|discriminate].
    destruct suffix; [reflexivity|discriminate].
  - destruct prefix as [|item prefix].
    + destruct source as [|V source].
      * cbn [vertex_slot_layout_block vertex_slot_pads app map].
        rewrite IH. exact order.
      * cbn [vertex_slot_layout_block vertex_slot_pads app]. apply IH.
    + cbn [vertex_slot_layout_block vertex_slot_pads app map].
      rewrite IH. f_equal. now injection order.
Qed.

Definition slot_descriptor_root (item : slot_item) : nat :=
  match item with slot_input X => X | slot_shape _ _ Y _ => Y end.

Lemma slot_descriptor_roots vs :
  map slot_descriptor_root (map vertex_slot_descriptor vs) = map root vs.
Proof.
  rewrite map_map. apply map_ext. now intros [X|P g Y Ts].
Qed.

Lemma gap_factor_roots_nodup T g :
  NoDup (tree_vars T) -> NoDup (map root (gap_factors T g)).
Proof.
  intro distinct. pose proof (gap_roots_nodup T distinct) as all.
  unfold gap_factors. rewrite map_map. revert all.
  generalize (gap_vertices T). intros entries distinct_entries.
  induction entries as [|entry rest IH]; [constructor|].
  cbn [map] in distinct_entries. inversion distinct_entries as [|? ? absent tail]; subst.
  cbn [filter]. destruct (shape_in_gap g entry); [|now apply IH].
  cbn [map]. constructor; [|now apply IH].
  intros [other [same appears]]%in_map_iff.
  apply filter_In in appears as [inside _].
  apply absent. apply in_map_iff. now exists other.
Qed.

Lemma slot_block_pad_root_not_retained target source prefix suffix order :
  NoDup (map root target) ->
  forall V, In V (vertex_slot_pads _ _ (vertex_slot_layout_block target source prefix suffix order)) ->
  ~ In (root V) (map root source).
Proof.
  intros distinct V pad retained.
  pose proof (f_equal (map slot_descriptor_root) order) as combined.
  rewrite !map_app, !slot_descriptor_roots in combined. rewrite combined in distinct.
  pose proof (f_equal (map slot_descriptor_root)
    (vertex_slot_block_pads target source prefix suffix order)) as padding.
  rewrite !map_app, slot_descriptor_roots in padding.
  apply (in_map root) in pad. rewrite padding in pad.
  apply in_app_or in pad as [before|after].
  - eapply slot_roots_disjoint; [exact distinct|exact before|now apply in_or_app; left].
  - apply (NoDup_app_remove_l (map slot_descriptor_root prefix)) in distinct.
    eapply slot_roots_disjoint; eassumption.
Qed.

Theorem vertex_slot_map_labels_agree D left right target ltyped rtyped typed layout f g pf pg :
  (forall V, In V (vertex_slot_pads _ _ layout) -> f (root V) = g (root V)) ->
  forall a, proj1_sig (vertex_slot_map D f left right target ltyped rtyped typed layout pf) a =
            proj1_sig (vertex_slot_map D g left right target ltyped rtyped typed layout pg) a.
Proof.
  intros agrees a. unfold vertex_slot_map. cbn [proj1_sig].
  now apply vertex_slot_padding_labels_agree.
Qed.

Theorem geometric_padding_reference_labels D insert old new ityped otyped
    ig og ng ib ob ox iy n m
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct source prefix suffix
    (order : map vertex_slot_descriptor (gap_factors new ng) =
      prefix ++ map vertex_slot_descriptor source ++ suffix)
    (outer_layout : ox = false \/ incl (map root (gap_factors old og)) (map root source))
    (inner_layout : iy = false \/ incl (map root (gap_factors insert ig)) (map root source))
    V :
  In V (vertex_slot_pads _ _ (vertex_slot_layout_block (gap_factors new ng) source prefix suffix order)) ->
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
     x y plug outer_distinct inner_distinct distinct) (root V) =
  proj1_sig (plug_piece_labels D insert old new ityped otyped ig og ib ob n m
     x y plug outer_distinct inner_distinct distinct) (root V).
Proof.
  intro pad.
  pose proof (vertex_slot_pads_target _ _ _ _ pad) as output.
  pose proof (proj1 (gap_factors_spec new ng V) output) as [annotated shape].
  assert (vertex : In V (tree_vertices new)).
  { apply (Permutation_in _ (word_vertices_exact new)). now apply (gap_vertex_word new ng). }
  assert (outside : ~ In (root V) (map root source)).
  { exact (slot_block_pad_root_not_retained (gap_factors new ng) source prefix suffix order
      (gap_factor_roots_nodup new ng distinct) V pad). }
  apply plug_piece_reference_at_unretained; [exact vertex|exact shape| |].
  - destruct outer_layout as [point|retained]; [now left|right]. auto.
  - destruct inner_layout as [point|retained]; [now left|right]. auto.
Qed.

Theorem vertex_slot_nu_labels_agree D left right target ltyped rtyped typed layout f g pf pg n z :
  (forall V, In V (vertex_slot_pads _ _ layout) -> f (root V) = g (root V)) ->
  nu_equal (tensor_product (vertex_complexes D target typed)) n
    (vertex_slot_nu D f left right target ltyped rtyped typed layout pf n z)
    (vertex_slot_nu D g left right target ltyped rtyped typed layout pg n z).
Proof.
  intros agrees i s test. unfold vertex_slot_nu, transport_nu.
  cbn [proj1_sig]. rewrite !row_map_table. apply row_test_agree.
  intro a. now rewrite (vertex_slot_map_labels_agree D left right target
    ltyped rtyped typed layout f g pf pg agrees a).
Qed.

Local Lemma slot_block_contains_retained source target prefix suffix :
  map vertex_slot_descriptor target = prefix ++ map vertex_slot_descriptor source ++ suffix ->
  incl (map vertex_slot_descriptor source) (map vertex_slot_descriptor target).
Proof. intros -> v retained. apply in_or_app. right. now apply in_or_app; left. Qed.

Local Lemma slot_descriptor_incl_root source target :
  incl (map vertex_slot_descriptor source) (map vertex_slot_descriptor target) ->
  incl (map root source) (map root target).
Proof.
  intro descriptors. rewrite <- !slot_descriptor_roots.
  now apply incl_map.
Qed.

Theorem geometric_vertex_slot_reference_independent D insert old new ityped otyped ntyped
    ig og ng ib ob nb ox iy n m k
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib m)
    plug outer_distinct inner_distinct distinct left right ltyped rtyped prefix suffix
    (order : map vertex_slot_descriptor (gap_factors new ng) =
      prefix ++ map vertex_slot_descriptor (left ++ right) ++ suffix)
    (outer_layout : ox = false \/ incl (map vertex_slot_descriptor (gap_factors old og))
      (map vertex_slot_descriptor (left ++ right)))
    (inner_layout : iy = false \/ incl (map vertex_slot_descriptor (gap_factors insert ig))
      (map vertex_slot_descriptor (left ++ right)))
    (z : nu (tensor_complex (tensor_product (vertex_complexes D left ltyped))
                            (tensor_product (vertex_complexes D right rtyped))) k) :
  let canonical := plug_piece_component_labels D insert old new ityped otyped ig og ib ob ox iy n m
    x y plug outer_distinct inner_distinct distinct in
  let actual := plug_piece_labels D insert old new ityped otyped ig og ib ob n m
    x y plug outer_distinct inner_distinct distinct in
  let layout := vertex_slot_layout_block (gap_factors new ng) (left ++ right) prefix suffix order in
  let action := fun labels =>
    let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
    (piece_component_from_labels D new ntyped ng _ (proj2 choices),
     vertex_slot_nu D (proj1_sig labels) left right (gap_factors new ng) ltyped rtyped
       (gap_factors_typed D new ng ntyped) layout (proj1 choices) k z) in
  piece_cell_equal D new ntyped ng nb k (action canonical) (action actual).
Proof.
  intros canonical actual layout action. split.
  - unfold action. cbn [fst].
    apply (geometric_fixed_component_reference_independent D insert old new ityped otyped ntyped
      ig og ng ib ob ox iy n m x y plug outer_distinct inner_distinct distinct).
    + destruct outer_layout as [point|included]; [now left|right].
      eapply incl_tran; [exact included|exact (slot_block_contains_retained (left ++ right) (gap_factors new ng) prefix suffix order)].
    + destruct inner_layout as [point|included]; [now left|right].
      eapply incl_tran; [exact included|exact (slot_block_contains_retained (left ++ right) (gap_factors new ng) prefix suffix order)].
  - unfold action. cbn [snd]. apply vertex_slot_nu_labels_agree.
    intros V pad.
    eapply geometric_padding_reference_labels; [| |exact pad].
    + destruct outer_layout as [point|included]; [now left|right; now apply slot_descriptor_incl_root].
    + destruct inner_layout as [point|included]; [now left|right; now apply slot_descriptor_incl_root].
Qed.

Theorem plug_outer_fixed_point_labels_congr D insert old new ityped otyped ig og ib ob n
    (x : piece_cells D old otyped og ob n) (y y' : piece_cells D insert ityped ig ib 0)
    plug outer_distinct inner_distinct distinct :
  piece_cell_equal D insert ityped ig ib 0 y y' ->
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob true false n 0
    x y plug outer_distinct inner_distinct distinct) =
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob true false n 0
    x y' plug outer_distinct inner_distinct distinct).
Proof.
  intro equal.
  unfold plug_piece_component_labels, piece_slot_reference, plug_piece_labels.
  cbn [proj1_sig].
  unfold piece_labels_at_root. rewrite !piece_point_face_labels.
  now rewrite (piece_point_labels_equal D insert ityped ig ib y y' equal).
Qed.

Theorem plug_inner_fixed_point_labels_congr D insert old new ityped otyped ig og ib ob n
    (x x' : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    plug outer_distinct inner_distinct distinct :
  piece_cell_equal D old otyped og ob 0 x x' ->
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob false true 0 n
    x y plug outer_distinct inner_distinct distinct) =
  proj1_sig (plug_piece_component_labels D insert old new ityped otyped ig og ib ob false true 0 n
    x' y plug outer_distinct inner_distinct distinct).
Proof.
  intro equal.
  unfold plug_piece_component_labels, piece_slot_reference, plug_piece_labels.
  cbn [proj1_sig].
  unfold piece_labels_at_root. rewrite !piece_point_face_labels.
  now rewrite (piece_point_labels_equal D old otyped og ob x x' equal).
Qed.

Theorem plug_outer_fixed_point_congr D insert old new ityped otyped ntyped ig og ng ib ob nb n
    (x : piece_cells D old otyped og ob n) (y y' : piece_cells D insert ityped ig ib 0)
    plug outer_distinct inner_distinct distinct layout :
  piece_cell_equal D insert ityped ig ib 0 y y' ->
  piece_cell_equal D new ntyped ng nb n
    (plug_piece_outer_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x y plug outer_distinct inner_distinct distinct layout)
    (plug_piece_outer_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x y' plug outer_distinct inner_distinct distinct layout).
Proof.
  intro equal.
  pose proof (plug_outer_fixed_point_labels_congr D insert old new ityped otyped ig og ib ob n
    x y y' plug outer_distinct inner_distinct distinct equal) as labels.
  unfold plug_piece_outer_cell. split; cbn [fst snd].
  - apply piece_component_from_labels_congr. intros. now rewrite labels.
  - apply vertex_slot_nu_labels_agree. intros. now rewrite labels.
Qed.

Theorem plug_inner_fixed_point_congr D insert old new ityped otyped ntyped ig og ng ib ob nb n
    (x x' : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    plug outer_distinct inner_distinct distinct layout :
  piece_cell_equal D old otyped og ob 0 x x' ->
  piece_cell_equal D new ntyped ng nb n
    (plug_piece_inner_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x y plug outer_distinct inner_distinct distinct layout)
    (plug_piece_inner_cell D insert old new ityped otyped ntyped ig og ng ib ob nb n
      x' y plug outer_distinct inner_distinct distinct layout).
Proof.
  intro equal.
  pose proof (plug_inner_fixed_point_labels_congr D insert old new ityped otyped ig og ib ob n
    x x' y plug outer_distinct inner_distinct distinct equal) as labels.
  unfold plug_piece_inner_cell. split; cbn [fst snd].
  - apply piece_component_from_labels_congr. intros. now rewrite labels.
  - apply vertex_slot_nu_labels_agree. intros. now rewrite labels.
Qed.
