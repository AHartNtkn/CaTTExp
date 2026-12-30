(* A fixed component and tensor basis element determine every retained label. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import GeneratorWord KernelPieces PieceGapLabels.
From CaTTExp.FreeStructure Require Import DirectedComplex PlanarPieces.

Local Lemma map_equal_at {A B} (f h : A -> B) xs y :
  map f xs = map h xs -> In y xs -> f y = h y.
Proof.
  induction xs as [|x xs IH]; [now intros _ []|].
  intros same [<-|inside]; injection same as head tail; auto.
Qed.

Theorem realized_vertex_labels_determined D T (typed : planar D T) g label label' fixed active :
  vertex_assignment T label -> vertex_assignment T label' ->
  realizes_piece_labels D T typed g label fixed active ->
  realizes_piece_labels D T typed g label' fixed active ->
  forall V, In V (tree_vertices T) -> label (root V) = label' (root V).
Proof.
  intros valid valid' [fixed_names active_names] [fixed_names' active_names'] V occurs.
  pose proof (Permutation_in V (Permutation_sym (word_vertices_exact T)) occurs) as word_occur.
  rewrite <- (gap_vertices_exact 0 (input_word T)) in word_occur.
  apply in_map_iff in word_occur as ([i W] & equal & positioned).
  cbn [snd] in equal. subst W.
  destruct (has_shape V) eqn:shape.
  - destruct (Nat.eq_dec i g) as [->|different].
    + apply (map_equal_at (fun V => label (root V)) (fun V => label' (root V)) (gap_factors T g)).
      * now rewrite <- active_names, <- active_names'.
      * apply gap_factors_spec. now split.
    + apply (map_equal_at (fun V => label (root V)) (fun V => label' (root V)) (gap_fixed T g)).
      * now rewrite <- fixed_names, <- fixed_names'.
      * apply gap_fixed_spec. now exists i.
  - destruct (shapeless_vertex_name D V (gap_vertex_typed D T i V typed positioned) shape)
      as (c & one & _).
    specialize (valid V occurs). specialize (valid' V occurs).
    rewrite one in valid, valid'. destruct valid as [same|[]]. destruct valid' as [same'|[]].
    congruence.
Qed.

Theorem realized_generator_determined D T (typed : planar D T) g label label' fixed active :
  vertex_assignment T label -> vertex_assignment T label' ->
  realizes_piece_labels D T typed g label fixed active ->
  realizes_piece_labels D T typed g label' fixed active ->
  relabel label T = relabel label' T.
Proof.
  intros left right left_rep right_rep. apply relabel_agrees.
  exact (realized_vertex_labels_determined D T typed g label label' fixed active left right left_rep right_rep).
Qed.

Definition piece_components_eq_dec D T (typed : planar D T) g :
  forall f h : piece_components D T typed g, {f = h} + {f <> h}.
Proof.
  intros f h.
  pose (names := fixed_basis_names D (gap_fixed T g) (gap_fixed_typed D T g typed)).
  destruct (list_eq_dec Nat.eq_dec (names f) (names h)) as [same|different].
  - left. now apply (fixed_basis_names_injective D (gap_fixed T g) (gap_fixed_typed D T g typed)).
  - right. intros ->. contradiction.
Defined.

(* Keep the fixed component together with the active tensor basis element. *)
Definition generator_realizes_piece D T (typed : planar D T) g G fixed active : Prop :=
  exists label, vertex_assignment T label /\ assignment_gap D T g label /\
    realizes_piece_labels D T typed g label fixed active /\ relabel label T = G.

Theorem generator_realization_facts D T (typed : planar D T) g G fixed active :
  generator_realizes_piece D T typed g G fixed active ->
  generator_labels T G /\ stands D g 0 G /\ dc_degree active = degree D G.
Proof.
  intros (label & assigned & fits & realizes & <-).
  split; [now apply relabel_generator|].
  split; [now apply (proj2 (stands_assignment_gap D T g label typed assigned))|].
  rewrite relabel_degree. now apply (piece_labels_degree D T typed g label fixed).
Qed.

Theorem generator_realization_iff D T (typed : planar D T) g G :
  NoDup (tree_vars T) ->
  (generator_labels T G /\ stands D g 0 G <->
   exists fixed active, generator_realizes_piece D T typed g G fixed active).
Proof.
  intros distinct. split.
  - intros [labels stands_G].
    destruct (generator_gap_decomposition D T typed g G distinct labels stands_G)
      as (label & fixed & active & same & assigned & fits & realizes & _).
    exists fixed, active, label. split; [exact assigned|].
    split; [exact fits|]. now split.
  - intros (fixed & active & realizes).
    destruct (generator_realization_facts D T typed g G fixed active realizes) as (labels & stands_G & _).
    now split.
Qed.

Theorem connected_piece_generator_realization D xs T S (ambient : planar D T)
    (typed : planar D S) g G :
  Permutation (tree_vars T) xs -> NoDup xs -> connected_subtree S T ->
  (piece D xs G (tree_inputs S) (root S) /\ stands D g 0 G <->
   exists fixed active, generator_realizes_piece D S typed g G fixed active).
Proof.
  intros names distinct support.
  rewrite (piece_on_connected_subtree D xs T S G ambient names distinct support).
  apply generator_realization_iff. now apply (connected_subtree_survivors_nodup S T xs).
Qed.

Local Lemma relabel_recovers_names T label label' :
  relabel label T = relabel label' T ->
  forall V, In V (tree_vertices T) -> label (root V) = label' (root V).
Proof.
  induction T as [X|P h Y Ts IH] using nested_tree_ind; intros same V occurs.
  - contradiction.
  - cbn [relabel] in same. injection same as root_eq child_eq.
    destruct occurs as [<-|inside]; [exact root_eq|].
    apply in_flat_map in inside as (U & child & contains).
    rewrite Forall_forall in IH.
    exact (IH U child (map_equal_at _ _ _ U child_eq child) V contains).
Qed.

Local Lemma label_maps_respect_assignment T (label label' : nat -> nat) keep :
  (forall V, In V (tree_vertices T) -> label (root V) = label' (root V)) ->
  map (fun V => label (root V)) (map snd (filter keep (gap_vertices T))) =
  map (fun V => label' (root V)) (map snd (filter keep (gap_vertices T))).
Proof.
  intros agrees. apply map_ext_in. intros V seen. apply agrees.
  apply in_map_iff in seen as ([i W] & equal & kept). cbn [snd] in equal. subst W.
  apply filter_In in kept as [inside _].
  exact (Permutation_in V (word_vertices_exact T) (gap_vertex_word T i V inside)).
Qed.

Theorem generator_realization_unique_pair D T (typed : planar D T) g G fixed active fixed' active' :
  generator_realizes_piece D T typed g G fixed active ->
  generator_realizes_piece D T typed g G fixed' active' ->
  fixed = fixed' /\ active = active'.
Proof.
  intros (label & _ & _ & first & same) (label' & _ & _ & second & same').
  apply (realized_bases_determined D T typed g label); [exact first|].
  assert (agrees : forall V, In V (tree_vertices T) -> label' (root V) = label (root V)).
  { apply relabel_recovers_names. now rewrite same, same'. }
  destruct second as [fixed_names active_names]. split.
  - rewrite fixed_names. apply label_maps_respect_assignment, agrees.
  - rewrite active_names. apply label_maps_respect_assignment, agrees.
Qed.

Theorem generator_realization_unique_generator D T (typed : planar D T) g G G' fixed active :
  generator_realizes_piece D T typed g G fixed active ->
  generator_realizes_piece D T typed g G' fixed active ->
  G = G'.
Proof.
  intros (label & assigned & _ & first & <-) (label' & assigned' & _ & second & <-).
  exact (realized_generator_determined D T typed g label label' fixed active assigned assigned' first second).
Qed.

Definition piece_basis_generator D T (typed : planar D T) g fixed active : gcell :=
  relabel (piece_label_assignment D T typed g fixed active) T.

Theorem piece_basis_generator_spec D T (typed : planar D T) g fixed active :
  NoDup (tree_vars T) ->
  generator_realizes_piece D T typed g (piece_basis_generator D T typed g fixed active) fixed active.
Proof.
  intros distinct. unfold piece_basis_generator, generator_realizes_piece.
  exists (piece_label_assignment D T typed g fixed active).
  destruct (piece_label_assignment_spec D T typed g fixed active distinct) as (assigned & fits & realizes).
  split; [exact assigned|].
  split; [exact fits|].
  now split.
Qed.

Definition piece_basis_chain D T (typed : planar D T) g fixed
    (chain : list (dc_basis (piece_complex D T typed g))) : list gcell :=
  map (piece_basis_generator D T typed g fixed) chain.

Theorem piece_basis_chain_spec D T (typed : planar D T) g fixed chain :
  NoDup (tree_vars T) ->
  Forall2 (fun active G => generator_realizes_piece D T typed g G fixed active)
    chain (piece_basis_chain D T typed g fixed chain).
Proof.
  intros distinct. unfold piece_basis_chain.
  induction chain; constructor; [now apply piece_basis_generator_spec|assumption].
Qed.

Theorem piece_basis_realization D T (typed : planar D T) g fixed active :
  NoDup (tree_vars T) ->
  exists! G, generator_realizes_piece D T typed g G fixed active.
Proof.
  intros distinct.
  pose proof (piece_basis_generator_spec D T typed g fixed active distinct) as valid.
  exists (piece_basis_generator D T typed g fixed active). split; [exact valid|].
  intros G other. exact (generator_realization_unique_generator D T typed g _ _ fixed active valid other).
Qed.

Theorem generator_basis_realization D T (typed : planar D T) g G :
  NoDup (tree_vars T) -> generator_labels T G -> stands D g 0 G ->
  exists! pair : (piece_components D T typed g * dc_basis (piece_complex D T typed g))%type,
    generator_realizes_piece D T typed g G (fst pair) (snd pair).
Proof.
  intros distinct labels stands_G.
  destruct (proj1 (generator_realization_iff D T typed g G distinct) (conj labels stands_G))
    as (fixed & active & valid).
  exists (fixed, active). split; [exact valid|].
  intros [fixed' active'] other. cbn [fst snd] in other.
  destruct (generator_realization_unique_pair D T typed g G fixed active fixed' active' valid other)
    as [-> ->]. reflexivity.
Qed.
