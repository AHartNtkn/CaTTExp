(* The labels in a planar word, partitioned into fixed and active factors. *)
From Stdlib Require Import Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import PastingOrder.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex PlanarPieces.

Definition vertex_assignment T (label : nat -> nat) : Prop :=
  forall V, In V (tree_vertices T) -> In (label (root V)) (vertex_variables V).

Definition assignment_gap D T g (label : nat -> nat) : Prop :=
  forall i V, In (i, V) (gap_vertices T) -> i = g \/ levels (D (label (root V))) = 0.

Fixpoint fixed_basis_names D vs : forall typed,
    fixed_basis (vertex_complexes D vs typed) -> list nat :=
  match vs as vs return forall typed, fixed_basis (vertex_complexes D vs typed) -> list nat with
  | [] => fun _ _ => []
  | V :: vs => fun typed a =>
      vertex_basis_name D V (Forall_inv typed) (proj1_sig (fst a)) ::
      fixed_basis_names D vs (Forall_inv_tail typed) (snd a)
  end.

Theorem fixed_basis_names_spec D vs typed a :
  Forall2 (fun c V => In c (vertex_variables V) /\ levels (D c) = 0)
    (fixed_basis_names D vs typed a) vs.
Proof.
  revert typed a. induction vs as [|V vs IH]; intros typed a.
  - constructor.
  - cbn [fixed_basis_names]. constructor.
    + split.
      * apply vertex_basis_declared.
      * rewrite <- vertex_basis_degree. exact (proj2_sig (fst a)).
    + apply IH.
Qed.

Local Lemma vertex_basis_from_name D V (typed : vertex_globular D V) c :
  In c (vertex_variables V) ->
  exists a : dc_basis (vertex_complex D V typed), vertex_basis_name D V typed a = c.
Proof.
  destruct V as [|P g Y Ts]; [contradiction|].
  cbn [vertex_variables vertex_complex vertex_basis_name].
  intros inside. destruct (basis_lookup_present _ _ inside) as (a & _ & name). now exists a.
Qed.

Local Lemma tensor_basis_from_names D vs typed labels :
  Forall2 (fun c V => In c (vertex_variables V)) labels vs ->
  exists a : dc_basis (tensor_product (vertex_complexes D vs typed)),
    tensor_basis_names D vs typed a = labels.
Proof.
  intros aligned. revert typed. induction aligned as [|c V labels vs member _ IH]; intros typed.
  - now exists tt.
  - destruct (vertex_basis_from_name D V (Forall_inv typed) c member) as (head & head_name).
    destruct (IH (Forall_inv_tail typed)) as (tail & tail_names).
    exists (head, tail). cbn [tensor_basis_names fst snd]. now rewrite head_name, tail_names.
Qed.

Local Lemma fixed_basis_from_names D vs typed labels :
  Forall2 (fun c V => In c (vertex_variables V) /\ levels (D c) = 0) labels vs ->
  exists a : fixed_basis (vertex_complexes D vs typed), fixed_basis_names D vs typed a = labels.
Proof.
  intros aligned. revert typed. induction aligned as [|c V labels vs [member zero] _ IH]; intros typed.
  - now exists tt.
  - destruct (vertex_basis_from_name D V (Forall_inv typed) c member) as (head & head_name).
    destruct (IH (Forall_inv_tail typed)) as (tail & tail_names).
    assert (degree_zero : dc_degree head = 0) by now rewrite vertex_basis_degree, head_name.
    exists (exist _ head degree_zero, tail). cbn [fixed_basis_names fst snd proj1_sig].
    now rewrite head_name, tail_names.
Qed.

Definition realizes_piece_labels D T (typed : planar D T) g (label : nat -> nat)
    (fixed : piece_components D T typed g) (active : dc_basis (piece_complex D T typed g)) : Prop :=
  fixed_basis_names D (gap_fixed T g) (gap_fixed_typed D T g typed) fixed =
    map (fun V => label (root V)) (gap_fixed T g) /\
  piece_basis_names D T typed g active = map (fun V => label (root V)) (gap_factors T g).

Local Lemma forall2_map_left {A B} (R : A -> B -> Prop) (f : B -> A) vs :
  (forall V, In V vs -> R (f V) V) -> Forall2 R (map f vs) vs.
Proof.
  induction vs as [|V vs IH]; intros all; cbn [map]; constructor.
  - apply all. now left.
  - apply IH. intros W inside. apply all. now right.
Qed.

Local Lemma vertex_at_gap T i V :
  In (i,V) (gap_vertices T) -> In V (tree_vertices T).
Proof.
  intros seen. apply gap_vertex_word in seen.
  exact (Permutation_in V (word_vertices_exact T) seen).
Qed.

Theorem split_piece_labels D T (typed : planar D T) g label :
  vertex_assignment T label -> assignment_gap D T g label ->
  exists (fixed : piece_components D T typed g) (active : dc_basis (piece_complex D T typed g)),
    realizes_piece_labels D T typed g label fixed active.
Proof.
  intros labels fits.
  assert (fixed_names : Forall2 (fun c V => In c (vertex_variables V) /\ levels (D c) = 0)
    (map (fun V => label (root V)) (gap_fixed T g)) (gap_fixed T g)).
  { apply forall2_map_left. intros V seen. apply gap_fixed_spec in seen as (i & inside & _ & different).
    split; [apply labels; eapply vertex_at_gap; eassumption|].
    destruct (fits i V inside) as [same|zero]; [contradiction|exact zero]. }
  assert (active_names : Forall2 (fun c V => In c (vertex_variables V))
    (map (fun V => label (root V)) (gap_factors T g)) (gap_factors T g)).
  { apply forall2_map_left. intros V seen. apply gap_factors_spec in seen as [inside _].
    apply labels. now apply (vertex_at_gap T g). }
  destruct (fixed_basis_from_names D _ (gap_fixed_typed D T g typed) _ fixed_names)
    as (fixed & fixed_eq).
  destruct (tensor_basis_from_names D _ (gap_factors_typed D T g typed) _ active_names)
    as (active & active_eq).
  exists fixed, active. now split.
Qed.

Definition labels_fit_gap D g : list nat -> list (nat * tree) -> Prop :=
  Forall2 (fun c p => In c (vertex_variables (snd p)) /\ (fst p = g \/ levels (D c) = 0)).

Definition select_vertex_labels (keep : nat * tree -> bool) entries labels : list nat :=
  map snd (filter (fun p => keep (fst p)) (combine entries labels)).

Local Lemma selected_mapped_labels keep f entries :
  select_vertex_labels keep entries (map f entries) = map f (filter keep entries).
Proof.
  unfold select_vertex_labels. induction entries as [|p entries IH]; [reflexivity|].
  cbn [map combine filter fst]. destruct (keep p); cbn [map snd]; now rewrite IH.
Qed.

Lemma shapeless_vertex_name D V :
  vertex_globular D V -> has_shape V = false ->
  exists c, vertex_variables V = [c] /\ levels (D c) = 0.
Proof.
  destruct V as [|[c [|pair rest]] g Y Ts]; cbn [vertex_globular has_shape]; try contradiction; try discriminate.
  intros typed _. inversion typed as [A x Ps declaration _]; subst.
  exists c. split; [reflexivity|now rewrite declaration].
Qed.

Local Fixpoint merged_names g (entries : list (nat * tree)) (fixed active : list nat) : list nat :=
  match entries with
  | [] => []
  | (i, V) :: entries =>
      if has_shape V then
        if i =? g then hd 0 active :: merged_names g entries fixed (tl active)
        else hd 0 fixed :: merged_names g entries (tl fixed) active
      else hd 0 (vertex_variables V) :: merged_names g entries fixed active
  end.

Local Lemma merge_names D g entries fixed active :
  (forall i V, In (i,V) entries -> vertex_globular D V) ->
  Forall2 (fun c V => In c (vertex_variables V) /\ levels (D c) = 0)
    fixed (map snd (filter (shape_outside_gap g) entries)) ->
  Forall2 (fun c V => In c (vertex_variables V))
    active (map snd (filter (shape_in_gap g) entries)) ->
  let labels := merged_names g entries fixed active in
  labels_fit_gap D g labels entries /\
    select_vertex_labels (shape_outside_gap g) entries labels = fixed /\
    select_vertex_labels (shape_in_gap g) entries labels = active.
Proof.
  revert fixed active. induction entries as [|[i V] entries IH]; intros fixed active typed out inside.
  - inversion out; subst. inversion inside; subst.
    repeat split. constructor.
  - assert (children : forall j W, In (j,W) entries -> vertex_globular D W).
    { intros j W seen. apply (typed j W). now right. }
    assert (here : vertex_globular D V) by (apply (typed i V); now left).
    destruct (has_shape V) eqn:shape.
    + destruct (i =? g) eqn:equal.
      * assert (kept : shape_in_gap g (i,V) = true).
        { unfold shape_in_gap. cbn [fst snd]. now rewrite shape, equal. }
        assert (dropped : shape_outside_gap g (i,V) = false).
        { unfold shape_outside_gap. cbn [fst snd]. now rewrite shape, equal. }
        cbn [filter] in inside, out. rewrite kept in inside. rewrite dropped in out.
        cbn [map snd] in inside. inversion inside as [|c W active' vs member rest]; subst.
        destruct (IH _ _ children out rest) as (valid & keep_out & keep_in).
        cbn [merged_names]. rewrite shape, equal. cbn [hd tl]. split.
        -- constructor; [|exact valid]. split; [exact member|left; now apply Nat.eqb_eq].
        -- unfold select_vertex_labels in *. cbn [combine filter fst].
           rewrite dropped, kept. cbn [map snd]. now rewrite keep_out, keep_in.
      * assert (kept : shape_outside_gap g (i,V) = true).
        { unfold shape_outside_gap. cbn [fst snd]. now rewrite shape, equal. }
        assert (dropped : shape_in_gap g (i,V) = false).
        { unfold shape_in_gap. cbn [fst snd]. now rewrite shape, equal. }
        cbn [filter] in inside, out. rewrite dropped in inside. rewrite kept in out.
        cbn [map snd] in out. inversion out as [|c W fixed' vs [member zero] rest]; subst.
        destruct (IH _ _ children rest inside) as (valid & keep_out & keep_in).
        cbn [merged_names]. rewrite shape, equal. cbn [hd tl]. split.
        -- constructor; [now split; [exact member|right]|exact valid].
        -- unfold select_vertex_labels in *. cbn [combine filter fst].
           rewrite dropped, kept. cbn [map snd]. now rewrite keep_out, keep_in.
    + assert (dropped_in : shape_in_gap g (i,V) = false).
      { unfold shape_in_gap. cbn [snd]. now rewrite shape. }
      assert (dropped_out : shape_outside_gap g (i,V) = false).
      { unfold shape_outside_gap. cbn [snd]. now rewrite shape. }
      cbn [filter] in inside, out. rewrite dropped_in in inside. rewrite dropped_out in out.
      destruct (shapeless_vertex_name D V here shape) as (c & name & zero).
      destruct (IH _ _ children out inside) as (valid & keep_out & keep_in).
      cbn [merged_names]. rewrite shape, name. cbn [hd]. split.
      * constructor; [|exact valid]. split; [cbn [snd]; rewrite name; now left|now right].
      * unfold select_vertex_labels in *. cbn [combine filter fst].
        now rewrite dropped_in, dropped_out.
Qed.

Local Fixpoint indexed_assignment {A} (key : A -> nat) entries labels x :=
  match entries, labels with
  | p :: entries, c :: labels => if x =? key p then c else indexed_assignment key entries labels x
  | _, _ => 0
  end.

Local Lemma indexed_labels {A} (key : A -> nat) entries labels :
  NoDup (map key entries) -> length labels = length entries ->
  map (fun p => indexed_assignment key entries labels (key p)) entries = labels.
Proof.
  revert labels. induction entries as [|p entries IH]; intros [|c labels] distinct size; try discriminate.
  - reflexivity.
  - cbn [map] in distinct. apply NoDup_cons_iff in distinct as [absent tail].
    cbn [length] in size. injection size as size.
    specialize (IH labels tail size).
    cbn [map indexed_assignment]. rewrite Nat.eqb_refl. f_equal.
    transitivity (map (fun q => indexed_assignment key entries labels (key q)) entries);
      [|exact IH].
    apply map_ext_in. intros q member.
    assert (different : (key q =? key p) = false).
    { apply Nat.eqb_neq. intros same. apply absent. rewrite <- same. now apply in_map. }
    now rewrite different.
Qed.

Local Lemma forall2_mapped_entry {A B} (P : A -> B -> Prop) (f : B -> A) entries :
  Forall2 P (map f entries) entries -> forall p, In p entries -> P (f p) p.
Proof.
  induction entries as [|p entries IH]; [now intros _ q []|].
  intros aligned q [<-|inside]; inversion aligned; subst; auto.
Qed.

Lemma gap_roots_nodup T :
  NoDup (tree_vars T) ->
  NoDup (map (fun iv => root (snd iv)) (gap_vertices T)).
Proof.
  intros distinct. rewrite <- map_map. unfold gap_vertices.
  rewrite gap_vertices_exact.
  apply (Permutation_NoDup (l := map root (tree_vertices T))); [|now apply vertex_roots_nodup].
  apply Permutation_map, Permutation_sym, word_vertices_exact.
Qed.

Definition piece_label_assignment D T (typed : planar D T) g fixed active : nat -> nat :=
  indexed_assignment (fun p => root (snd p)) (gap_vertices T)
    (merged_names g (gap_vertices T)
      (fixed_basis_names D (gap_fixed T g) (gap_fixed_typed D T g typed) fixed)
      (piece_basis_names D T typed g active)).

Theorem piece_label_assignment_spec D T (typed : planar D T) g fixed active :
  NoDup (tree_vars T) ->
  let label := piece_label_assignment D T typed g fixed active in
  vertex_assignment T label /\ assignment_gap D T g label /\
    realizes_piece_labels D T typed g label fixed active.
Proof.
  intros distinct.
  pose proof (fixed_basis_names_spec D _ (gap_fixed_typed D T g typed) fixed) as out.
  pose proof (tensor_basis_names_spec D _ (gap_factors_typed D T g typed) active) as inside.
  assert (typed_entries : forall i V, In (i,V) (gap_vertices T) -> vertex_globular D V)
    by (intros i V seen; now apply (gap_vertex_typed D T i)).
  destruct (merge_names D g _ _ _ typed_entries out inside) as (fits & chose_out & chose_in).
  pose proof (gap_roots_nodup T distinct) as distinct_keys.
  pose proof (indexed_labels _ _ _ distinct_keys (Forall2_length fits)) as assigned.
  lazymatch type of assigned with _ = ?labels =>
    change (map (fun p => piece_label_assignment D T typed g fixed active (root (snd p)))
      (gap_vertices T) = labels) in assigned
  end.
  rewrite <- assigned in fits, chose_out, chose_in.
  set (label := piece_label_assignment D T typed g fixed active) in *.
  assert (chosen : forall i V, In (i,V) (gap_vertices T) ->
    In (label (root V)) (vertex_variables V) /\ (i = g \/ levels (D (label (root V))) = 0)).
  { intros i V present. exact (forall2_mapped_entry _ _ _ fits (i,V) present). }
  split.
  - intros V present.
    apply (Permutation_in V (Permutation_sym (word_vertices_exact T))) in present.
    rewrite <- (gap_vertices_exact 0 (input_word T)) in present.
    apply in_map_iff in present as ([i W] & <- & belongs).
    exact (proj1 (chosen i W belongs)).
  - split.
    + intros i V present. now apply chosen.
    + unfold realizes_piece_labels, gap_fixed, gap_factors, piece_basis_names.
      rewrite !selected_mapped_labels in chose_out, chose_in. rewrite !map_map.
      split; [exact (eq_sym chose_out)|exact (eq_sym chose_in)].
Qed.

Theorem merge_piece_labels D T (typed : planar D T) g fixed active :
  NoDup (tree_vars T) ->
  exists label, vertex_assignment T label /\ assignment_gap D T g label /\
    realizes_piece_labels D T typed g label fixed active.
Proof.
  intros distinct. exists (piece_label_assignment D T typed g fixed active).
  now apply piece_label_assignment_spec.
Qed.

Definition assignment_degree D T (label : nat -> nat) : nat :=
  fold_right (fun V n => levels (D (label (root V))) + n) 0 (tree_vertices T).

Local Lemma permutation_sum {A} (f : A -> nat) xs ys :
  Permutation xs ys ->
  fold_right (fun a n => f a + n) 0 xs = fold_right (fun a n => f a + n) 0 ys.
Proof. induction 1; cbn [fold_right]; lia. Qed.

Local Lemma inactive_label_degree D g i V c :
  vertex_globular D V -> In c (vertex_variables V) ->
  (i = g \/ levels (D c) = 0) ->
  shape_in_gap g (i,V) = false -> levels (D c) = 0.
Proof.
  intros typed name fits in_gap.
  destruct (has_shape V) eqn:shape.
  - destruct fits as [same|zero]; [|exact zero].
    unfold shape_in_gap in in_gap. cbn [fst snd] in in_gap.
    now rewrite shape, same, Nat.eqb_refl in in_gap.
  - destruct (shapeless_vertex_name D V typed shape) as (only & names & zero).
    rewrite names in name. destruct name as [->|[]]. exact zero.
Qed.

Theorem inactive_vertex_degree D T (typed : planar D T) g label i V :
  vertex_assignment T label -> assignment_gap D T g label ->
  In (i,V) (gap_vertices T) -> shape_in_gap g (i,V) = false ->
  levels (D (label (root V))) = 0.
Proof.
  intros assigned fits inside inactive. eapply inactive_label_degree; [| | |exact inactive].
  - now apply (gap_vertex_typed D T i).
  - apply assigned. now apply (vertex_at_gap T i).
  - now apply fits.
Qed.

Local Lemma kept_sum D g label entries :
  (forall i V, In (i,V) entries ->
    vertex_globular D V /\ In (label (root V)) (vertex_variables V) /\
    (i = g \/ levels (D (label (root V))) = 0)) ->
  fold_right (fun p n => levels (D (label (root (snd p)))) + n) 0 (filter (shape_in_gap g) entries) =
  fold_right (fun p n => levels (D (label (root (snd p)))) + n) 0 entries.
Proof.
  induction entries as [|[i V] entries IH]; intros all; [reflexivity|].
  assert (tail : forall j W, In (j,W) entries ->
    vertex_globular D W /\ In (label (root W)) (vertex_variables W) /\
    (j = g \/ levels (D (label (root W))) = 0))
    by (intros j W seen; apply (all j W); now right).
  cbn [filter]. destruct (shape_in_gap g (i,V)) eqn:in_gap.
  - cbn [fold_right]. now rewrite IH.
  - destruct (all i V (or_introl eq_refl)) as (typed & name & fits).
    pose proof (inactive_label_degree D g i V _ typed name fits in_gap) as zero.
    cbn [fold_right snd]. now rewrite zero, IH.
Qed.

Local Lemma fold_right_map_eq {A B C} (f : B -> C -> C) (h : A -> B) z xs :
  fold_right f z (map h xs) = fold_right (fun x acc => f (h x) acc) z xs.
Proof. induction xs as [|x xs IH]; cbn [map fold_right]; [reflexivity|now rewrite IH]. Qed.

Theorem piece_labels_degree D T (typed : planar D T) g label fixed active :
  vertex_assignment T label -> assignment_gap D T g label ->
  realizes_piece_labels D T typed g label fixed active ->
  dc_degree active = assignment_degree D T label.
Proof.
  intros labels fits [_ active_names].
  pose proof (tensor_basis_names_degree D _ (gap_factors_typed D T g typed) active) as degree.
  change (dc_degree active = fold_right (fun c n => levels (D c) + n) 0
    (piece_basis_names D T typed g active)) in degree.
  rewrite active_names in degree. unfold gap_factors in degree.
  rewrite !fold_right_map_eq in degree. rewrite degree.
  rewrite kept_sum.
  - unfold assignment_degree. rewrite <- (permutation_sum _ _ _ (word_vertices_exact T)).
    rewrite <- (gap_vertices_exact 0 (input_word T)). now rewrite fold_right_map_eq.
  - intros i V inside. repeat split.
    + now apply (gap_vertex_typed D T i).
    + apply labels. now apply (vertex_at_gap T i).
    + now apply fits.
Qed.

Local Lemma vertex_basis_names_injective D V typed (a b : dc_basis (vertex_complex D V typed)) :
  vertex_basis_name D V typed a = vertex_basis_name D V typed b -> a = b.
Proof.
  destruct V; [contradiction|]. cbn [vertex_basis_name]. apply basis_name_injective.
Qed.

Theorem tensor_basis_names_injective D vs typed
    (a b : dc_basis (tensor_product (vertex_complexes D vs typed))) :
  tensor_basis_names D vs typed a = tensor_basis_names D vs typed b -> a = b.
Proof.
  revert typed a b. induction vs as [|V vs IH].
  - intros typed [] []. intros _. reflexivity.
  - intros typed [head tail] [head' tail'] names.
    cbn [tensor_basis_names fst snd] in names. injection names as same_head same_tail.
    f_equal; [now apply vertex_basis_names_injective in same_head|now apply (IH (Forall_inv_tail typed))].
Qed.

Theorem fixed_basis_names_injective D vs typed
    (a b : fixed_basis (vertex_complexes D vs typed)) :
  fixed_basis_names D vs typed a = fixed_basis_names D vs typed b -> a = b.
Proof.
  revert typed a b. induction vs as [|V vs IH].
  - intros typed [] []. intros _. reflexivity.
  - intros typed [[head zero] tail] [[head' zero'] tail'] names.
    cbn [fixed_basis_names fst snd proj1_sig] in names.
    injection names as same_head same_tail.
    apply vertex_basis_names_injective in same_head. subst head'.
    assert (same_zero : zero = zero') by (apply UIP_dec; exact Nat.eq_dec).
    subst zero'. f_equal. now apply (IH (Forall_inv_tail typed)).
Qed.

Theorem realized_bases_determined D T (typed : planar D T) g label fixed active fixed' active' :
  realizes_piece_labels D T typed g label fixed active ->
  realizes_piece_labels D T typed g label fixed' active' ->
  fixed = fixed' /\ active = active'.
Proof.
  intros [same_fixed same_active] [same_fixed' same_active']. split.
  - apply (fixed_basis_names_injective D (gap_fixed T g) (gap_fixed_typed D T g typed)).
    now rewrite same_fixed, same_fixed'.
  - apply (tensor_basis_names_injective D (gap_factors T g) (gap_factors_typed D T g typed)).
    change (piece_basis_names D T typed g active = piece_basis_names D T typed g active').
    now rewrite same_active, same_active'.
Qed.
