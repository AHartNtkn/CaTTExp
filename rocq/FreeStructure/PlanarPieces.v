From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex Nu.
Import ListNotations.

(* Defs 5 and 6 (§§2, 5). An input word lists external edges and kernel
   vertices. In a vertex's local gap, its shape goes between the words
   of the children on either side of the gap. *)
Inductive word_item :=
| word_input (X : nat)
| word_vertex (T : tree).

Fixpoint input_word (T : tree) : list word_item :=
  match T with
  | Edge X => [word_input X]
  | Vertex _ g _ Ts =>
      let words := map input_word Ts in
      concat (firstn g words) ++ word_vertex T :: concat (skipn g words)
  end.

Definition word_inputs := flat_map (fun item => match item with
  | word_input X => [X] | word_vertex _ => [] end).
Definition word_vertices := flat_map (fun item => match item with
  | word_input _ => [] | word_vertex T => [T] end).

Fixpoint tree_inputs (T : tree) : list nat :=
  match T with Edge X => [X] | Vertex _ _ _ Ts => flat_map tree_inputs Ts end.

Fixpoint tree_vertices (T : tree) : list tree :=
  match T with Edge _ => [] | Vertex _ _ _ Ts => T :: flat_map tree_vertices Ts end.

Definition vertex_variables (T : tree) : list nat :=
  match T with Edge _ => [] | Vertex P _ _ _ => globe_vars P end.

Definition vertex_globular (D : look) (T : tree) : Prop :=
  match T with
  | Edge _ => False
  | Vertex P g Y Ts => globular D g (maps (map (fun T => var (root T)) Ts) (var Y)) P
  end.

Lemma nested_tree_ind (F : tree -> Prop) :
  (forall X, F (Edge X)) ->
  (forall P g Y Ts, Forall F Ts -> F (Vertex P g Y Ts)) ->
  forall T, F T.
Proof.
  intros edge vertex. fix IH 1. intros [X|P g Y Ts].
  - apply edge.
  - apply vertex. induction Ts as [|T Ts IHs].
    + constructor.
    + constructor; [apply IH|exact IHs].
Qed.

Lemma flat_map_concat {A B} (f : A -> list B) ws :
  flat_map f (concat ws) = concat (map (flat_map f) ws).
Proof. induction ws as [|w ws IH]; cbn; [reflexivity|]. now rewrite flat_map_app, IH. Qed.

Lemma flat_map_congr {A B} {f g : A -> list B} xs :
  Forall (fun a => f a = g a) xs -> flat_map f xs = flat_map g xs.
Proof. induction 1 as [|x xs same _ IH]; cbn; [reflexivity|]. now rewrite same, IH. Qed.

Theorem word_inputs_exact T : word_inputs (input_word T) = tree_inputs T.
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [reflexivity|].
  cbn [input_word tree_inputs]. unfold word_inputs.
  rewrite flat_map_app. cbn [flat_map app].
  rewrite <- flat_map_app, <- concat_app, firstn_skipn.
  rewrite flat_map_concat, map_map, <- flat_map_concat_map.
  now apply flat_map_congr.
Qed.

Theorem word_vertices_exact T :
  Permutation (word_vertices (input_word T)) (tree_vertices T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [reflexivity|].
  cbn [input_word tree_vertices]. unfold word_vertices.
  rewrite flat_map_app. cbn [flat_map app].
  etransitivity; [symmetry; apply Permutation_middle|].
  apply perm_skip.
  rewrite <- flat_map_app, <- concat_app, firstn_skipn.
  rewrite flat_map_concat, map_map, <- flat_map_concat_map.
  induction IH as [|t ts order _ IH]; [reflexivity|].
  cbn [flat_map]. now apply Permutation_app.
Qed.

Lemma tree_vertex_declarations T V :
  In V (tree_vertices T) -> incl (vertex_variables V) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - contradiction.
  - cbn [tree_vertices tree_vars]. intros [<-|inside] c label.
    + right. apply in_or_app. now left.
    + apply in_flat_map in inside as (t & child & occurs).
      rewrite Forall_forall in IH. right. apply in_or_app. right.
      apply in_flat_map. exists t. split; [assumption|].
      exact (IH t child occurs c label).
Qed.

Lemma tree_vertices_typed D T : planar D T -> Forall (vertex_globular D) (tree_vertices T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; intro typed; [constructor|].
  inversion typed as [|? ? ? ? output gap shape children]; subst.
  cbn [tree_vertices]. constructor; [exact shape|].
  rewrite Forall_flat_map, Forall_forall in *. intros t occurs.
  now apply IH, children.
Qed.

Theorem word_vertices_typed D T : planar D T ->
  Forall (vertex_globular D) (word_vertices (input_word T)).
Proof.
  intro typed. apply (Permutation_Forall (Permutation_sym (word_vertices_exact T))).
  now apply tree_vertices_typed.
Qed.

(* For unary chains the first gap puts each vertex before its child.
   The last gap puts the child first. The order here is the order of
   tensor factors after restricting to shape vertices. *)
Inductive unary_gap (first : bool) : tree -> Prop :=
| unary_edge X : unary_gap first (Edge X)
| unary_vertex P Y child : unary_gap first child ->
    unary_gap first (Vertex P (if first then 0 else 1) Y [child]).

Theorem unary_word_order first T : unary_gap first T ->
  word_vertices (input_word T) = if first then tree_vertices T else rev (tree_vertices T).
Proof.
  induction 1 as [X|P Y t unary IH].
  - now destruct first.
  - destruct first.
    + cbn [input_word firstn skipn map concat app word_vertices flat_map tree_vertices] in *.
      rewrite !app_nil_r in *. now rewrite IH.
    + cbn [input_word firstn skipn map concat tree_vertices flat_map] in *.
      rewrite !app_nil_r in *. unfold word_vertices in IH |- *.
      rewrite flat_map_app. cbn [flat_map app rev]. now rewrite IH.
Qed.

(* Count only external input edges. A vertex with a single map and no
   positive dimensional cells does not contribute a tensor factor. *)
Fixpoint vertices_with_gaps (offset : nat) (word : list word_item) : list (nat * tree) :=
  match word with
  | [] => []
  | word_input _ :: rest => vertices_with_gaps (S offset) rest
  | word_vertex T :: rest => (offset, T) :: vertices_with_gaps offset rest
  end.

Lemma gap_vertices_exact n word : map snd (vertices_with_gaps n word) = word_vertices word.
Proof.
  unfold word_vertices. revert n. induction word as [|[X|T] word IH]; intros n;
    cbn [vertices_with_gaps map flat_map app snd]; now rewrite ?IH.
Qed.

Definition has_shape (T : tree) : bool :=
  match T with
  | Vertex (Glob _ (_ :: _)) _ _ _ => true
  | _ => false
  end.

Definition gap_vertices (T : tree) := vertices_with_gaps 0 (input_word T).
Definition shape_in_gap (g : nat) (entry : nat * tree) : bool :=
  has_shape (snd entry) && Nat.eqb (fst entry) g.
Definition shape_outside_gap (g : nat) (entry : nat * tree) : bool :=
  has_shape (snd entry) && negb (Nat.eqb (fst entry) g).
Definition gap_factors T g := map snd (filter (shape_in_gap g) (gap_vertices T)).
Definition gap_fixed T g := map snd (filter (shape_outside_gap g) (gap_vertices T)).

Lemma gap_factors_spec T g V :
  In V (gap_factors T g) <-> In (g, V) (gap_vertices T) /\ has_shape V = true.
Proof.
  unfold gap_factors. rewrite in_map_iff. split.
  - intros ([i v] & equal & occurs). cbn [snd] in equal. subst v.
    apply filter_In in occurs as (printed & in_gap).
    unfold shape_in_gap in in_gap. cbn [fst snd] in in_gap.
    apply Bool.andb_true_iff in in_gap as (shape & eq).
    apply Nat.eqb_eq in eq. now subst i.
  - intros [occurs shape]. exists (g, V). split; [reflexivity|].
    apply filter_In. split; [assumption|].
    unfold shape_in_gap. cbn [fst snd]. now rewrite shape, Nat.eqb_refl.
Qed.

Lemma gap_fixed_spec T g V :
  In V (gap_fixed T g) <->
  exists i, In (i, V) (gap_vertices T) /\ has_shape V = true /\ i <> g.
Proof.
  unfold gap_fixed. rewrite in_map_iff. split.
  - intros ([i v] & equal & occurs). cbn [snd] in equal. subst v.
    apply filter_In in occurs as (printed & outside).
    unfold shape_outside_gap in outside. cbn [fst snd] in outside.
    apply Bool.andb_true_iff in outside as (shape & ne).
    apply Bool.negb_true_iff, Nat.eqb_neq in ne. now exists i.
  - intros (i & occurs & shape & ne). exists (i, V). split; [reflexivity|].
    apply filter_In. split; [assumption|].
    unfold shape_outside_gap. cbn [fst snd]. apply Nat.eqb_neq in ne. now rewrite shape, ne.
Qed.

Lemma gap_vertex_word T i V : In (i, V) (gap_vertices T) -> In V (word_vertices (input_word T)).
Proof.
  intro inside. rewrite <- (gap_vertices_exact 0). exact (in_map snd _ _ inside).
Qed.

Lemma gap_vertex_typed D T i V : planar D T ->
  In (i, V) (gap_vertices T) -> vertex_globular D V.
Proof.
  intros typed inside. apply gap_vertex_word in inside.
  apply (proj1 (Forall_forall _ _) (word_vertices_typed D T typed) V inside).
Qed.

Theorem gap_vertex_declarations D T xs i V : planar D T ->
  Permutation (tree_vars T) xs -> In (i, V) (gap_vertices T) ->
  vertex_globular D V /\ incl (vertex_variables V) xs.
Proof.
  intros typed vars inside. split; [now apply (gap_vertex_typed D T i)|].
  apply gap_vertex_word in inside. apply (Permutation_in V (word_vertices_exact T)) in inside.
  intros c label. apply (Permutation_in c vars).
  now apply tree_vertex_declarations with (V := V).
Qed.

Lemma gap_factors_typed D T g : planar D T -> Forall (vertex_globular D) (gap_factors T g).
Proof.
  intros typed. apply Forall_forall. intros V occurs.
  apply gap_factors_spec in occurs as (inside & _). now apply (gap_vertex_typed D T g).
Qed.

Lemma gap_fixed_typed D T g : planar D T -> Forall (vertex_globular D) (gap_fixed T g).
Proof.
  intros typed. apply Forall_forall. intros V occurs.
  apply gap_fixed_spec in occurs as (i & inside & _). now apply (gap_vertex_typed D T i).
Qed.

Lemma vertices_with_gaps_app offset a b :
  vertices_with_gaps offset (a ++ b) =
  vertices_with_gaps offset a ++ vertices_with_gaps (offset + length (word_inputs a)) b.
Proof.
  revert offset. induction a as [|[X|T] a IH]; intros offset.
  - cbn [app word_inputs flat_map length vertices_with_gaps]. now rewrite Nat.add_0_r.
  - cbn [app word_inputs flat_map length vertices_with_gaps].
    now rewrite IH, Nat.add_succ_r.
  - cbn [app word_inputs flat_map length vertices_with_gaps]. now rewrite IH.
Qed.

Lemma unary_input_length first T : unary_gap first T -> length (tree_inputs T) = 1.
Proof.
  induction 1 as [X|P Y T chain IH]; [reflexivity|].
  cbn [tree_inputs flat_map]. now rewrite app_nil_r.
Qed.

Theorem unary_gaps_exact first T : unary_gap first T -> forall offset,
  vertices_with_gaps offset (input_word T) =
  map (fun v => ((if first then offset else S offset), v))
    (if first then tree_vertices T else rev (tree_vertices T)).
Proof.
  induction 1 as [X|P Y t chain IH]; intro offset.
  - now destruct first.
  - destruct first.
    + cbn [input_word concat firstn skipn map app vertices_with_gaps tree_vertices flat_map].
      rewrite !app_nil_r. now rewrite IH.
    + cbn [input_word concat firstn skipn map tree_vertices flat_map].
      rewrite !app_nil_r, vertices_with_gaps_app, IH, word_inputs_exact.
      rewrite (unary_input_length false t chain), Nat.add_1_r.
      cbn [vertices_with_gaps rev]. now rewrite map_app.
Qed.

Lemma filter_annotated_vertices g vs :
  map snd (filter (shape_in_gap g) (map (fun v => (g, v)) vs)) = filter has_shape vs.
Proof.
  induction vs as [|v vs IH]; [reflexivity|].
  cbn [map filter].
  assert (test : shape_in_gap g (g, v) = has_shape v).
  { unfold shape_in_gap. cbn [fst snd]. now rewrite Nat.eqb_refl, Bool.andb_true_r. }
  rewrite test.
  destruct (has_shape v); cbn [map]; now rewrite IH.
Qed.

Theorem unary_gap_factors_order first T : unary_gap first T ->
  gap_factors T (if first then 0 else 1) =
  filter has_shape (if first then tree_vertices T else rev (tree_vertices T)).
Proof.
  intro chain. unfold gap_factors, gap_vertices. rewrite (unary_gaps_exact first T chain).
  apply filter_annotated_vertices.
Qed.

Definition vertex_complex D V : vertex_globular D V -> directed_complex :=
  match V as V return vertex_globular D V -> directed_complex with
  | Edge _ => False_rect _
  | Vertex P g Y Ts => lambda_complex D (maps (map (fun T => var (root T)) Ts) (var Y)) P g
  end.

Definition vertex_basis_name D V (typed : vertex_globular D V) :
  dc_basis (vertex_complex D V typed) -> nat.
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  exact basis_name.
Defined.

Lemma vertex_basis_declared D V (typed : vertex_globular D V)
    (a : dc_basis (vertex_complex D V typed)) :
  In (vertex_basis_name D V typed a) (vertex_variables V).
Proof. destruct V; [contradiction|apply basis_present]. Qed.

Lemma vertex_basis_degree D V (typed : vertex_globular D V)
    (a : dc_basis (vertex_complex D V typed)) :
  dc_degree a = levels (D (vertex_basis_name D V typed a)).
Proof.
  destruct V; [contradiction|].
  cbn [vertex_basis_name vertex_complex lambda_complex dc_degree globe_degree levels].
  unfold globe_degree. cbn [levels]. now rewrite Nat.sub_0_r.
Qed.

Fixpoint vertex_complexes D vs : Forall (vertex_globular D) vs -> list directed_complex :=
  match vs as vs return Forall (vertex_globular D) vs -> list directed_complex with
  | [] => fun _ => []
  | v :: rest => fun typed =>
      vertex_complex D v (Forall_inv typed) :: vertex_complexes D rest (Forall_inv_tail typed)
  end.

Fixpoint tensor_basis_names D vs : forall typed,
    dc_basis (tensor_product (vertex_complexes D vs typed)) -> list nat :=
  match vs as vs return forall typed,
    dc_basis (tensor_product (vertex_complexes D vs typed)) -> list nat with
  | [] => fun _ _ => []
  | v :: rest => fun typed a =>
      vertex_basis_name D v (Forall_inv typed) (fst a) ::
      tensor_basis_names D rest (Forall_inv_tail typed) (snd a)
  end.

Theorem tensor_basis_names_spec D vs typed a :
  Forall2 (fun c v => In c (vertex_variables v)) (tensor_basis_names D vs typed a) vs.
Proof.
  induction vs as [|v vs IH]; [constructor|].
  cbn [tensor_basis_names]. constructor; [apply vertex_basis_declared|apply IH].
Qed.

Theorem tensor_basis_names_degree D vs typed a :
  dc_degree a =
  fold_right (fun c n => levels (D c) + n) 0 (tensor_basis_names D vs typed a).
Proof.
  induction vs as [|v vs IH]; [reflexivity|].
  cbn [vertex_complexes tensor_product tensor_complex tensor_degree tensor_basis_names
    dc_degree fold_right].
  unfold tensor_degree. now rewrite vertex_basis_degree, IH.
Qed.

(* A component fixes one zero-cell at every nontrivial vertex outside
   the gap. Inside the gap, factors stand in the order of the word. *)
Fixpoint fixed_basis (factors : list directed_complex) : Type :=
  match factors with
  | [] => unit
  | K :: rest => {a : dc_basis K | dc_degree a = 0} * fixed_basis rest
  end.

Definition piece_complex D T (typed : planar D T) g : directed_complex :=
  tensor_product (vertex_complexes D (gap_factors T g) (gap_factors_typed D T g typed)).

Definition piece_components D T (typed : planar D T) g : Type :=
  fixed_basis (vertex_complexes D (gap_fixed T g) (gap_fixed_typed D T g typed)).

Definition piece_cells D T (typed : planar D T) g
    (_ : g <= length (tree_inputs T)) n : Type :=
  (piece_components D T typed g * nu (piece_complex D T typed g) n)%type.

Definition piece_cell_equal D T (typed : planar D T) g bound n
    (x y : piece_cells D T typed g bound n) : Prop :=
  fst x = fst y /\ nu_equal (piece_complex D T typed g) n (snd x) (snd y).

Definition piece_cell_filler D T (typed : planar D T) g bound k
    (x y : piece_cells D T typed g bound k)
    (z : piece_cells D T typed g bound (S k)) : Prop :=
  fst z = fst x /\ fst z = fst y /\
  nu_filler (piece_complex D T typed g) k (snd x) (snd y) (snd z).

Definition piece_basis_names D T (typed : planar D T) g
    (a : dc_basis (piece_complex D T typed g)) : list nat :=
  tensor_basis_names D (gap_factors T g) (gap_factors_typed D T g typed) a.

Theorem piece_basis_declarations D T (typed : planar D T) g xs
    (vars : Permutation (tree_vars T) xs) (a : dc_basis (piece_complex D T typed g)) :
  incl (piece_basis_names D T typed g a) xs.
Proof.
  assert (declared : forall labels vs,
    Forall2 (fun c v => In c (vertex_variables v)) labels vs ->
    incl vs (gap_factors T g) -> incl labels xs).
  { intros labels vs matches. induction matches as [|c V labels vs has_label same IH].
    - intros _ x [].
    - intros inside x [->|tail].
      + destruct (proj1 (gap_factors_spec T g V) (inside V (or_introl eq_refl))) as (occurs & _).
        exact (proj2 (gap_vertex_declarations D T xs g V typed vars occurs) x has_label).
      + apply IH; [|exact tail]. intros V' occurs. apply inside. now right. }
  eapply declared; [apply tensor_basis_names_spec|apply incl_refl].
Qed.

(* A connected part either keeps its root vertex and cuts each branch,
   consists of one edge, or starts farther down an ambient branch. *)
Inductive rooted_cut : tree -> tree -> Prop :=
| cut_edge T : rooted_cut (Edge (root T)) T
| cut_vertex P g Y Ss Ts : rooted_cuts Ss Ts ->
    rooted_cut (Vertex P g Y Ss) (Vertex P g Y Ts)
with rooted_cuts : list tree -> list tree -> Prop :=
| cut_nil : rooted_cuts [] []
| cut_cons S T Ss Ts : rooted_cut S T -> rooted_cuts Ss Ts ->
    rooted_cuts (S :: Ss) (T :: Ts).

Inductive connected_subtree (S : tree) : tree -> Prop :=
| connected_at_root T : rooted_cut S T -> connected_subtree S T
| connected_in_branch P g Y Ts T : In T Ts -> connected_subtree S T ->
    connected_subtree S (Vertex P g Y Ts).

Lemma root_declared T : In (root T) (tree_vars T).
Proof. destruct T; now left. Qed.

Lemma planar_root D T : planar D T -> D (root T) = star.
Proof. destruct 1; assumption. Qed.

Scheme rooted_cut_ind' := Induction for rooted_cut Sort Prop
  with rooted_cuts_ind' := Induction for rooted_cuts Sort Prop.
Combined Scheme cuts_induction from rooted_cut_ind', rooted_cuts_ind'.

Lemma rooted_cut_properties D :
  (forall S T, rooted_cut S T -> root S = root T /\
    (planar D T -> planar D S) /\ incl (tree_vars S) (tree_vars T)) /\
  (forall Ss Ts, rooted_cuts Ss Ts -> map root Ss = map root Ts /\
    (Forall (planar D) Ts -> Forall (planar D) Ss) /\
    incl (flat_map tree_vars Ss) (flat_map tree_vars Ts)).
Proof.
  apply cuts_induction.
  - intro T. split; [reflexivity|]. split.
    + intros typed. constructor. now apply planar_root.
    + intros x [<-|[]]. apply root_declared.
  - intros P g Y Ss Ts _ (roots & planar_children & vars). split; [reflexivity|]. split.
    + intros typed. inversion typed as [|? ? ? ? obj gap shapes children]; subst.
      constructor.
      * exact obj.
      * assert (same_length : length Ss = length Ts).
        { pose proof (f_equal (@length nat) roots) as lengths. now rewrite !length_map in lengths. }
        now rewrite same_length.
      * replace (map (fun T => var (root T)) Ss) with (map var (map root Ss))
          by now rewrite map_map.
        rewrite roots, map_map. exact shapes.
      * now apply planar_children.
    + cbn [tree_vars]. intros x [<-|inside]; [now left|]. right.
      apply in_app_or in inside as [local|child]; apply in_or_app.
      * now left.
      * right. now apply vars.
  - split; [reflexivity|]. split; [auto|apply incl_refl].
  - intros S T Ss Ts _ (root & preserves & vars) _ (roots & children & relatives).
    split; [cbn; now rewrite root, roots|]. split.
    + intro typed. constructor; [apply preserves, (Forall_inv typed)|apply children, (Forall_inv_tail typed)].
    + cbn [flat_map]. apply incl_app.
      * now apply incl_appl.
      * now apply incl_appr.
Qed.

Theorem connected_subtree_properties D T S : connected_subtree S T ->
  (planar D T -> planar D S) /\ incl (tree_vars S) (tree_vars T).
Proof.
  induction 1 as [T cut|P g Y Ts T occurs cut [typed incl_vars]].
  - exact (proj2 (proj1 (rooted_cut_properties D) S T cut)).
  - split.
    + intro ancestor. inversion ancestor as [|? ? ? ? _ _ _ children]; subst.
      apply typed. exact (proj1 (Forall_forall _ _) children T occurs).
    + intros x belongs. right. apply in_or_app. right.
      apply in_flat_map. exists T. split; [assumption|now apply incl_vars].
Qed.

(* Cutting a tree retains each declaration occurrence at most once.
   The remainder records what the cut discarded. *)
Lemma rooted_cut_remainders :
  (forall S T, rooted_cut S T ->
    exists discarded, Permutation (tree_vars T) (tree_vars S ++ discarded)) /\
  (forall Ss Ts, rooted_cuts Ss Ts ->
    exists discarded, Permutation (flat_map tree_vars Ts) (flat_map tree_vars Ss ++ discarded)).
Proof.
  apply cuts_induction.
  - intros [X|P g Y Ts].
    + exists []. reflexivity.
    + exists (globe_vars P ++ flat_map tree_vars Ts). reflexivity.
  - intros P g Y Ss Ts _ (discarded & rest). exists discarded.
    cbn [tree_vars app]. rewrite <- app_assoc.
    apply perm_skip, Permutation_app_head, rest.
  - exists []. reflexivity.
  - intros S T Ss Ts _ (discarded & head) _ (discarded_tail & tail).
    exists (discarded ++ discarded_tail). cbn [flat_map].
    etransitivity; [apply Permutation_app; [exact head|exact tail]|].
    rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_swap_app.
Qed.

Lemma rooted_cut_nodup S T :
  rooted_cut S T -> NoDup (tree_vars T) -> NoDup (tree_vars S).
Proof.
  intros cut distinct.
  destruct (proj1 rooted_cut_remainders S T cut) as (discarded & reorder).
  apply (NoDup_app_remove_r (tree_vars S) discarded).
  exact (Permutation_NoDup reorder distinct).
Qed.

Lemma rooted_cuts_nodup Ss Ts :
  rooted_cuts Ss Ts -> NoDup (flat_map tree_vars Ts) -> NoDup (flat_map tree_vars Ss).
Proof.
  intros cuts distinct.
  destruct (proj2 rooted_cut_remainders Ss Ts cuts) as (discarded & reorder).
  apply (NoDup_app_remove_r (flat_map tree_vars Ss) discarded).
  exact (Permutation_NoDup reorder distinct).
Qed.

Lemma connected_subtree_remainder S T :
  connected_subtree S T ->
  exists discarded, Permutation (tree_vars T) (tree_vars S ++ discarded).
Proof.
  induction 1 as [T cut|P g Y Ts T occurs _ [discarded rest]].
  - exact (proj1 rooted_cut_remainders S T cut).
  - destruct (in_split _ _ occurs) as (before & after & ->).
    set (prefix := Y :: globe_vars P ++ flat_map tree_vars before).
    set (suffix := flat_map tree_vars after).
    exists (prefix ++ discarded ++ suffix).
    cbn [tree_vars]. rewrite flat_map_app. cbn [flat_map].
    change (Permutation (Y :: globe_vars P ++ flat_map tree_vars before ++ tree_vars T ++ suffix)
      (tree_vars S ++ prefix ++ discarded ++ suffix)).
    replace (Y :: globe_vars P ++ flat_map tree_vars before ++ tree_vars T ++ suffix)
      with (prefix ++ tree_vars T ++ suffix) by (unfold prefix; cbn [app]; now rewrite <- app_assoc).
    transitivity (prefix ++ (tree_vars S ++ discarded) ++ suffix).
    + apply Permutation_app_head, Permutation_app_tail. exact rest.
    + rewrite <- app_assoc. apply Permutation_app_swap_app.
Qed.

Theorem connected_subtree_nodup S T :
  connected_subtree S T -> NoDup (tree_vars T) -> NoDup (tree_vars S).
Proof.
  intros cut distinct. destruct (connected_subtree_remainder S T cut) as (discarded & reorder).
  apply (NoDup_app_remove_r (tree_vars S) discarded).
  exact (Permutation_NoDup reorder distinct).
Qed.

Lemma connected_subtree_survivors_nodup S T xs :
  connected_subtree S T -> Permutation (tree_vars T) xs -> NoDup xs -> NoDup (tree_vars S).
Proof.
  intros cut survivors distinct. apply (connected_subtree_nodup S T cut).
  exact (Permutation_NoDup (Permutation_sym survivors) distinct).
Qed.

Definition connected_piece_cells D T (typed : planar D T) S
    (connected : connected_subtree S T) g (valid_gap : g <= length (tree_inputs S)) n :=
  piece_cells D S (proj1 (connected_subtree_properties D T S connected) typed) g valid_gap n.

Theorem connected_piece_declarations D T (typed : planar D T) S
    (connected : connected_subtree S T) g xs (survivors : Permutation (tree_vars T) xs)
    (a : dc_basis (piece_complex D S (proj1 (connected_subtree_properties D T S connected) typed) g)) :
  incl (piece_basis_names D S (proj1 (connected_subtree_properties D T S connected) typed) g a) xs.
Proof.
  intros x occurs. apply (Permutation_in x survivors).
  apply (proj2 (connected_subtree_properties D T S connected)).
  apply (piece_basis_declarations D S _ g (tree_vars S) (Permutation_refl _) a).
  exact occurs.
Qed.
