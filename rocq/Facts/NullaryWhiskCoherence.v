(* The unique SC cell for plugging a nullary map into a directed globe. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces GeneratorChecks.
Import ListNotations.

Definition nullary_whisk_generator (p : nat) (left right : list nat) (c : nat) : gcell :=
  GN c (map GE left ++ GN p [] :: map GE right).

Lemma forest_split D names Gs ins left X right :
  pieces D names Gs ins (left ++ X :: right) ->
  exists GL G GR il i ir,
    Gs = GL ++ G :: GR /\ ins = il ++ i ++ ir /\
    pieces D names GL il left /\ piece D names G i X /\ pieces D names GR ir right.
Proof.
  revert Gs ins. induction left as [|Y left IH]; intros Gs ins typed; cbn [app] in typed.
  - inversion typed as [|G GR i ir Z roots first rest]; subst.
    exists [], G, GR, [], i, ir. repeat split; try assumption. constructor.
  - inversion typed as [|F Gs' j ins' Z roots first rest]; subst.
    destruct (IH _ _ rest) as (GL & G & GR & il & i & ir & -> & -> & earlier & middle & later).
    exists (F :: GL), G, GR, (j ++ il), i, ir. repeat split; try assumption.
    + now rewrite <- app_assoc.
    + now constructor.
Qed.

Lemma edge_forest_only D names Gs ins roots :
  (forall X, In X roots -> forall c Ys, base_of (view (D c)) <> Some (map var Ys, var X)) ->
  pieces D names Gs ins roots -> Gs = map GE roots /\ ins = roots.
Proof.
  intros no_vertex forest. induction forest as [|G Gs i ins X roots head tail IH]; [auto|].
  destruct (IH (fun Y member => no_vertex Y (or_intror member))) as [-> ->].
  inversion head as [Y found typed|c Ys Y Fs ls found output base dir children]; subst.
  - now split.
  - exfalso. exact (no_vertex X (or_introl eq_refl) c Ys base).
Qed.

Lemma edge_forest_exists D names roots :
  Forall (fun X => In X names /\ D X = star) roots ->
  pieces D names (map GE roots) roots roots.
Proof.
  induction 1 as [|X roots [included object] _ IH]; [constructor|].
  exact (pieces_cons D names (GE X) _ [X] _ X _ (piece_edge D names X included object) IH).
Qed.

Lemma forest_join D names Gs Hs inputs inputs' roots roots' :
  pieces D names Gs inputs roots -> pieces D names Hs inputs' roots' ->
  pieces D names (Gs ++ Hs) (inputs ++ inputs') (roots ++ roots').
Proof.
  induction 1 as [|G Gs i ins X Xs head tail IH]; intro suffix.
  - exact suffix.
  - cbn [app]. rewrite <- app_assoc. constructor; [exact head|now apply IH].
Qed.

Lemma sum_map_edges f n roots :
  (forall x, f (GE x) = n) -> sum f (map GE roots) = length roots * n.
Proof.
  intro edges. induction roots as [|X roots IH]; [reflexivity|].
  cbn [map sum fold_right length Nat.mul]. unfold sum in IH. now rewrite edges, IH.
Qed.

Lemma boundary_with_empty_children D c Gs :
  Forall (fun G => boundary D G = []) Gs ->
  boundary D (GN c Gs) =
    match rev (faces (view (D c))) with
    | (_, var a, var b) :: _ =>
        let q := Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs)) in
        [(q, GN b Gs); (negb q, GN a Gs)]
    | _ => []
    end.
Proof.
  intro children. cbn [boundary].
  lazymatch goal with |- _ ++ ?walk 0 [] 0 Gs = _ => set (go := walk) end.
  assert (empty : forall i before n, go i before n Gs = []).
  { induction children as [|G Gs none rest IH]; intros i before n; [reflexivity|].
    cbn beta iota zeta delta [go] in *.
    rewrite none. cbn [map app]. apply IH. }
  now rewrite empty, app_nil_r.
Qed.

Local Lemma part_repeat_single D s G F z :
  part D s [G] = [F] -> Forall (fun H => H = G) z ->
  part D s z = repeat F (length z).
Proof.
  intros face only. induction only as [|H z -> _ IH]; [reflexivity|].
  now rewrite part_cons, face, IH.
Qed.

Lemma singleton_cell_unique D names g Xs Z n G a b :
  Forall (fun X => In X names) Xs -> In Z names ->
  piece D names G Xs Z -> degree D G = n -> stands D g 0 G ->
  (forall H, piece D names H Xs Z -> degree D H = n -> H = G) ->
  part D false [G] = [b] -> part D true [G] = [a] -> a <> b ->
  exactly_one (is_cell D names g Xs Z n [a] [b]) [G].
Proof.
  intros inputs output built graded gap unique positive negative different.
  split.
  - repeat split; try assumption.
    + constructor; [now repeat split|constructor].
    + rewrite positive, negative. apply perm_swap.
  - intros z (_ & _ & valid & balance).
    assert (only : Forall (fun H => H = G) z).
    { eapply Forall_impl; [|exact valid]. intros H [formed [index _]]. now apply unique. }
    rewrite (part_repeat_single D false G b z positive only) in balance.
    rewrite (part_repeat_single D true G a z negative only) in balance.
    pose proof (proj1 (Permutation_count_occ gcell_eq_dec _ _) balance b) as count.
    clear balance. rename count into balance. rewrite !count_occ_app in balance.
    rewrite count_occ_repeat_eq, count_occ_repeat_neq in balance by congruence.
    rewrite count_occ_cons_neq, count_occ_cons_eq in balance by congruence.
    cbn [count_occ] in balance.
    destruct z as [|H [|K z]]; cbn [length] in balance; try lia.
    inversion only; subst. reflexivity.
Qed.

Section NullaryWhisk.
Context (D : look) (names : list nat) (p X Z : nat) (left right : list nat).
Context (p_positive : p <> 0) (distinct_outputs : X <> Z).
Context (external_X : ~ In X (left ++ right)) (external_Z : ~ In Z (left ++ right)).
Context (outer : forall c, c < p ->
  base_of (view (D c)) = Some (map var (left ++ X :: right), var Z)).
Context (plug : D p = maps [] (var X)).
Context (objects : forall c, p < c -> D c = star).

Local Lemma nullary_whisk_output c Ys Y :
  base_of (view (D c)) = Some (map var Ys, var Y) ->
  (c < p /\ Ys = left ++ X :: right /\ Y = Z) \/ (c = p /\ Ys = [] /\ Y = X).
Proof.
  intro base. destruct (Nat.lt_trichotomy c p) as [less|[->|greater]].
  - rewrite outer in base by exact less. injection base as roots ->.
    apply (f_equal VariableNames.names) in roots. rewrite !names_vars in roots.
    injection roots as <-. now left.
  - rewrite plug in base. cbn [view base_of] in base. injection base as roots ->.
    destruct Ys; [now right|discriminate].
  - rewrite objects in base by exact greater. discriminate.
Qed.

Local Lemma nullary_whisk_external_edge Y :
  In Y (left ++ right) -> forall c Ys, base_of (view (D c)) <> Some (map var Ys, var Y).
Proof.
  intros inside c Ys base. apply nullary_whisk_output in base as [(_ & _ & ->)|(_ & _ & ->)].
  - now apply external_Z.
  - now apply external_X.
Qed.

Local Lemma nullary_whisk_inner_only G i :
  piece D names G i X -> (G = GE X /\ i = [X]) \/ (G = GN p [] /\ i = []).
Proof.
  intro typed. inversion typed as [Y found type|c Ys Y Gs ins found output base dir forest]; subst.
  - now left.
  - apply nullary_whisk_output in base as [(_ & _ & same)|(-> & -> & _)].
    + contradiction.
    + inversion forest; subst. now right.
Qed.

Local Lemma nullary_whisk_piece_only G :
  piece D names G (left ++ right) Z ->
  exists c, c < p /\ G = nullary_whisk_generator p left right c.
Proof.
  intro typed. inversion typed as [Y found type|c Ys Y Gs ins found output base dir forest]; subst.
  - exfalso. apply external_Z. match goal with same : [_] = _ |- _ => rewrite <- same end. now left.
  - apply nullary_whisk_output in base as [(less & -> & _)|(_ & _ & same)]; [|congruence].
    destruct (forest_split _ _ _ _ _ _ _ forest)
      as (GL & F & GR & il & i & ir & -> & inputs & before & middle & after).
    apply edge_forest_only in before as [-> ->].
    2: intros Y inside; apply nullary_whisk_external_edge, in_or_app; now left.
    apply edge_forest_only in after as [-> ->].
    2: intros Y inside; apply nullary_whisk_external_edge, in_or_app; now right.
    apply nullary_whisk_inner_only in middle as [[-> ->]|[-> ->]].
    + exfalso. apply external_X. rewrite inputs. apply in_or_app. now right; left.
    + now exists c.
Qed.

Local Lemma nullary_whisk_degree c :
  degree D (nullary_whisk_generator p left right c) = levels (D c).
Proof.
  unfold nullary_whisk_generator.
  change (levels (D c) + sum (degree D) (map GE left ++ GN p [] :: map GE right) = levels (D c)).
  assert (append_sum : forall L R, sum (degree D) (L ++ R) =
    sum (degree D) L + sum (degree D) R).
  { unfold sum. induction L as [|G L IH]; intro R; cbn [app fold_right]; [reflexivity|].
    now rewrite IH, Nat.add_assoc. }
  rewrite append_sum.
  change (levels (D c) + (sum (degree D) (map GE left) +
    ((levels (D p) + 0) + sum (degree D) (map GE right))) = levels (D c)).
  rewrite (sum_map_edges (degree D) 0 left), (sum_map_edges (degree D) 0 right), plug;
    [cbn [levels]; lia|reflexivity|reflexivity].
Qed.

Theorem nullary_whisk_generator_unique n :
  (forall c, c < p -> levels (D c) = n -> c = 0) ->
  forall G, piece D names G (left ++ right) Z -> degree D G = n ->
  G = nullary_whisk_generator p left right 0.
Proof.
  intros top G built graded. apply nullary_whisk_piece_only in built as (c & less & ->).
  rewrite nullary_whisk_degree in graded. now rewrite (top c less graded).
Qed.

Context (top_name : In 0 names) (plug_name : In p names)
  (slot_name : In X names) (output_name : In Z names).
Context (external_objects : Forall (fun Y => In Y names /\ D Y = star) (left ++ right)).
Context (directed : all_to (D 0)).

Local Lemma nullary_whisk_piece :
  piece D names (nullary_whisk_generator p left right 0) (left ++ right) Z.
Proof.
  apply Forall_app in external_objects as [left_objects right_objects].
  assert (inner_piece : piece D names (GN p []) [] X).
  { eapply piece_vertex with (Xs := []).
    - exact plug_name.
    - exact slot_name.
    - now rewrite plug.
    - rewrite plug. exact I.
    - constructor. }
  unfold nullary_whisk_generator. eapply piece_vertex with (Xs := left ++ X :: right).
  - exact top_name.
  - exact output_name.
  - apply outer. lia.
  - exact directed.
  - apply forest_join; [now apply edge_forest_exists|].
    change (pieces D names (GN p [] :: map GE right) ([] ++ right) (X :: right)).
    constructor; [exact inner_piece|now apply edge_forest_exists].
Qed.

Theorem nullary_whisk_exactly_one_map :
  levels (D 0) = 0 -> (forall c, c < p -> levels (D c) = 0 -> c = 0) ->
  exactly_one (is_map D names (left ++ right) Z) [nullary_whisk_generator p left right 0].
Proof.
  intros dim_zero highest. split.
  - exists (nullary_whisk_generator p left right 0). repeat split.
    + exact nullary_whisk_piece.
    + now rewrite nullary_whisk_degree.
  - intros z (G & -> & valid & degree_G). now rewrite (nullary_whisk_generator_unique 0 highest G valid degree_G).
Qed.

Lemma nullary_whisk_prefix :
  firstn (length left) (map GE left ++ GN p [] :: map GE right) = map GE left.
Proof. rewrite firstn_app, length_map, Nat.sub_diag, <- length_map at 1. now rewrite firstn_all, app_nil_r. Qed.

Local Lemma nullary_whisk_stands B s t :
  D 0 = cell To (length left) B (var s) (var t) ->
  stands D (length left) 0 (nullary_whisk_generator p left right 0).
Proof.
  intro top. unfold nullary_whisk_generator. cbn [stands].
  rewrite top. cbn [view gap_of]. rewrite nullary_whisk_prefix.
  split.
  - right. rewrite (sum_map_edges leaves 1 left) by reflexivity. lia.
  - lazymatch goal with |- ?walk 0 _ => set (go := walk) end.
    assert (leaves_only : forall roots i, go i (map GE roots)).
    { induction roots as [|Y roots IH]; intro i; [reflexivity|].
      cbn [map]. change (True /\ go (i + 1) (map GE roots)).
      auto. }
    assert (after_insert : forall roots i, go i (map GE roots ++ GN p [] :: map GE right)).
    { induction roots as [|Y roots IH]; intro i; cbn [map app].
      - change (stands D (length left) i (GN p []) /\ go (i + leaves (GN p [])) (map GE right)).
        cbn [stands]. rewrite plug. cbn [levels]. split; [tauto|apply leaves_only].
      - change (True /\ go (i+1) (map GE roots ++ GN p [] :: map GE right)). auto. }
    apply after_insert.
Qed.

Lemma nullary_whisk_boundary B s t :
  D 0 = cell To (length left) B (var s) (var t) ->
  boundary D (nullary_whisk_generator p left right 0) =
    [(false, nullary_whisk_generator p left right t); (true, nullary_whisk_generator p left right s)].
Proof.
  intro top. unfold nullary_whisk_generator. rewrite boundary_with_empty_children.
  - rewrite top. cbn [view faces gap_of]. rewrite rev_app_distr. cbn [rev app].
    rewrite nullary_whisk_prefix, (sum_map_edges (degree D) 0 left) by reflexivity.
    now rewrite Nat.mul_0_r.
  - apply Forall_app. split.
    + apply Forall_forall. intros G inside. apply in_map_iff in inside as (Y & <- & _). reflexivity.
    + constructor.
      * cbn [boundary]. now rewrite plug.
      * apply Forall_forall. intros G inside. apply in_map_iff in inside as (Y & <- & _). reflexivity.
Qed.

Theorem nullary_whisk_exactly_one_cell B s t :
  D 0 = cell To (length left) B (var s) (var t) -> s <> t ->
  (forall c, c < p -> levels (D c) = S (levels B) -> c = 0) ->
  exactly_one (is_cell D names (length left) (left ++ right) Z (S (levels B))
    [nullary_whisk_generator p left right s] [nullary_whisk_generator p left right t])
    [nullary_whisk_generator p left right 0].
Proof.
  intros top different highest. apply singleton_cell_unique.
  - eapply Forall_impl; [|exact external_objects]. now intros Y [included _].
  - exact output_name.
  - exact nullary_whisk_piece.
  - now rewrite nullary_whisk_degree, top.
  - exact (nullary_whisk_stands B s t top).
  - exact (nullary_whisk_generator_unique _ highest).
  - unfold part. cbn [flat_map]. now rewrite (nullary_whisk_boundary B s t top).
  - unfold part. cbn [flat_map]. now rewrite (nullary_whisk_boundary B s t top).
  - unfold nullary_whisk_generator. congruence.
Qed.

End NullaryWhisk.

(* Value substitution grafts the nullary map into the same slot. *)
Local Fixpoint graft_children (Gs Ks : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], Ks)
  | G :: Gs =>
      let '(G', Ks') := graft G Ks in
      let '(Gs', Ks'') := graft_children Gs Ks' in
      (G' :: Gs', Ks'')
  end.

Local Lemma graft_edges Dst names rest :
  length names = length Dst ->
  graft_children (map GE names) (Dst ++ rest) = (Dst, rest).
Proof.
  revert Dst rest. induction names as [|X names IH]; intros [|G Dst] rest same; try discriminate.
  - reflexivity.
  - cbn [map app graft_children graft]. rewrite IH by now injection same. reflexivity.
Qed.

Local Lemma graft_with_nullary p left X right c :
  graft (GN c (map GE (left ++ X :: right)))
    (map GE left ++ GN p [] :: map GE right) =
  (nullary_whisk_generator p left right c, []).
Proof.
  unfold nullary_whisk_generator. cbn [graft]. fold graft_children.
  rewrite map_app. cbn [map].
  assert (graft_prefix : forall names Dst Gs Hs,
    length names = length Dst ->
    graft_children (map GE names ++ Gs) (Dst ++ Hs) =
    let '(Gs', Hs') := graft_children Gs Hs in (Dst ++ Gs', Hs')).
  { induction names as [|Y names IH]; intros [|H Dst] Gs Hs same; try discriminate.
    - cbn [map app]. destruct (graft_children Gs Hs); reflexivity.
    - cbn [map app graft_children graft].
      rewrite IH by now injection same.
      destruct (graft_children Gs Hs); reflexivity. }
  rewrite graft_prefix by now rewrite length_map.
  cbn [graft_children graft].
  rewrite <- (app_nil_r (map GE right)) at 2.
  rewrite graft_edges by now rewrite length_map.
  reflexivity.
Qed.

Local Definition image_args v Gs :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] (map (image v) Gs).

Local Lemma image_args_edges v ρ names children :
  (forall x, In x names -> v x = [GE (ρ x)]) ->
  image_args v (map GE names ++ children) =
  map (app (map GE (map ρ names))) (image_args v children).
Proof.
  intro values. induction names as [|X names IH].
  - cbn [map app]. now rewrite map_id.
  - change
      (flat_map (fun K => map (cons K) (image_args v (map GE names ++ children))) (v X) =
       map (fun Gs => GE (ρ X) :: (map GE (map ρ names) ++ Gs)) (image_args v children)).
    rewrite values by now left. cbn [flat_map]. rewrite app_nil_r, IH by (intros x inside; apply values; now right).
    now rewrite map_map.
Qed.

Local Lemma graft_map_edges Xs c :
  graft (GN c (map GE Xs)) (map GE Xs) = (GN c (map GE Xs), []).
Proof.
  change ((let '(Gs,Ks) := graft_children (map GE Xs) (map GE Xs) in (GN c Gs, Ks)) =
    (GN c (map GE Xs), [])).
  pose proof (graft_edges (map GE Xs) Xs [] ltac:(now rewrite length_map)) as grafted.
  rewrite app_nil_r in grafted. now rewrite grafted.
Qed.

Lemma image_map_edges v rho Xs c :
  (forall x, In x Xs -> v x = [GE (rho x)]) ->
  v c = [GN (rho c) (map GE (map rho Xs))] ->
  image v (GN c (map GE Xs)) = [GN (rho c) (map GE (map rho Xs))].
Proof.
  intros edges vertex. cbn [image]. fold image_args. rewrite vertex.
  assert (args : image_args v (map GE Xs) = [map GE (map rho Xs)]).
  { pose proof (image_args_edges v rho Xs [] edges) as gather.
    rewrite app_nil_r in gather. rewrite gather. cbn [image_args map fold_right]. now rewrite app_nil_r. }
  change (flat_map (fun H => map (fun Ks => fst (graft H Ks)) (image_args v (map GE Xs)))
    [GN (rho c) (map GE (map rho Xs))] = [GN (rho c) (map GE (map rho Xs))]).
  rewrite args. cbn [flat_map map app]. now rewrite graft_map_edges.
Qed.

Lemma nullary_whisk_value_image v ρ p left X right c :
  (forall x, In x (left ++ right) -> v x = [GE (ρ x)]) ->
  v p = [GN (ρ p) []] ->
  v c = [GN (ρ c) (map GE (map ρ (left ++ X :: right)))] ->
  flat_map (image v) [nullary_whisk_generator p left right c] =
  [nullary_whisk_generator (ρ p) (map ρ left) (map ρ right) (ρ c)].
Proof.
  intros objects plug outer. cbn [flat_map]. rewrite app_nil_r.
  unfold nullary_whisk_generator at 1.
  change (flat_map
    (fun H => map (fun Ks => fst (graft H Ks)) (image_args v (map GE left ++ GN p [] :: map GE right)))
    (v c) = [nullary_whisk_generator (ρ p) (map ρ left) (map ρ right) (ρ c)]).
  rewrite outer, (image_args_edges v ρ) by (intros x inside; apply objects, in_or_app; now left).
  assert (right_values : image_args v (map GE right) = [map GE (map ρ right)]).
  { rewrite <- (app_nil_r (map GE right)) at 1.
    rewrite (image_args_edges v ρ) by (intros x inside; apply objects, in_or_app; now right).
    cbn [image_args map fold_right]. now rewrite app_nil_r. }
  change (image_args v (GN p [] :: map GE right)) with
    (flat_map (fun K => map (cons K) (image_args v (map GE right))) (image v (GN p []))).
  rewrite right_values.
  assert (plug_value : image v (GN p []) = [GN (ρ p) []]).
  { change (flat_map (fun H => [fst (graft H [])]) (v p) = [GN (ρ p) []]).
    now rewrite plug. }
  rewrite plug_value. cbn [flat_map map app].
  rewrite map_app. cbn [map]. now rewrite graft_with_nullary.
Qed.
