(* Evaluating directed composites using the canonical templates. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompositeBoundarySyntax CompositeScope CompositeTemplate
  CompositeTemplateChains CompositeTemplateSC GenericTemplateInstantiation RenamingSyntax.
Import ListNotations.

Definition evaluable D names t := exists z, value_of D names t z.
Definition evaluable_hom D names H := Forall (evaluable D names) (shape_args H).

Lemma evaluable_arguments D names s :
  Forall (evaluable D names) s ->
  exists v : nat -> list gcell,
    forall i, i < length s -> value_of D names (nth i s (var 0)) (v i).
Proof.
  induction 1 as [|t s [z found] _ [v IH]].
  - exists (fun _ => []). intros i bad. cbn [length] in bad. lia.
  - exists (fun i => match i with 0 => z | S j => v j end).
    intros [|i] bound; [exact found|]. cbn [nth length] in *. apply IH. lia.
Qed.

Lemma value_at_object D names x z :
  D x = star -> value_of D names (var x) z -> z = [GE x].
Proof.
  intros object typed. inversion typed; subst; [reflexivity|].
  match goal with bad : all_to (D x) |- _ => rewrite object in bad; contradiction end.
Qed.

Lemma indexed_shape_arguments (P : tm -> Prop) H :
  Forall P (shape_args H) <->
  Forall P (match base_of H with Some (Xs,Z) => Xs ++ [Z] | None => [] end) /\
  forall i, i < dim H -> P (src H i) /\ P (tgt H i).
Proof.
  unfold shape_args. rewrite Forall_app. apply and_iff_compat_l.
  unfold face_args, src, tgt, dim. generalize (faces H). intro fs.
  induction fs as [|[[k s] t] fs IH].
  - cbn [flat_map length]. split; [intros ? ? bad; lia|constructor].
  - cbn [flat_map app length]. rewrite !Forall_cons_iff, IH. split.
    + intros (ps & pt & tail) [|i] inside; cbn [nth fst snd].
      * now split.
      * apply tail. lia.
    + intro all. pose proof (all 0 ltac:(lia)) as [ps pt].
      split; [exact ps|]. split; [exact pt|]. intros i inside; apply (all (S i) ltac:(lia)).
Qed.

Lemma evaluable_hom_upto D names H i :
  evaluable_hom D names H -> evaluable_hom D names (upto i H).
Proof.
  unfold evaluable_hom. rewrite !indexed_shape_arguments. intros [base boundary].
  split; [exact base|]. intros j inside. rewrite upto_dimension in inside.
  unfold src, tgt, upto. cbn [faces]. rewrite !nth_firstn.
  rewrite (Logic.proj2 (Nat.ltb_lt j i) ltac:(lia)). apply boundary. lia.
Qed.

Lemma evaluable_hom_face D names H i :
  evaluable_hom D names H -> i < dim H ->
  evaluable D names (src H i) /\ evaluable D names (tgt H i).
Proof.
  unfold evaluable_hom. rewrite indexed_shape_arguments. intros [_ bound] inside; now apply bound.
Qed.

Lemma evaluable_hom_with_face D names H k s t :
  evaluable_hom D names H -> evaluable D names s -> evaluable D names t ->
  evaluable_hom D names (with_face H k s t).
Proof.
  unfold evaluable_hom. rewrite ReflexivityTemplate.reflexivity_shape_args_add_face.
  intros shape source target. apply Forall_app. split; [exact shape|now repeat constructor].
Qed.

Lemma reversed_argument_block (T : Type) (d : T) pre xs :
  map (fun i => nth i (pre ++ rev xs) d) (rev (seq (length pre) (length xs))) = xs.
Proof.
  rewrite map_rev.
  apply rev_inj. rewrite rev_involutive.
  apply nth_ext with (d := d) (d' := d).
  - now rewrite length_map, length_seq, length_rev.
  - rewrite length_map, length_seq. intros i bound.
    rewrite (@nth_indep T _ i d (nth 0 (pre ++ rev xs) d)) by now rewrite length_map, length_seq.
    rewrite (map_nth (fun j => nth j (pre ++ rev xs) d) _ 0), seq_nth by exact bound.
    rewrite app_nth2 by lia. now replace (length pre + i - length pre) with i by lia.
Qed.

Local Fixpoint evaluation_graft_forest (Gs s : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], s)
  | G :: Gs => let '(G', s) := graft G s in
               let '(Gs', s) := evaluation_graft_forest Gs s in (G' :: Gs', s)
  end.

Scheme evaluation_piece_ind := Induction for piece Sort Prop
  with evaluation_pieces_ind := Induction for pieces Sort Prop.
Combined Scheme evaluation_piece_mutual from evaluation_piece_ind, evaluation_pieces_ind.

Lemma graft_piece_word D names :
  (forall G ins out, piece D names G ins out ->
    forall rest, graft G (map GE ins ++ rest) = (G, rest)) /\
  (forall Gs ins outs, pieces D names Gs ins outs ->
    forall rest, evaluation_graft_forest Gs (map GE ins ++ rest) = (Gs, rest)).
Proof.
  apply evaluation_piece_mutual.
  - intros. reflexivity.
  - intros c ins out Gs leaves declared output base directed forest IH rest.
    cbn [graft]. fold evaluation_graft_forest. now rewrite IH.
  - reflexivity.
  - intros G Gs ins ins' X Xs base IH rest_forest IH' rest.
    rewrite map_app, <- app_assoc. cbn [evaluation_graft_forest].
    now rewrite IH, IH'.
Qed.

Local Definition evaluated_image_args v Gs :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]] (map (image v) Gs).

Lemma image_on_fixed_inputs D names v rho Cs c out :
  (forall x, In x Cs -> v x = [GE (rho x)]) ->
  Forall (fun G => piece D names G (map rho Cs) out) (v c) ->
  image v (GN c (map GE Cs)) = v c.
Proof.
  intros inputs accepted.
  assert (args : evaluated_image_args v (map GE Cs) = [map GE (map rho Cs)]).
  { clear accepted. induction Cs as [|x Cs IH]; [reflexivity|].
    change (flat_map (fun K => map (cons K) (evaluated_image_args v (map GE Cs))) (v x) = [map GE (map rho (x :: Cs))]).
    rewrite inputs by now left. rewrite IH by (intros r present; apply inputs; now right).
    reflexivity. }
  change (flat_map (fun H => map (fun Ks => fst (graft H Ks))
    (evaluated_image_args v (map GE Cs))) (v c) = v c).
  rewrite args. induction accepted as [|G gs built tail IH]; [reflexivity|].
  change (fst (graft G (map GE (map rho Cs))) ::
    flat_map (fun H => map (fun Ks => fst (graft H Ks)) [map GE (map rho Cs)]) gs = G :: gs).
  rewrite IH.
  pose proof (Logic.proj1 (graft_piece_word D names) _ _ _ built []) as same.
  now rewrite app_nil_r in same; rewrite same.
Qed.

Local Definition composite_eval_args (after : bool) m H F t f :=
  f :: (if after then tgt F m else src F m) :: t :: rev (shape_args H).

Local Lemma composite_eval_args_inputs after m H F t f Xs Z :
  base_of H = Some (map var Xs, Z) ->
  map (fun i => nth i (composite_eval_args after m H F t f) (var 0)) (composite_inputs H) = map var Xs.
Proof.
  intro base. unfold composite_inputs, composite_eval_args, shape_args, inputs.
  rewrite base, length_map, rev_app_distr, rev_app_distr. cbn [rev].
  cbn [app].
  replace (rev (face_args H) ++ Z :: rev (map var Xs)) with
    ((rev (face_args H) ++ [Z]) ++ rev (map var Xs)) by (rewrite <- app_assoc; reflexivity).
  set (pre := f :: (if after then tgt F m else src F m) :: t :: rev (face_args H) ++ [Z]).
  change (map (fun i => nth i (pre ++ rev (map var Xs)) (var 0))
    (rev (seq (S (composite_output H)) (length Xs))) = map var Xs).
  assert (width : length pre = S (composite_output H)).
  { assert (face_width : length (face_args H) = 2 * dim H).
    { unfold face_args, dim. generalize (faces H). induction l as [|[[k s] u] l IH]; [reflexivity|].
      cbn [flat_map app length]. lia. }
    unfold pre, composite_output. cbn [length]. rewrite length_app, length_rev, face_width.
    cbn [length]. lia. }
  rewrite <- width. pose proof (reversed_argument_block tm (var 0) pre (map var Xs)) as lookup.
  now rewrite length_map in lookup.
Qed.

Local Lemma composite_eval_assignments D names (after : bool) m H F t f a b :
  evaluable_hom D names H ->
  evaluable D names (if after then tgt F m else src F m) ->
  value_of D names t a -> value_of D names f b ->
  exists v : nat -> list gcell, v 0 = b /\ v 2 = a /\
    forall i, In i (composite_names after m H) ->
    value_of D names (nth i (composite_eval_args after m H F t f) (var 0)) (v i).
Proof.
  intros shape [w endpoint] main other.
  destruct (evaluable_arguments _ _ (rev (shape_args H)) (Forall_rev shape)) as [rho args].
  exists (fun i => match i with 0 => b | 1 => w | 2 => a | S (S (S i)) => rho i end).
  split; [reflexivity|]. split; [reflexivity|].
  intros [|[|[|i]]] inside; [exact other|exact endpoint|exact main|].
  apply args. apply composite_names_in in inside. rewrite length_rev, template_shape_args_length. lia.
Qed.

Lemma composite_apply_chain D names fuel after m H F t f v :
  dim H <= fuel -> m < dim H -> all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  (forall i, In i (composite_names after m H) ->
    value_of D names (nth i (composite_eval_args after m H F t f) (var 0)) (v i)) ->
  value_of D names (term (cmp_ (S fuel) after m (Cel H t) (Cel F f))) (flat_map (image v) (composite_top_chain m H)).
Proof.
  intros enough cut directed gap values. rewrite composite_template_term, rev_app_distr.
  cbn [rev app]. eapply value_coh with (st := State var (composite_names after m H)).
  - now apply composite_template_ct.
  - cbn [kappa rest]. rewrite sub_ty_identity by (intro i; reflexivity).
    now apply composite_template_the_cell; [..|apply composite_now_lookup].
  - exact values.
Qed.

Lemma composite_evaluate D names fuel (after : bool) m H F t f a b Xs Z :
  dim H < fuel -> m < dim H -> all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  base_of H = Some (map var Xs, var Z) -> Forall (fun x => D x = star) Xs ->
  evaluable_hom D names H -> evaluable D names (if after then tgt F m else src F m) ->
  value_of D names t a -> value_of D names f b ->
  Forall (fun G => piece D names G Xs Z) a -> Forall (fun G => piece D names G Xs Z) b ->
  value_of D names (term (cmp_ fuel after m (Cel H t) (Cel F f)))
    (if dim H =? S m then a ++ b else a).
Proof.
  intros enough cut directed gap base objects shape endpoint main other main_pieces other_pieces.
  destruct fuel as [|fuel]; [lia|].
  destruct (composite_eval_assignments D names after m H F t f a b shape endpoint main other)
    as (v & f_value & t_value & args).
  pose proof (composite_apply_chain D names fuel after m H F t f v ltac:(lia) cut directed gap args) as result.
  set (Cs := composite_inputs H).
  set (s := composite_eval_args after m H F t f).
  set (rho := fun i => match nth i s (var 0) with var c => c | _ => 0 end).
  pose proof (composite_eval_args_inputs after m H F t f Xs (var Z) base) as input_map.
  fold Cs s in input_map.
  assert (ins : map rho Cs = Xs).
  { set (decode := fun t => match t with var x => x | _ => 0 end).
    change (map (fun i => decode (nth i s (var 0))) Cs = Xs).
    rewrite <- (map_map (fun i => nth i s (var 0)) decode Cs), input_map, map_map.
    apply map_id. }
  assert (edge_values : forall x, In x Cs -> v x = [GE (rho x)]).
  { intros x in_inputs.
    assert (arg : nth x s (var 0) = var (rho x)).
    { assert (present : In (nth x s (var 0)) (map (fun i => nth i s (var 0)) Cs))
        by exact (in_map (fun i => nth i s (var 0)) _ _ in_inputs).
      rewrite input_map in present. apply in_map_iff in present as (j & named & _).
      unfold rho. now rewrite <- named. }
    assert (object : D (rho x) = star).
    { apply Forall_forall with (x := rho x) in objects; [exact objects|].
      rewrite <- ins. now apply in_map. }
    assert (declared : In x (composite_names after m H)).
    { apply composite_names_in. apply composite_input_bounds in in_inputs.
      rewrite (composite_width H directed). lia. }
    specialize (args x declared). fold s in args. rewrite arg in args.
    now apply value_at_object in args. }
  assert (image_node : forall c, Forall (fun G => piece D names G Xs Z) (v c) ->
    image v (composite_node H c) = v c).
  { intros c built. unfold composite_node. fold Cs.
    eapply (image_on_fixed_inputs D names v rho Cs c Z); [exact edge_values|]. now rewrite ins. }
  unfold composite_top_chain in result.
  destruct (dim H =? S m); cbn [flat_map] in result.
  - rewrite !image_node, f_value, t_value, app_nil_r in result by
      (first [now rewrite t_value|now rewrite f_value]).
    exact result.
  - rewrite image_node, t_value, app_nil_r in result by now rewrite t_value. exact result.
Qed.

Lemma composite_term_evaluable D names fuel (after : bool) m H F t f :
  dim H < fuel -> m < dim H -> all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  evaluable_hom D names H -> evaluable D names (if after then tgt F m else src F m) ->
  evaluable D names t -> evaluable D names f ->
  evaluable D names (term (cmp_ fuel after m (Cel H t) (Cel F f))).
Proof.
  intros enough cut directed gap shape endpoint [a main] [b other].
  destruct fuel as [|fuel]; [lia|].
  destruct (composite_eval_assignments D names after m H F t f a b shape endpoint main other)
    as (v & _ & _ & args).
  eexists. eapply composite_apply_chain; try eassumption; lia.
Qed.

Lemma directed_hom_prefix H i :
  i <= dim H -> all_to (ty_of H) -> all_to (ty_of (upto i H)).
Proof.
  intros inside directed. induction i as [|i IH].
  - destruct (composite_directed_base H directed) as (Xs & Z & base).
    unfold ty_of, upto. cbn [base_of firstn faces fold_left]. now rewrite base.
  - rewrite composite_upto_step by lia. rewrite ReflexivityTemplate.reflexivity_type_add_face.
    unfold composite_face_kind. rewrite composite_directed_kind by (assumption || lia).
    split; [reflexivity|apply IH; lia].
Qed.

Lemma composite_evaluable_hom D names fuel after m H F f :
  dim H < fuel -> m < dim H -> dim F = S m ->
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  all_to (ty_of F) -> gap_of F <= length (inputs F) ->
  evaluable_hom D names H -> evaluable_hom D names F -> evaluable D names f ->
  evaluable_hom D names (hom_of (cmp_ fuel after m (Cel H (var 0)) (Cel F f))).
Proof.
  intros enough cut partner_dim H_directed H_gap F_directed F_gap H_values F_values f_value.
  destruct fuel as [|fuel]; [lia|]. rewrite composite_boundary_cmp.
  apply indexed_shape_arguments in H_values as [base row].
  assert (H_shape : evaluable_hom D names H) by (apply indexed_shape_arguments; now split).
  assert (partner_ends : evaluable D names (src F m) /\ evaluable D names (tgt F m)).
  { now apply evaluable_hom_face; [|lia]. }
  apply indexed_shape_arguments. split; [exact base|].
  intros i inside. rewrite composite_boundary_dimension in inside.
  unfold src, tgt. rewrite composite_boundary_nth by exact inside.
  pose proof (row i inside) as [src_value tgt_value]. unfold src, tgt in src_value, tgt_value.
  destruct (nth i (faces H) dface) as [[k s] t] eqn:original. cbn [fst snd] in *.
  destruct (i <? m) eqn:before; [now split|].
  destruct (i =? m) eqn:at_cut.
  - apply Nat.eqb_eq in at_cut. subst i. unfold composite_join.
    destruct after; cbn [fst snd]; unfold src, tgt; rewrite original; cbn [fst snd]; tauto.
  - apply Nat.ltb_ge in before. apply Nat.eqb_neq in at_cut.
    assert (prefix_dir : all_to (ty_of (upto i H))) by
      (apply directed_hom_prefix; assumption || lia).
    assert (prefix_shape : evaluable_hom D names (upto i H)) by now apply evaluable_hom_upto.
    assert (prefix_dim : dim (upto i H) = i) by (rewrite upto_dimension; lia).
    assert (normal : forall flag u, evaluable D names u ->
      evaluable D names (term (cmp_ fuel flag m (Cel (upto i H) u) (Cel F f)))).
    { intros flag u u_value. eapply composite_term_evaluable; try eassumption; try lia.
      now destruct flag. }
    unfold cmp_face. destruct after.
    + split; now apply normal.
    + destruct (i =? S m) eqn:swap; [|split; now apply normal].
      apply Nat.eqb_eq in swap.
      assert (source_target : evaluable D names (tgt (upto i H) m)).
      { apply (Logic.proj2 (evaluable_hom_face D names (upto i H) m prefix_shape ltac:(lia))). }
      split; eapply composite_term_evaluable; try eassumption; lia.
Qed.
