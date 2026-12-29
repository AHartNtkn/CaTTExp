(* The unique value of each generic nullary whisk coherence. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowEndpointTyping ArrowMoveScope CompositeScope
  ContractionReflexivityTyping NullaryWhiskCoherence NullaryWhiskTemplate NullaryWhiskTemplateFree ReflexivityEquality
  RenamingSyntax Substitution WhiskScope.
Import ListNotations.

Local Lemma nullary_template_gap_bound (left : list tm) X right : length left < length (left ++ X :: right).
Proof. rewrite length_app. cbn [length]. lia. Qed.

Local Lemma nullary_lower_inputs H :
  map (lower (S (nullary_template_depth H))) (vs 0 (length (inputs H))) =
  map var (nullary_whisk_inputs H).
Proof.
  unfold vs, nullary_whisk_inputs. rewrite map_map.
  rewrite <- ContractionReflexivityTyping.reflexivity_reverse_indices, map_map.
  apply map_ext_in. intros i _. unfold lower. cbn [ren tr_tm]. f_equal.
  unfold nullary_template_depth, nullary_template_offset, nullary_whisk_root, nullary_whisk_plug. lia.
Qed.

Local Lemma nullary_lower_input_parts H :
  gap_of H < length (inputs H) ->
  map (lower (S (nullary_template_depth H))) (nullary_template_left H ++ nullary_template_right H) =
  map var (nullary_whisk_left H ++ nullary_whisk_right H).
Proof.
  intros gap. set (g := gap_of H). set (n := length (inputs H)).
  assert (levels : vs 0 n = nullary_template_left H ++ vs g (n - g)).
  { unfold nullary_template_left, vs. fold g. rewrite <- map_app.
    change (map var (seq 0 n) = map var (seq 0 g ++ seq (0+g) (n-g))).
    rewrite <- seq_app. now replace (g + (n-g)) with n by (unfold n, g; lia). }
  assert (prefix : nullary_template_left H = firstn g (vs 0 n)).
  { rewrite levels, firstn_app. unfold nullary_template_left. fold g.
    rewrite vs_length, Nat.sub_diag. cbn [firstn app]. rewrite app_nil_r.
    now rewrite firstn_all2 by (rewrite vs_length; lia). }
  assert (suffix : nullary_template_right H = skipn (S g) (vs 0 n)).
  { rewrite levels. unfold nullary_template_right. fold n g.
    replace (n - g) with (S (n - S g)) by lia.
    change (vs g (S (n - S g))) with (var g :: vs (S g) (n - S g)).
    unfold nullary_template_left. fold g. rewrite skipn_app, vs_length. replace (S g - g) with 1 by lia.
    rewrite skipn_all2 by (rewrite vs_length; lia). reflexivity. }
  rewrite map_app, prefix, suffix, <- firstn_map, <- skipn_map, nullary_lower_inputs.
  unfold nullary_whisk_left, nullary_whisk_right. now rewrite firstn_map, skipn_map, map_app.
Qed.

Local Lemma nullary_template_labels_snoc H k t u :
  let K := with_face H k t u in
  nullary_whisk_plug K = S (S (nullary_whisk_plug H)) /\
  nullary_whisk_root K = S (S (nullary_whisk_root H)) /\
  nullary_whisk_slot K = S (S (nullary_whisk_slot H)) /\
  nullary_whisk_inputs K = map (Nat.add 2) (nullary_whisk_inputs H) /\
  nullary_whisk_left K = map (Nat.add 2) (nullary_whisk_left H) /\
  nullary_whisk_right K = map (Nat.add 2) (nullary_whisk_right H).
Proof.
  cbn zeta. set (K := with_face H k t u).
  assert (plug : nullary_whisk_plug K = S (S (nullary_whisk_plug H))).
  { unfold K, nullary_whisk_plug. rewrite with_face_dimension. lia. }
  assert (output : nullary_whisk_root K = S (S (nullary_whisk_root H))).
  { unfold nullary_whisk_root. now rewrite plug. }
  assert (slot : nullary_whisk_slot K = S (S (nullary_whisk_slot H))).
  { unfold nullary_whisk_slot. rewrite output. reflexivity. }
  assert (ins : nullary_whisk_inputs K = map (Nat.add 2) (nullary_whisk_inputs H)).
  { unfold nullary_whisk_inputs. rewrite output, map_rev.
    change (length (inputs K)) with (length (inputs H)).
    rewrite <- (seq_shift _ (S (S (nullary_whisk_root H)))), <- (seq_shift _ (S (nullary_whisk_root H))), map_map.
    reflexivity. }
  repeat split; try assumption.
  - unfold nullary_whisk_left. rewrite ins, firstn_map. reflexivity.
  - unfold nullary_whisk_right. rewrite ins, skipn_map. reflexivity.
Qed.

Local Lemma result_map_labels left X right Z :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) [] in
  nullary_template_result H = maps (map var (nullary_whisk_left H ++ nullary_whisk_right H))
    (var (nullary_whisk_root H)).
Proof.
  cbn zeta. rewrite nullary_template_result_base, nullary_lower_input_parts.
  - reflexivity.
  - apply nullary_template_gap_bound.
Qed.

Local Lemma result_shape left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  base_of (view (nullary_template_result H)) =
    Some (map var (nullary_whisk_left H ++ nullary_whisk_right H), var (nullary_whisk_root H)) /\
  levels (nullary_template_result H) = dim H.
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. now rewrite result_map_labels.
  - set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    set (K := with_face H k t u).
    change (base_of (view (nullary_template_result K)) =
      Some (map var (nullary_whisk_left K ++ nullary_whisk_right K), var (nullary_whisk_root K)) /\
      levels (nullary_template_result K) = dim K).
    pose proof (nullary_template_result_snoc left X right Z fs k t u) as result. cbn zeta in result. fold H K in result.
    destruct IH as [base level].
    destruct (nullary_template_labels_snoc H k t u) as (_ & root & _ & _ & before & after).
    fold K in root, before, after. rewrite result. cbn [view base_of levels].
    split.
    + unfold wk_ty. rewrite view_ren_base, base. cbn [option_map].
      rewrite before, after, root, <- map_app, !map_map. reflexivity.
    + change (S (levels (wk_ty 2 (nullary_template_result H))) = dim K).
      assert (levels_wk : forall A m, levels (wk_ty m A) = levels A).
      { induction A; intro m; cbn [wk_ty ren_ty tr_ty levels]; now auto. }
      unfold K. now rewrite with_face_dimension, levels_wk, level.
Qed.

Local Definition endpoint_argument_index (b : bool) (c : nat) :=
  match c with 0 => if b then 1 else 2 | S c => S (S (S c)) end.

Local Lemma endpoint_argument_value H (b : bool) c :
  c < S (nullary_template_depth H) ->
  nth c (var (if b then 1 else 2) :: vs 3 (nullary_template_depth H)) (var 0) =
    var (endpoint_argument_index b c).
Proof.
  intros bound. destruct c as [|c]; [reflexivity|].
  cbn [nth]. unfold vs. rewrite ReflexivityEquality.reflexivity_argument_at by lia. reflexivity.
Qed.

Local Lemma template_names_depth Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  length (nullary_whisk_context H) = S (nullary_template_depth H).
Proof.
  cbn zeta. rewrite nullary_whisk_context_length.
  unfold nullary_template_depth, nullary_template_offset, nullary_whisk_root, nullary_whisk_plug.
  cbn [inputs base_of]. lia.
Qed.

Local Lemma inputs_declared Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  forall c, In c (nullary_whisk_inputs H) ->
  nullary_whisk_plug H < c /\ In c (nullary_whisk_names H).
Proof.
  cbn zeta. intros c inside. unfold nullary_whisk_inputs in inside. apply in_rev, in_seq in inside.
  unfold nullary_whisk_names. rewrite nullary_whisk_context_length. split; [|apply in_seq].
  all: unfold nullary_whisk_root in *; cbn [inputs base_of] in inside; lia.
Qed.

Local Lemma template_singleton Xs Z g fs (D : look) :
  g < length Xs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  (forall c, D c = nullary_whisk_look H c) ->
  let p := nullary_whisk_plug H in let Y := nullary_whisk_root H in
  let left := nullary_whisk_left H in let right := nullary_whisk_right H in
  let G := nullary_whisk_generator p left right in
  (dim H = 0 -> exactly_one (is_map D (nullary_whisk_names H) (left ++ right) Y) [G 0]) /\
  (forall B s t, D 0 = cell To g B (var s) (var t) -> s <> t ->
    exactly_one (is_cell D (nullary_whisk_names H) g (left ++ right) Y (S (levels B)) [G s] [G t]) [G 0]).
Proof.
  intros gap directed. cbn zeta. set (H := Hom (Some (Xs,Z)) g fs). intros lookup.
  set (p := nullary_whisk_plug H). set (X := nullary_whisk_slot H). set (Y := nullary_whisk_root H).
  set (left := nullary_whisk_left H). set (right := nullary_whisk_right H).
  destruct (nullary_whisk_input_split Xs Z g fs gap) as [partition left_size].
  destruct (nullary_whisk_lookup_declarations Xs Z g fs) as (outer & plug & objects).
  destruct (nullary_whisk_name_bounds Xs Z g fs gap)
    as (p_nonzero & outputs & external_X & external_Y & top_name & plug_name & slot_name & output_name & external).
  fold H p X Y left right in partition, left_size, outer, plug, objects, p_nonzero, outputs,
    external_X, external_Y, top_name, plug_name, slot_name, output_name, external.
  assert (outer_base : forall c, c < p -> base_of (view (D c)) = Some (map var (left ++ X :: right), var Y)).
  { intros c small. rewrite lookup, <- partition. exact (Logic.proj1 (outer c small)). }
  assert (top_directed : all_to (D 0)).
  { rewrite lookup. exact (Logic.proj1 (Logic.proj2 (outer 0 ltac:(lia))) directed). }
  assert (top_level : levels (D 0) = dim H).
  { rewrite lookup. exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (Logic.proj2 (outer 0 ltac:(lia))))) eq_refl). }
  assert (highest : forall c, c < p -> levels (D c) = dim H -> c = 0).
  { intros c small same. rewrite lookup in same.
    exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (Logic.proj2 (outer c small)))) same). }
  assert (ext : Forall (fun c => In c (nullary_whisk_names H) /\ D c = star) (left ++ right)).
  { eapply Forall_impl; [|exact external]. intros c [found obs]. rewrite lookup. now split. }
  assert (plug_type : D p = maps [] (var X)) by now rewrite lookup.
  assert (object_type : forall c, p < c -> D c = star) by (intros c greater; now rewrite lookup, objects).
  split.
  - intro degree. eapply (nullary_whisk_exactly_one_map D _ p X Y left right); try eassumption.
    + now rewrite top_level.
    + intros c small same. apply highest; [exact small|now rewrite degree].
  - intros B s t binding different. rewrite <- left_size in binding |- *.
    eapply (nullary_whisk_exactly_one_cell D _ p X Y left right); try eassumption.
    intros c small same. apply highest; [exact small|].
    rewrite <- top_level, binding. exact same.
Qed.

Local Lemma lower_endpoint_value left X right Z fs t u (D : look) (b : bool) :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let K := with_face H To t u in
  let st := nullary_whisk_state H in
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  (forall c, D c = nullary_whisk_look K c) ->
  the_cell (now (nullary_whisk_context H) st) (nullary_whisk_names H) (nullary_template_result H)
    [nullary_whisk_generator (nullary_whisk_plug H) (nullary_whisk_left H) (nullary_whisk_right H) 0] ->
  value_of D (nullary_whisk_names K)
    (lower (S (nullary_template_depth H + 2))
      (nullary_symbolic_endpoint H (var (if b then S (nullary_template_depth H) else nullary_template_depth H))))
    [nullary_whisk_generator (nullary_whisk_plug K) (nullary_whisk_left K) (nullary_whisk_right K) (if b then 1 else 2)].
Proof.
  cbn zeta. set (H := Hom _ _ _). set (K := with_face H To t u).
  intros directed lookup old_cell.
  pose proof (nullary_symbolic_endpoint_lower left X right Z fs b) as symbolic. cbn zeta in symbolic.
  fold H in symbolic. rewrite symbolic.
  set (ρ := endpoint_argument_index b).
  set (p := nullary_whisk_plug H). set (p' := nullary_whisk_plug K).
  set (Y' := nullary_whisk_root K). set (X' := nullary_whisk_slot K).
  set (ns := nullary_whisk_inputs K). set (names := nullary_whisk_names K).
  destruct (nullary_template_labels_snoc H To t u) as (plug_shift & root_shift & slot_shift & inputs_shift & left_shift & right_shift).
  fold K p p' Y' X' ns in plug_shift, root_shift, slot_shift, inputs_shift.
  fold K in left_shift, right_shift.
  assert (gap : length left < length (left ++ X :: right)) by apply nullary_template_gap_bound.
  assert (directed_K : Forall (fun f : kind * tm * tm => fst (fst f) = To) (fs ++ [(To,t,u)])).
  { apply Forall_app. split; [exact directed|repeat constructor]. }
  destruct (nullary_whisk_lookup_declarations (left ++ X :: right) Z (length left) (fs ++ [(To,t,u)]))
    as (new_globe & new_plug & new_objects).
  change (forall c, c < p' ->
    base_of (view (nullary_whisk_look K c)) = Some (map var ns, var Y') /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) (fs ++ [(To,t,u)]) ->
      all_to (nullary_whisk_look K c)) /\ levels (nullary_whisk_look K c) <= dim K /\
    (levels (nullary_whisk_look K c) = dim K <-> c = 0)) in new_globe.
  change (nullary_whisk_look K p' = maps [] (var X')) in new_plug.
  change (forall c, p' < c -> nullary_whisk_look K c = star) in new_objects.
  destruct (nullary_whisk_name_bounds (left ++ X :: right) Z (length left) (fs ++ [(To,t,u)]) gap)
    as (_ & _ & _ & _ & _ & _ & slot_member & output_member & _).
  change (In X' names) in slot_member. change (In Y' names) in output_member.
  assert (all_inputs : Forall (fun i => In i names) ns).
  { apply Forall_forall. intros i inside.
    exact (Logic.proj2 (inputs_declared (left ++ X :: right) Z (length left) (fs ++ [(To,t,u)]) i inside)). }
  assert (old_context_length :
    length (nullary_whisk_context K) = S (S (length (nullary_whisk_context H)))).
  { unfold K, H. now rewrite nullary_whisk_context_snoc. }
  assert (member : forall c, In c (nullary_whisk_names H) -> In (ρ c) names).
  { unfold nullary_whisk_names, names. intros c inside.
    apply in_seq in inside. apply in_seq. rewrite old_context_length.
    unfold ρ. destruct c, b; cbn [endpoint_argument_index]; lia. }
  assert (positive : p <> 0) by (unfold p, nullary_whisk_plug; lia).
  assert (ρ_nonzero : forall c, c <> 0 -> ρ c = 2 + c).
  { intros [|c] different; [contradiction|reflexivity]. }
  assert (ρ_plug : ρ p = p') by (rewrite ρ_nonzero, plug_shift; [reflexivity|exact positive]).
  assert (ρ_ins : map ρ (nullary_whisk_inputs H) = ns).
  { rewrite inputs_shift. apply map_ext_in. intros i inside. apply ρ_nonzero.
    pose proof (Logic.proj1 (inputs_declared (left ++ X :: right) Z (length left) fs i inside)) as bound.
    fold H p in bound. lia. }
  set (v := fun c => if c <? p then [GN (ρ c) (map GE ns)]
      else if c =? p then [GN (ρ c) []] else [GE (ρ c)]).
  assert (values : forall c, In c (nullary_whisk_names H) ->
    value_of D names (var (ρ c)) (v c)).
  { intros c inside. unfold v. destruct (c <? p) eqn:globe.
    - apply Nat.ltb_lt in globe.
      assert (within : ρ c < p').
      { unfold ρ. rewrite plug_shift. destruct c, b; cbn [endpoint_argument_index]; lia. }
      destruct (new_globe _ within) as (base & all_to & _).
      apply value_var with (Y := Y'); try assumption.
      + now apply member.
      + rewrite lookup. exact base.
      + rewrite lookup. now apply all_to.
    - apply Nat.ltb_ge in globe. destruct (c =? p) eqn:plug.
      + apply Nat.eqb_eq in plug. subst c. rewrite ρ_plug.
        apply value_var with (Xs := []) (Y := X'); [rewrite <- ρ_plug; now apply member|constructor|exact slot_member| |].
        all: now rewrite lookup, new_plug.
      + apply Nat.eqb_neq in plug. apply value_ob; [now apply member|].
        rewrite lookup, new_objects; [reflexivity|].
        rewrite ρ_nonzero, plug_shift; lia. }
  pose proof (nullary_whisk_input_split (left ++ X :: right) Z (length left) fs gap) as [split_ins _].
  fold H in split_ins.
  assert (external : forall c, In c (nullary_whisk_left H ++ nullary_whisk_right H) -> p < c).
  { intros c found.
    assert (inside : In c (nullary_whisk_inputs H)).
    { rewrite split_ins. apply in_app_or in found as [before|after]; apply in_or_app; [now left|now right; right]. }
    exact (Logic.proj1 (inputs_declared (left ++ X :: right) Z (length left) fs c inside)). }
  assert (value_shape :
    flat_map (image v) [nullary_whisk_generator p (nullary_whisk_left H) (nullary_whisk_right H) 0] =
    [nullary_whisk_generator p' (nullary_whisk_left K) (nullary_whisk_right K) (if b then 1 else 2)]).
  { assert (args : forall c, In c (nullary_whisk_left H ++ nullary_whisk_right H) -> v c = [GE (ρ c)]).
    { intros c found. apply external in found. unfold v.
      rewrite (Logic.proj2 (Nat.ltb_ge c p)), (Logic.proj2 (Nat.eqb_neq c p)) by lia. reflexivity. }
    assert (plug : v p = [GN (ρ p) []]).
    { unfold v. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. }
    assert (top : v 0 = [GN (ρ 0) (map GE (map ρ (nullary_whisk_left H ++ nullary_whisk_slot H :: nullary_whisk_right H)))]).
    { unfold v. rewrite (Logic.proj2 (Nat.ltb_lt 0 p)) by lia. now rewrite <- split_ins, ρ_ins. }
    pose proof (nullary_whisk_value_image v ρ p (nullary_whisk_left H) (nullary_whisk_slot H)
      (nullary_whisk_right H) 0 args plug top) as grafted.
    assert (shift_external : forall xs, List.incl xs (nullary_whisk_left H ++ nullary_whisk_right H) ->
      map ρ xs = map (Nat.add 2) xs).
    { intros xs incl_xs. apply map_ext_in. intros c found.
      apply ρ_nonzero. pose proof (external c (incl_xs c found)). lia. }
    rewrite grafted, ρ_plug, left_shift, right_shift, !shift_external; [reflexivity| |].
    all: intros c found; apply in_or_app; auto. }
  change (value_of D names
    (coh (nullary_whisk_context H) (nullary_template_result H) (var (if b then 1 else 2) :: vs 3 (nullary_template_depth H)))
    [nullary_whisk_generator p' (nullary_whisk_left K) (nullary_whisk_right K) (if b then 1 else 2)]).
  rewrite <- value_shape.
  eapply value_coh with (st := nullary_whisk_state H).
  - exact (nullary_whisk_ct (left ++ X :: right) Z (length left) fs gap directed).
  - change (the_cell (now (nullary_whisk_context H) (nullary_whisk_state H)) (nullary_whisk_names H)
      (sub_ty var (nullary_template_result H))
      [nullary_whisk_generator p (nullary_whisk_left H) (nullary_whisk_right H) 0]).
    rewrite sub_ty_identity by (intro i; reflexivity). exact old_cell.
  - intros c inside. change (In c (nullary_whisk_names H)) in inside.
    rewrite endpoint_argument_value.
    + exact (values c inside).
    + unfold nullary_whisk_names in inside. apply in_seq in inside as [_ inside].
      pose proof (template_names_depth (left ++ X :: right) Z (length left) fs) as width.
      fold H in width. now rewrite width in inside.
Qed.

Theorem nullary_whisk_template_cell left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  forall D, (forall c, D c = nullary_whisk_look H c) ->
  the_cell D (nullary_whisk_names H) (nullary_template_result H)
    [nullary_whisk_generator (nullary_whisk_plug H) (nullary_whisk_left H) (nullary_whisk_right H) 0].
Proof.
  pose proof (nullary_template_gap_bound left X right) as gap.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros directed. cbn zeta. intros D lookup.
    rewrite result_map_labels. apply Coherence.one_map.
    exact ((Logic.proj1 (template_singleton (left ++ X :: right) Z (length left) [] D gap directed lookup)) eq_refl).
  - intros directed. pose proof directed as appended. apply Forall_app in directed as [directed last].
    pose proof (Forall_inv last) as kind. cbn in kind. subst k.
    set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    set (K := with_face H To t u).
    cbn zeta. intros D lookup.
    change (forall c, D c = nullary_whisk_look K c) in lookup.
    change (the_cell D (nullary_whisk_names K) (nullary_template_result K)
      [nullary_whisk_generator (nullary_whisk_plug K) (nullary_whisk_left K) (nullary_whisk_right K) 0]).
    pose proof (nullary_template_result_snoc left X right Z fs To t u) as result.
    cbn zeta in result. fold H K in result.
    pose proof (result_shape left X right Z (fs ++ [(To,t,u)])) as result_metadata.
    change (base_of (view (nullary_template_result K)) = Some
      (map var (nullary_whisk_left K ++ nullary_whisk_right K), var (nullary_whisk_root K)) /\
      levels (nullary_template_result K) = dim K) in result_metadata.
    rewrite result in result_metadata.
    destruct result_metadata as [base degree].
    cbn [view base_of levels] in base, degree.
    rewrite result.
    eapply Coherence.one_cell; [exact base| | |].
    + eapply (lower_endpoint_value left X right Z fs t u D false); [exact directed|exact lookup|].
      apply IH; [exact directed|apply nullary_whisk_now].
    + eapply (lower_endpoint_value left X right Z fs t u D true); [exact directed|exact lookup|].
      apply IH; [exact directed|apply nullary_whisk_now].
    + pose proof (template_singleton (left ++ X :: right) Z (length left) (fs ++ [(To,t,u)]) D gap appended lookup) as [_ unique].
      destruct (nullary_whisk_lookup_snoc (left ++ X :: right) Z (length left) fs To t u) as (_ & _ & top).
      fold H K in top.
      assert (top_D : D 0 = cell To (length left) (D 2) (var 2) (var 1)) by now rewrite !lookup.
      assert (degree_D : S (levels (D 2)) = dim K).
      { change (levels (cell To (length left) (D 2) (var 2) (var 1)) = dim K).
        rewrite <- top_D, lookup.
        pose proof (Logic.proj1 (nullary_whisk_lookup_declarations
          (left ++ X :: right) Z (length left) (fs ++ [(To,t,u)])) 0
          ltac:(unfold nullary_whisk_plug; lia)) as (_ & _ & _ & top_degree).
        exact (Logic.proj2 top_degree eq_refl). }
      rewrite degree, <- degree_D.
      exact (unique (D 2) 2 1 top_D ltac:(discriminate)).
Qed.

Theorem nullary_whisk_template_coherent left X right Z fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  coherent (nullary_whisk_context H) (nullary_template_result H).
Proof.
  intros directed. cbn zeta. set (H := Hom _ _ _).
  destruct (nullary_whisk_template_free left X right Z fs) as [free_context free_result].
  split; [apply nullary_whisk_template_nonstar|]. split; [exact free_context|]. split; [exact free_result|].
  exists (nullary_whisk_state H). split.
  - apply nullary_whisk_ct; [apply nullary_template_gap_bound|exact directed].
  - unfold SC.
    change (exists z, the_cell (now (nullary_whisk_context H) (nullary_whisk_state H)) (nullary_whisk_names H)
      (sub_ty var (nullary_template_result H)) z).
    rewrite sub_ty_identity by (intro i; reflexivity).
    eexists. apply nullary_whisk_template_cell; [exact directed|apply nullary_whisk_now].
Qed.
