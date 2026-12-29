(* The declaration lookups of the generic context emitted by [tens_cel]. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel ArrowMoveScope ArrowTensorMapShape ArrowTensorTopCells
  CompositeScope ContractionReflexivityTyping NamedScope NullaryWhiskTemplate
  ReflexivityTemplate RenamingSyntax.
Import ListNotations.

Definition arrow_tensor_template_ctx H :=
  let G := generic 0 H in let o := shape_size H in
  let I := var (gap_of H) in
  tel_ctx (generic_ctx 0 H ++
    [ty_of G; maps [] I; maps [] I; cell To 0 (maps [] I) (var (S o)) (var (S (S o)))]).

Definition arrow_tensor_template_look H := tyat (arrow_tensor_template_ctx H).
Definition arrow_tensor_template_names H := seq 0 (length (arrow_tensor_template_ctx H)).
Definition arrow_tensor_template_output H := 4 + 2 * dim H.

Lemma arrow_tensor_template_context left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let o := 2 * dim H in let r := length right in
  arrow_tensor_template_ctx H =
    cell To 0 (arrow_map_nullary (3+o) r) (var 1) (var 0) ::
    arrow_map_nullary (2+o) r :: arrow_map_nullary (1+o) r :: reflexivity_context H.
Proof.
  cbn zeta. set (l := length left). set (r := length right).
  set (H := Hom _ _ _). set (o := 2 * dim H).
  assert (size : shape_size H = S (l + S r) + o).
  { unfold H, o, shape_size. cbn [base_of]. now rewrite length_app. }
  unfold arrow_tensor_template_ctx. rewrite tel_ctx_app, generic_ctx_length.
  change (gap_of H) with l. fold (reflexivity_shape_context H). cbn [tel_ctx_from].
  fold (reflexivity_shape_type H). rewrite <- (Nat.add_1_l (shape_size H)) at 2.
  assert (nullary : forall k, lower_ty (k + shape_size H) (maps [] (var l)) = arrow_map_nullary (k+o) r).
  { intros k. rewrite size. replace (k + (S (l+S r) + o)) with ((k+o) + S (l+S r)) by lia.
    apply arrow_map_lower_nullary. }
  change (cell To 0 (lower_ty (3 + shape_size H) (maps [] (var l)))
    (var (3 + shape_size H - 1 - S (shape_size H)))
    (var (3 + shape_size H - 1 - S (S (shape_size H)))) ::
    lower_ty (2+shape_size H) (maps [] (var l)) ::
    lower_ty (1+shape_size H) (maps [] (var l)) ::
    reflexivity_context H =
    cell To 0 (arrow_map_nullary (3+o) r) (var 1) (var 0) ::
    arrow_map_nullary (2+o) r :: arrow_map_nullary (1+o) r :: reflexivity_context H).
  rewrite !nullary.
  now replace (3 + shape_size H - 1 - S (shape_size H)) with 1 by lia;
    replace (3 + shape_size H - 1 - S (S (shape_size H))) with 0 by lia.
Qed.

Lemma arrow_tensor_template_context_length left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  length (arrow_tensor_template_ctx H) =
  arrow_tensor_template_output H + S (S (length left + length right)).
Proof.
  cbn zeta. rewrite arrow_tensor_template_context. unfold reflexivity_context, reflexivity_shape_context.
  cbn [length]. rewrite tel_ctx_length, generic_ctx_length.
  unfold arrow_tensor_template_output, shape_size. cbn [base_of].
  rewrite length_app. cbn [length]. lia.
Qed.

Lemma arrow_tensor_template_interval_lookup left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := arrow_tensor_template_look H in
  let B := arrow_map_nullary (arrow_tensor_template_output H) (length right) in
  D 0 = cell To 0 B (var 2) (var 1) /\ D 1 = B /\ D 2 = B.
Proof.
  cbn zeta. unfold arrow_tensor_template_look. rewrite arrow_tensor_template_context.
  cbn [tyat nth_error]. unfold arrow_tensor_template_output.
  set (o := 2 * dim (Hom (Some (left ++ X :: right,Z)) (length left) fs)).
  set (r := length right).
  change (cell To 0 (wk_ty 1 (arrow_map_nullary (3+o) r)) (var 2) (var 1) =
    cell To 0 (arrow_map_nullary (4+o) r) (var 2) (var 1) /\
    wk_ty 2 (arrow_map_nullary (2+o) r) = arrow_map_nullary (4+o) r /\
    wk_ty 3 (arrow_map_nullary (1+o) r) = arrow_map_nullary (4+o) r).
  rewrite !arrow_map_nullary_weaken. now repeat split.
Qed.

Lemma arrow_tensor_template_outer_lookup left X right Z fs c :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  arrow_tensor_template_look H (3+c) = wk_ty 3 (tyat (reflexivity_context H) c).
Proof.
  cbn zeta. unfold arrow_tensor_template_look. rewrite arrow_tensor_template_context.
  exact (reflexivity_prefix_lookup [_;_;_] _ c).
Qed.

Local Lemma reflexivity_outer_declarations left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := tyat (reflexivity_context H) in let o := S (2 * dim H) in
  (forall c, c < o ->
    base_of (view (D c)) = base_of (view (arrow_map_base o (length left) (length right))) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= dim H /\ (levels (D c) = dim H <-> c = 0)) /\
  (forall c, o <= c -> D c = star).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta.
    destruct (reflexivity_shape_map_base (left ++ X :: right) Z (length left)) as (C & A & _).
    unfold reflexivity_context. rewrite C, A. rewrite length_app. cbn [length].
    split.
    + intros c small. change (c < 1) in small. replace c with 0 by lia.
      change (base_of (view (wk_ty 1 (reflexivity_map_indices (length left + S (length right)) 0))) =
        base_of (view (arrow_map_base 1 (length left) (length right))) /\
        (Forall (fun f : kind * tm * tm => fst (fst f) = To) [] ->
          all_to (wk_ty 1 (reflexivity_map_indices (length left + S (length right)) 0))) /\
        levels (wk_ty 1 (reflexivity_map_indices (length left + S (length right)) 0)) <= 0 /\
        (levels (wk_ty 1 (reflexivity_map_indices (length left + S (length right)) 0)) = 0 <-> 0 = 0)).
      rewrite reflexivity_map_indices_weaken.
      unfold reflexivity_map_indices, arrow_map_base. now rewrite arrow_map_sources_seq.
    + intros [|c] greater; [inversion greater|]. unfold tyat. cbn [nth_error].
      destruct (nth_error (repeat star (S (length left + S (length right)))) c) eqn:found; [|reflexivity].
      apply nth_error_In, repeat_spec in found. now subst.
  - set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
    set (K := with_face H k t u).
    set (o := S (2 * dim H)).
    set (D := tyat (reflexivity_context H)).
    set (E := tyat (reflexivity_context K)).
    set (g := length left). set (r := length right).
    cbn zeta in *. destruct IH as (older & objects).
    change ((forall c, c < S (2 * dim K) ->
      base_of (view (E c)) = base_of (view (arrow_map_base (S (2 * dim K)) g r)) /\
      (Forall (fun f : kind * tm * tm => fst (fst f) = To) (fs ++ [(k,t,u)]) -> all_to (E c)) /\
      levels (E c) <= dim K /\ (levels (E c) = dim K <-> c = 0)) /\
      (forall c, S (2 * dim K) <= c -> E c = star)).
    assert (new_dim : dim K = S (dim H)) by (unfold K; apply with_face_dimension).
    assert (new_names : S (2 * dim K) = S (S o)) by (rewrite new_dim; unfold o; lia).
    assert (shift : forall c, E (S (S c)) = wk_ty 2 (D c)).
    { intro c. unfold D, E, K. rewrite reflexivity_context_add_face.
      exact (reflexivity_prefix_lookup [_;_] _ c). }
    assert (faces : E 1 = E 2 /\ E 0 = cell k g (E 2) (var 2) (var 1)).
    { unfold E, K. rewrite reflexivity_context_add_face. cbn [tyat nth_error].
      rewrite !wk_ty_plus. change (wk_ty 3 (reflexivity_shape_type H) = wk_ty 3 (reflexivity_shape_type H) /\
        cell k g (wk_ty 1 (wk_ty 2 (reflexivity_shape_type H))) (var 2) (var 1) =
          cell k g (wk_ty 3 (reflexivity_shape_type H)) (var 2) (var 1)).
      now rewrite wk_ty_plus. }
    destruct faces as [parallel tip]. rewrite new_names, new_dim.
    assert (former : forall c, c < o ->
      base_of (view (E (S (S c)))) = base_of (view (arrow_map_base (S (S o)) g r)) /\
      (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (E (S (S c)))) /\
      levels (E (S (S c))) <= dim H /\ (levels (E (S (S c))) = dim H <-> c = 0)).
    { intros c small. destruct (older c small) as (base & directed & level & top).
      rewrite shift.
      destruct (NullaryWhiskTemplate.lookup_wk_shape 2 (D c)) as [wk_directed wk_level].
      rewrite wk_directed, wk_level. split; [|exact (conj directed (conj level top))].
      fold D o g r in base. unfold wk_ty. rewrite view_ren_base, base.
      exact (eq_trans (eq_sym (view_ren_base (Nat.add 2) (arrow_map_base o g r)))
        (f_equal (fun A => base_of (view A)) (arrow_map_base_weaken 2 o g r))). }
    split.
    + intros [|[|c]] small.
      * destruct (former 0 ltac:(unfold o; lia)) as (base & directed & level & top).
        rewrite tip. cbn [levels view base_of]. split; [exact base|].
        split.
        -- rewrite Forall_app. intros [all last]. pose proof (Forall_inv last) as kind.
           cbn in kind. split; [exact kind|now apply directed].
        -- pose proof (Logic.proj2 top eq_refl). lia.
      * rewrite parallel.
        destruct (former 0 ltac:(unfold o; lia)) as (base & directed & level & top).
        split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- lia.
      * destruct (former c ltac:(lia)) as (base & directed & level & top).
        split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- lia.
    + intros [|[|c]] large; try lia. now rewrite shift, objects by lia.
Qed.

Lemma arrow_tensor_template_lookup_declarations left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := arrow_tensor_template_look H in let o := arrow_tensor_template_output H in
  (forall c, 3 <= c < o ->
    base_of (view (D c)) = base_of (view (arrow_map_base o (length left) (length right))) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= dim H /\ (levels (D c) = dim H <-> c = 3)) /\
  (forall c, o <= c -> D c = star).
Proof.
  cbn zeta. set (H := Hom _ _ _). set (D := arrow_tensor_template_look H).
  set (o := S (2 * dim H)). set (p := arrow_tensor_template_output H).
  assert (shift_names : p = 3 + o) by reflexivity.
  destruct (reflexivity_outer_declarations left X right Z fs) as (outer & objects).
  fold H o in outer, objects.
  split.
  - intros c [lower upper]. replace c with (3+(c-3)) by lia.
    pose proof (arrow_tensor_template_outer_lookup left X right Z fs (c-3)) as row. cbn zeta in row. fold H D in row.
    destruct (outer (c-3) ltac:(lia)) as (base & directed & level & highest).
    rewrite row. destruct (NullaryWhiskTemplate.lookup_wk_shape 3 (tyat (reflexivity_context H) (c-3))) as [kind degree].
    rewrite kind, degree. split.
    + unfold wk_ty. rewrite view_ren_base, base.
      exact (eq_trans (eq_sym (view_ren_base (Nat.add 3) (arrow_map_base o (length left) (length right))))
        (f_equal (fun A => base_of (view A)) (arrow_map_base_weaken 3 o (length left) (length right)))).
    + split; [exact directed|]. split; [exact level|]. rewrite highest. lia.
  - intros c lower. replace c with (3+(c-3)) by lia.
    pose proof (arrow_tensor_template_outer_lookup left X right Z fs (c-3)) as row. cbn zeta in row. fold H D in row.
    now rewrite row, objects by lia.
Qed.

Lemma arrow_tensor_template_outer_faces left X right Z fs :
  0 < length fs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let D := arrow_tensor_template_look H in
  D 3 = cell To (length left) (D 5) (var 5) (var 4) /\ D 4 = D 5.
Proof.
  destruct fs as [|[[k t] u] fs] using rev_ind; [cbn [length]; lia|].
  intros _ directed. apply Forall_app in directed as [_ last].
  pose proof (Forall_inv last) as kind. cbn in kind. subst k.
  cbn zeta.
  pose proof (arrow_tensor_template_outer_lookup left X right Z (fs ++ [(To,t,u)]) 0) as at0.
  pose proof (arrow_tensor_template_outer_lookup left X right Z (fs ++ [(To,t,u)]) 1) as at1.
  pose proof (arrow_tensor_template_outer_lookup left X right Z (fs ++ [(To,t,u)]) 2) as at2.
  cbn zeta in at0, at1, at2. cbn [Nat.add] in at0, at1, at2. rewrite at0, at1, at2.
  set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs).
  change (wk_ty 3 (tyat (reflexivity_context (with_face H To t u)) 0) =
    cell To (length left) (wk_ty 3 (tyat (reflexivity_context (with_face H To t u)) 2)) (var 5) (var 4) /\
    wk_ty 3 (tyat (reflexivity_context (with_face H To t u)) 1) =
    wk_ty 3 (tyat (reflexivity_context (with_face H To t u)) 2)).
  rewrite reflexivity_context_add_face. unfold reflexivity_context. cbn [tyat nth_error]. rewrite !wk_ty_plus.
  set (A := reflexivity_shape_type H). change (gap_of H) with (length left).
  change (cell To (length left) (wk_ty 4 (wk_ty 2 A)) (var 5) (var 4) =
    cell To (length left) (wk_ty 6 A) (var 5) (var 4) /\ wk_ty 6 A = wk_ty 6 A).
  now rewrite !wk_ty_plus.
Qed.

Local Lemma template_map_word_injective (roots other : list nat) :
  map var roots = map var other -> roots = other.
Proof.
  intros same. apply (f_equal Decide.names) in same.
  rewrite !GeneratorChecks.names_vars in same. now injection same.
Qed.

Theorem arrow_tensor_template_top_exactly_one_iff left X right Z fs :
  0 < length fs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let o := arrow_tensor_template_output H in let l := length left in let r := length right in
  let left_names := arrow_map_left o l r in let right_names := arrow_map_right o r in
  let node := arrow_tensor_generator left_names right_names in
  let positive := [node 4 0; node 3 (if Nat.odd (dim H) then 2 else 1)] in
  let negative := [node 5 0; node 3 (if Nat.odd (dim H) then 1 else 2)] in
  forall (D : look), (forall c, D c = arrow_tensor_template_look H c) ->
  forall source target,
  exactly_one (is_cell D (arrow_tensor_template_names H) l (left_names ++ right_names) o (S (dim H))
    source target) [node 3 0] <-> Permutation (positive ++ source) (negative ++ target).
Proof.
  intros positive_dimension directed. cbn zeta. intros D reflect source target.
  set (H := Hom (Some (left ++ X :: right,Z)) (length left) fs) in *.
  set (l := length left). set (r := length right).
  set (o := arrow_tensor_template_output H). set (j := dim H).
  set (L := arrow_map_left o l r). set (R := arrow_map_right o r).
  set (I := arrow_map_slot o r). set (names := arrow_tensor_template_names H).
  set (outer := arrow_map_base o l r). set (inner := arrow_map_nullary o r).
  assert (gap : length L = l) by (unfold L, arrow_map_left; now rewrite length_rev, length_seq).
  assert (output_lower : 3 < o) by (unfold o, arrow_tensor_template_output; lia).
  assert (slot_above : o < I) by (unfold I, arrow_map_slot; lia).
  assert (slot_distinct : I <> o) by lia.
  assert (out_base : base_of (view outer) = Some (map var (L ++ I :: R), var o)) by reflexivity.
  assert (in_base : base_of (view inner) = Some (@nil tm, var I)) by reflexivity.
  destruct (arrow_tensor_template_lookup_declarations left X right Z fs) as (globe & objects).
  destruct (arrow_tensor_template_interval_lookup left X right Z fs) as (arrow_type & finish & start).
  destruct (arrow_tensor_template_outer_faces left X right Z fs positive_dimension directed) as (outer_top & _).
  fold H o l r outer inner in globe, objects, arrow_type, finish, start, outer_top.
  assert (interval : D 0 = cell To 0 inner (var 2) (var 1)) by now rewrite reflect.
  assert (ending : D 1 = inner) by now rewrite reflect.
  assert (starting : D 2 = inner) by now rewrite reflect.
  assert (top : D 3 = cell To l (D 5) (var 5) (var 4)) by now rewrite !reflect.
  assert (bounds : forall i, In i (L ++ R) -> o < i < o + S (S (l+r)) /\ i <> I).
  { exact (arrow_map_external_range o l r). }
  assert (available : forall c, c < o + S (S (l+r)) -> In c names).
  { unfold names, arrow_tensor_template_names. intros c bound.
    apply in_seq. pose proof (arrow_tensor_template_context_length left X right Z fs) as width.
    fold H o l r in width. rewrite width. lia. }
  assert (classify : forall c roots Y, base_of (view (D c)) = Some (map var roots, var Y) ->
    (roots = L ++ I :: R /\ Y = o) \/ (roots = [] /\ Y = I)).
  { intros c roots Y base.
    destruct c as [|[|[|c]]].
    - rewrite interval in base. change (base_of (view inner) = Some (map var roots,var Y)) in base.
      rewrite in_base in base. injection base as word_eq <-. right. split; [|reflexivity].
      now destruct roots.
    - rewrite ending, in_base in base. injection base as word_eq <-.
      right. split; [now destruct roots|reflexivity].
    - rewrite starting, in_base in base. injection base as word_eq <-.
      right. split; [now destruct roots|reflexivity].
    - destruct (Nat.lt_ge_cases (S (S (S c))) o) as [below|above].
      + pose proof (Logic.proj1 (globe (S (S (S c))) ltac:(lia))) as lookup.
        rewrite reflect, lookup, out_base in base. injection base as word_eq <-.
        left. split; [|reflexivity]. apply template_map_word_injective. symmetry. exact word_eq.
      + rewrite reflect, objects in base by lia. discriminate. }
  assert (outer_max : forall c, base_of (view (D c)) = Some (map var (L ++ I :: R), var o) ->
    levels (D c) <= j /\ (levels (D c) = j -> c = 3)).
  { intros [|[|[|c]]] binding.
    - rewrite interval in binding. change (base_of (view inner) = Some (map var (L ++ I :: R), var o)) in binding.
      rewrite in_base in binding. congruence.
    - rewrite ending, in_base in binding. congruence.
    - rewrite starting, in_base in binding. congruence.
    - destruct (Nat.lt_ge_cases (S (S (S c))) o) as [below|above].
      + rewrite reflect. destruct (globe (S (S (S c))) ltac:(lia)) as (_ & _ & graded & highest).
        split; [exact graded|apply highest].
      + rewrite reflect, objects in binding by lia. discriminate. }
  assert (inner_max : forall c, base_of (view (D c)) = Some (@nil tm, var I) ->
    levels (D c) <= 1 /\ (levels (D c) = 1 -> c = 0)).
  { intros [|[|[|c]]] binding.
    - rewrite interval. cbn [inner arrow_map_nullary levels]. lia.
    - rewrite ending. cbn [inner arrow_map_nullary levels]. lia.
    - rewrite starting. cbn [inner arrow_map_nullary levels]. lia.
    - destruct (Nat.lt_ge_cases (S (S (S c))) o) as [below|above].
      + pose proof (Logic.proj1 (globe (S (S (S c))) ltac:(lia))) as lookup.
        rewrite reflect, lookup, out_base in binding. congruence.
      + rewrite reflect, objects in binding by lia. discriminate. }
  assert (external : Forall (fun i => In i names /\ D i = star) (L ++ R)).
  { apply Forall_forall. intros i inside. destruct (bounds i inside) as [[above below] _].
    split; [now apply available|]. rewrite reflect. apply objects. lia. }
  destruct (globe 3 ltac:(lia)) as (top_base & top_directed & top_bound & top_highest).
  assert (top_degree : levels (D 3) = j) by (rewrite reflect; apply top_highest; reflexivity).
  rewrite <- gap in top |- *.
  eapply (arrow_tensor_top_exactly_one_iff D names L R I o j 3 0 5 4 2 1 (D 5)).
  - lia.
  - intro inside. exact (Logic.proj2 (bounds I inside) eq_refl).
  - intro inside. pose proof (Logic.proj1 (bounds o inside)). lia.
  - exact classify.
  - exact outer_max.
  - exact inner_max.
  - now rewrite reflect, top_base, out_base.
  - rewrite reflect. exact (top_directed directed).
  - exact top.
  - exact top_degree.
  -
    pose proof (arrow_tensor_template_outer_faces left X right Z fs positive_dimension directed) as [_ parallel].
    now rewrite !reflect.
  - discriminate.
  - exact interval.
  - exact external.
  - apply available. lia.
  - apply available. lia.
  - apply available. unfold I, arrow_map_slot. lia.
  - apply available. lia.
Qed.

Corollary arrow_tensor_template_top_exactly_one left X right Z fs :
  0 < length fs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  let o := arrow_tensor_template_output H in
  let L := arrow_map_left o (length left) (length right) in
  let R := arrow_map_right o (length right) in
  let node := arrow_tensor_generator L R in
  forall (D : look), (forall c, D c = arrow_tensor_template_look H c) ->
  exactly_one (is_cell D (arrow_tensor_template_names H) (length left) (L ++ R) o (S (dim H))
    [node 5 0; node 3 (if Nat.odd (dim H) then 1 else 2)]
    [node 4 0; node 3 (if Nat.odd (dim H) then 2 else 1)]) [node 3 0].
Proof.
  intros positive directed. cbn zeta. intros D lookup.
  apply (arrow_tensor_template_top_exactly_one_iff left X right Z fs positive directed D lookup).
  apply Permutation_app_comm.
Qed.

Definition arrow_tensor_template_slot H :=
  let o := shape_size H in let g := gap_of H in
  Slot (var g) (var (S o)) (var (S (S o))) (var (S (S (S o)))) g.

Definition arrow_tensor_template_result H :=
  let J := arrow_tensor_template_slot H in
  let G := generic 0 H in let C := Cel G (var (shape_size H)) in
  lower_ty (4 + shape_size H)
    (ty_of (tens J G (term (at_end J false C)) (term (at_end J true C)))).

Lemma at_arrow_as_template I H t :
  I_at I = gap_of H ->
  term (at_arrow I (Cel H t)) =
  coh (arrow_tensor_template_ctx H) (arrow_tensor_template_result H)
    (I_i I :: I_1 I :: I_0 I :: t :: rev (shape_args H)).
Proof.
  intros placement. unfold at_arrow. cbn [hom_of].
  replace (3 * S (dim H)) with (S (2 + 3 * dim H)) by lia.
  cbn [tens_cel term hom_of].
  rewrite placement. unfold arrow_tensor_template_ctx, arrow_tensor_template_result, arrow_tensor_template_slot.
  unfold gencoh. rewrite length_app, generic_ctx_length, rev_app_distr.
  cbn [length rev app]. replace (shape_size H + 4) with (4 + shape_size H) by lia.
  unfold tens.
  erewrite (Logic.proj1 (tensor_fuel_stable (2 + 3 * dim H)) (3 * S (dim (generic 0 H))))
    by (rewrite generic_dimension; lia).
  reflexivity.
Qed.
