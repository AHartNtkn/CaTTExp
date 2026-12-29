(* The declarations and pasting state for the generic nullary whisk. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowMoveScope CompositeScope ContractionIdentity
  ContractionReflexivityTyping PastingRenaming ReflexivityDirected ReflexivityTemplate RenamingSyntax Substitution.
Import ListNotations.

Definition nullary_whisk_context H := nullary_template_A H :: nullary_template_D H.
Definition nullary_whisk_look H := tyat (nullary_whisk_context H).
Definition nullary_whisk_names H := seq 0 (length (nullary_whisk_context H)).
Definition nullary_whisk_state H := State var (nullary_whisk_names H).
Definition nullary_whisk_plug H := S (2 * dim H).
Definition nullary_whisk_root H := S (nullary_whisk_plug H).
Definition nullary_whisk_inputs H := rev (seq (S (nullary_whisk_root H)) (length (inputs H))).
Definition nullary_whisk_slot H := nullary_whisk_root H + (length (inputs H) - gap_of H).
Definition nullary_whisk_left H := firstn (gap_of H) (nullary_whisk_inputs H).
Definition nullary_whisk_right H := skipn (S (gap_of H)) (nullary_whisk_inputs H).

Lemma nullary_whisk_context_snoc Xs Z g fs k t u :
  let H := Hom (Some (Xs,Z)) g fs in
  nullary_whisk_context (with_face H k t u) =
  nullary_template_A (with_face H k t u) :: wk_ty 1 (nullary_template_A H) :: nullary_whisk_context H.
Proof. unfold nullary_whisk_context. cbn zeta. now rewrite nullary_D_snoc. Qed.

Local Lemma template_lookup_base Xs Z g :
  let H := Hom (Some (Xs,Z)) g [] in
  nullary_whisk_look H 0 = reflexivity_map_indices (length Xs) 2 /\
  nullary_whisk_look H 1 = maps [] (var (nullary_whisk_slot H)) /\
  forall c, 1 < c -> nullary_whisk_look H c = star.
Proof.
  cbn zeta. unfold nullary_whisk_look, nullary_whisk_context.
  destruct (nullary_template_base Xs Z g) as [D A]. rewrite D, A. split.
  - change (wk_ty 1 (wk_ty 1 (reflexivity_map_indices (length Xs) 0)) =
      reflexivity_map_indices (length Xs) 2).
    now rewrite wk_ty_plus, reflexivity_map_indices_weaken.
  - split; [reflexivity|].
    intros [|[|c]] greater; try lia. unfold tyat.
    cbn [nth_error]. destruct (nth_error (repeat star (S (length Xs))) c) as [B|] eqn:found; [|reflexivity].
    apply nth_error_In, repeat_spec in found. now subst.
Qed.

Lemma nullary_whisk_lookup_snoc Xs Z g fs k t u :
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H k t u in
  (forall c, nullary_whisk_look K (S (S c)) = wk_ty 2 (nullary_whisk_look H c)) /\
  nullary_whisk_look K 1 = nullary_whisk_look K 2 /\
  nullary_whisk_look K 0 = cell k g (nullary_whisk_look K 2) (var 2) (var 1).
Proof.
  cbn zeta. unfold nullary_whisk_look. rewrite nullary_whisk_context_snoc.
  split.
  - intro c.
    exact (reflexivity_prefix_lookup
      [nullary_template_A (with_face (Hom (Some (Xs,Z)) g fs) k t u); wk_ty 1 (nullary_template_A (Hom (Some (Xs,Z)) g fs))]
      (nullary_whisk_context (Hom (Some (Xs,Z)) g fs)) c).
  - unfold nullary_whisk_context. cbn [tyat nth_error]. rewrite nullary_A_snoc.
    rewrite !wk_ty_plus.
    set (A := nullary_template_A (Hom (Some (Xs,Z)) g fs)).
    change (wk_ty 3 A = wk_ty 3 A /\
      cell k g (wk_ty 1 (wk_ty 2 A)) (var 2) (var 1) = cell k g (wk_ty 3 A) (var 2) (var 1)).
    now rewrite wk_ty_plus.
Qed.

Lemma nullary_whisk_raw_plug Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  nth_error (nullary_whisk_context H) (nullary_whisk_plug H) = Some (maps [] (var (length Xs-g))).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. unfold nullary_whisk_context. now rewrite (Logic.proj1 (nullary_template_base Xs Z g)).
  - change (let H := with_face (Hom (Some (Xs,Z)) g fs) k t u in
      nth_error (nullary_whisk_context H) (nullary_whisk_plug H) = Some (maps [] (var (length Xs-g)))).
    cbn zeta in *. unfold nullary_whisk_plug. rewrite nullary_whisk_context_snoc, with_face_dimension.
    replace (S (2 * S (dim (Hom (Some (Xs,Z)) g fs)))) with
      (S (S (nullary_whisk_plug (Hom (Some (Xs,Z)) g fs)))) by (unfold nullary_whisk_plug; lia).
    exact IH.
Qed.

Local Lemma lookup_wk_shape m A :
  (all_to (wk_ty m A) <-> all_to A) /\ levels (wk_ty m A) = levels A.
Proof.
  induction A as [|Xs Z|k g A [directed degree] t u]; [now split|now split|].
  change ((k = To /\ all_to (wk_ty m A) <-> k = To /\ all_to A) /\
    S (levels (wk_ty m A)) = S (levels A)).
  now rewrite directed, degree.
Qed.

Local Lemma same_input_names m n o :
  map (ren (Nat.add m)) (map var (rev (seq (S o) n))) =
  map var (rev (seq (S (m+o)) n)).
Proof.
  pose proof (reflexivity_map_indices_weaken n o m) as same.
  unfold reflexivity_map_indices in same.
  change (maps (map (ren (Nat.add m)) (map var (rev (seq (S o) n)))) (var (m+o)) = maps (map var (rev (seq (S (m+o)) n))) (var (m+o))) in same.
  now injection same.
Qed.

Lemma nullary_whisk_lookup_declarations Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in let D := nullary_whisk_look H in
  let p := nullary_whisk_plug H in let z := nullary_whisk_root H in let ins := nullary_whisk_inputs H in
  (forall c, c < p ->
    base_of (view (D c)) = Some (map var ins, var z) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= dim H /\ (levels (D c) = dim H <-> c = 0)) /\
  D p = maps [] (var (nullary_whisk_slot H)) /\
  (forall c, p < c -> D c = star).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. destruct (template_lookup_base Xs Z g) as (top & plug & obs).
    split; [|now split].
    intros c less. change (c < 1) in less. replace c with 0 by lia.
    rewrite top. cbn [reflexivity_map_indices view base_of all_to levels dim faces]. now repeat split.
  - set (H := Hom (Some (Xs,Z)) g fs) in *. set (K := with_face H k t u).
    cbn zeta in *.
    change ((forall c, c < nullary_whisk_plug K ->
      base_of (view (nullary_whisk_look K c)) =
        Some (map var (nullary_whisk_inputs K), var (nullary_whisk_root K)) /\
      (Forall (fun f : kind * tm * tm => fst (fst f) = To) (fs ++ [(k,t,u)]) ->
        all_to (nullary_whisk_look K c)) /\
      levels (nullary_whisk_look K c) <= dim K /\
      (levels (nullary_whisk_look K c) = dim K <-> c = 0)) /\
      nullary_whisk_look K (nullary_whisk_plug K) = maps [] (var (nullary_whisk_slot K)) /\
      (forall c, nullary_whisk_plug K < c -> nullary_whisk_look K c = star)).
    destruct IH as (old_globe & old_plug & old_objects).
    destruct (nullary_whisk_lookup_snoc Xs Z g fs k t u) as (shift & parallel & tip).
    fold H K in shift, parallel, tip.
    assert (dim_K : dim K = S (dim H)) by (unfold K; apply with_face_dimension).
    assert (p_K : nullary_whisk_plug K = S (S (nullary_whisk_plug H))).
    { unfold nullary_whisk_plug. rewrite dim_K. lia. }
    assert (z_K : nullary_whisk_root K = 2 + nullary_whisk_root H).
    { unfold nullary_whisk_root. rewrite p_K. lia. }
    assert (slot_K : nullary_whisk_slot K = 2 + nullary_whisk_slot H).
    { unfold nullary_whisk_slot. rewrite z_K. reflexivity. }
    rewrite p_K. split.
    + assert (root_names : map (ren (Nat.add 2)) (map var (nullary_whisk_inputs H)) =
        map var (nullary_whisk_inputs K)).
      { unfold nullary_whisk_inputs. rewrite same_input_names, z_K. reflexivity. }
      assert (former : forall c, c < nullary_whisk_plug H ->
        base_of (view (nullary_whisk_look K (S (S c)))) =
          Some (map var (nullary_whisk_inputs K), var (nullary_whisk_root K)) /\
        (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
          all_to (nullary_whisk_look K (S (S c)))) /\
        levels (nullary_whisk_look K (S (S c))) <= dim H /\
        (levels (nullary_whisk_look K (S (S c))) = dim H <-> c = 0)).
      { intros c less. destruct (old_globe c less) as (base & directed & degree & top).
        rewrite shift, (Logic.proj1 (lookup_wk_shape 2 _)), (Logic.proj2 (lookup_wk_shape 2 _)).
        unfold wk_ty. rewrite view_ren_base, base. cbn [option_map].
        rewrite root_names, z_K. exact (conj eq_refl (conj directed (conj degree top))). }
      intros [|[|c]] less.
      * destruct (former 0 ltac:(unfold nullary_whisk_plug; lia)) as (base & directed & degree & top).
        rewrite tip, dim_K. cbn [view base_of all_to levels]. split; [exact base|].
        split.
        -- rewrite Forall_app. intros [all last]. pose proof (Forall_inv last) as kind. cbn in kind. subst k. auto.
        -- pose proof (Logic.proj2 top eq_refl) as level. lia.
      * rewrite parallel.
        destruct (former 0 ltac:(unfold nullary_whisk_plug; lia)) as (base & directed & degree & top).
        rewrite dim_K. split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- lia.
      * destruct (former c ltac:(lia)) as (base & directed & degree & top).
        rewrite dim_K. split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- lia.
    + rewrite shift, old_plug, slot_K. split; [reflexivity|].
      intros [|[|c]] greater; try lia. now rewrite shift, old_objects by lia.
Qed.

Lemma nullary_whisk_context_length Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in
  length (nullary_whisk_context H) = S (nullary_whisk_root H) + length Xs.
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. unfold nullary_whisk_context.
    rewrite (Logic.proj1 (nullary_template_base Xs Z g)).
    cbn [length nullary_whisk_root nullary_whisk_plug dim faces Nat.mul]. now rewrite repeat_length.
  - change (let H := with_face (Hom (Some (Xs,Z)) g fs) k t u in
      length (nullary_whisk_context H) = S (nullary_whisk_root H) + length Xs).
    cbn zeta in *. rewrite nullary_whisk_context_snoc. cbn [length].
    rewrite IH. unfold nullary_whisk_root, nullary_whisk_plug. rewrite with_face_dimension. lia.
Qed.

Lemma nullary_whisk_input_split Xs Z g fs :
  g < length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  nullary_whisk_inputs H = nullary_whisk_left H ++ nullary_whisk_slot H :: nullary_whisk_right H /\
  length (nullary_whisk_left H) = g.
Proof.
  intro gap. cbn zeta. set (H := Hom (Some (Xs,Z)) g fs).
  assert (arity : length (nullary_whisk_inputs H) = length Xs).
  { unfold nullary_whisk_inputs. rewrite length_rev, length_seq. reflexivity. }
  unfold nullary_whisk_left, nullary_whisk_right. change (gap_of H) with g.
  split; [|rewrite length_firstn, arity; lia].
  symmetry. apply firstn_skipn_middle.
  rewrite (nth_error_nth' _ 0) by lia. f_equal.
  unfold nullary_whisk_inputs. change (length (inputs H)) with (length Xs).
  rewrite rev_nth by (rewrite length_seq; lia).
  rewrite length_seq, seq_nth by lia.
  unfold nullary_whisk_slot, H. cbn [inputs base_of gap_of]. lia.
Qed.

Lemma nullary_whisk_name_bounds Xs Z g fs :
  g < length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let p := nullary_whisk_plug H in
  let X := nullary_whisk_slot H in let Y := nullary_whisk_root H in
  let left := nullary_whisk_left H in let right := nullary_whisk_right H in
  p <> 0 /\ X <> Y /\ ~ In X (left ++ right) /\ ~ In Y (left ++ right) /\
  In 0 (nullary_whisk_names H) /\ In p (nullary_whisk_names H) /\
  In X (nullary_whisk_names H) /\ In Y (nullary_whisk_names H) /\
  Forall (fun i => In i (nullary_whisk_names H) /\ nullary_whisk_look H i = star) (left ++ right).
Proof.
  intros gap. cbn zeta. set (H := Hom (Some (Xs,Z)) g fs).
  destruct (nullary_whisk_input_split Xs Z g fs gap) as [split_inputs _].
  pose proof (nullary_whisk_context_length Xs Z g fs) as size.
  destruct (nullary_whisk_lookup_declarations Xs Z g fs) as (_ & _ & objects).
  fold H in split_inputs, size, objects.
  assert (input_bounds : forall i, In i (nullary_whisk_inputs H) ->
    nullary_whisk_root H < i /\ i < length (nullary_whisk_context H)).
  { unfold nullary_whisk_inputs. intros i inside. apply in_rev, in_seq in inside.
    rewrite size. change (length (inputs H)) with (length Xs) in inside. lia. }
  assert (external : forall i, In i (nullary_whisk_left H ++ nullary_whisk_right H) ->
    In i (nullary_whisk_inputs H)).
  { intros i inside. rewrite split_inputs. apply in_app_or in inside as [included|included];
      apply in_or_app; [now left|now right; right]. }
  assert (norepeat : NoDup (nullary_whisk_inputs H)).
  { unfold nullary_whisk_inputs. apply NoDup_rev, seq_NoDup. }
  assert (slot_external : ~ In (nullary_whisk_slot H) (nullary_whisk_left H ++ nullary_whisk_right H)).
  { rewrite split_inputs in norepeat. exact (NoDup_remove_2 _ _ _ norepeat). }
  unfold nullary_whisk_names. repeat split; try exact slot_external.
  - unfold nullary_whisk_plug. lia.
  - unfold nullary_whisk_slot, H. cbn [inputs base_of gap_of]. lia.
  - intro found. apply external, input_bounds in found. lia.
  - apply in_seq. rewrite size. lia.
  - apply in_seq. rewrite size. unfold nullary_whisk_root. lia.
  - apply in_seq. rewrite size. unfold nullary_whisk_slot, H. cbn [inputs base_of gap_of]. lia.
  - apply in_seq. rewrite size. lia.
  - apply Forall_forall. intros i found. apply external, input_bounds in found.
    split; [apply in_seq; lia|]. apply objects. unfold nullary_whisk_root in found. lia.
Qed.

Local Fixpoint nullary_globe_extend (p : nat) (G : globe) : globe :=
  match G with
  | Glob q [] => Glob q [(Glob p [],S p)]
  | Glob q ((child,r) :: _) => Glob q [(nullary_globe_extend p child,r)]
  end.

Local Lemma nullary_globe_extend_spec D g p A G :
  D (S p) = D (S (S p)) ->
  D p = cell To g (D (S (S p))) (var (S (S p))) (var (S p)) ->
  reflexivity_globe D g (S (S p)) A G ->
  reflexivity_globe D g p A (nullary_globe_extend p G) /\
  Permutation (globe_vars (nullary_globe_extend p G)) (p :: S p :: globe_vars G).
Proof.
  intros parallel tip. induction 1 as [A bind|A x y G source target child [new names]].
  - split.
    + cbn [nullary_globe_extend]. constructor; [exact bind|now rewrite parallel|].
      constructor. now rewrite <- bind.
    + change (Permutation [S (S p);p;S p] [p;S p;S (S p)]). exact (Permutation_middle [p;S p] [] (S (S p))).
  - split.
    + cbn [nullary_globe_extend]. now constructor.
    + cbn [nullary_globe_extend globe_vars].
      eapply Permutation_trans.
      * apply perm_skip, Permutation_app_tail. exact names.
      * cbn [app]. eapply Permutation_trans; [apply perm_swap|apply perm_skip, perm_swap].
Qed.

Local Lemma nullary_prefix_ladder Γ Xs Z g fs :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let D := tyat (Γ ++ nullary_whisk_context H) in let p := length Γ in
  exists G,
    reflexivity_globe D g p (reflexivity_map_indices (length Xs) (p + nullary_whisk_root H)) G /\
    Permutation (globe_vars G) (seq p (nullary_whisk_plug H)).
Proof.
  revert Γ. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - intros Γ _. cbn zeta. exists (Glob (length Γ) []). split.
    + constructor. rewrite <- (Nat.add_0_r (length Γ)) at 1. rewrite reflexivity_prefix_lookup.
      destruct (template_lookup_base Xs Z g) as (lookup & _ & _).
      fold (nullary_whisk_look (Hom (Some (Xs,Z)) g []) 0). rewrite lookup.
      exact (reflexivity_map_indices_weaken (length Xs) 2 (length Γ)).
    + reflexivity.
  - intros Γ all. apply Forall_app in all as [earlier last]. pose proof (Forall_inv last) as directed. cbn in directed. subst k.
    set (H := Hom (Some (Xs,Z)) g fs) in *. set (K := with_face H To t u).
    cbn zeta.
    change (exists G, reflexivity_globe (tyat (Γ ++ nullary_whisk_context K)) g
      (length Γ) (reflexivity_map_indices (length Xs) (length Γ + nullary_whisk_root K)) G /\
      Permutation (globe_vars G) (seq (length Γ) (nullary_whisk_plug K))).
    set (head := [nullary_template_A K; wk_ty 1 (nullary_template_A H)]).
    assert (context_K : nullary_whisk_context K = head ++ nullary_whisk_context H)
      by (unfold K, H, head; apply nullary_whisk_context_snoc).
    destruct (IH (Γ ++ head) earlier) as (G & globe & names).
    cbn zeta in globe, names. fold H in globe, names. rewrite <- app_assoc in globe.
    assert (head_size : length (Γ ++ head) = S (S (length Γ))).
    { rewrite length_app. unfold head. cbn [length]. lia. }
    rewrite head_size in globe, names.
    assert (size_plug : nullary_whisk_plug K = S (S (nullary_whisk_plug H))).
    { unfold nullary_whisk_plug, K. rewrite with_face_dimension. lia. }
    assert (size_root : nullary_whisk_root K = 2 + nullary_whisk_root H).
    { unfold nullary_whisk_root. rewrite size_plug. lia. }
    rewrite <- context_K in globe.
    replace (S (S (length Γ)) + nullary_whisk_root H) with (length Γ + nullary_whisk_root K) in globe by lia.
    destruct (nullary_whisk_lookup_snoc Xs Z g fs To t u) as (_ & same & top).
    fold H K in same, top. fold (nullary_whisk_look K) in same, top.
    assert (parallel : tyat (Γ ++ nullary_whisk_context K) (S (length Γ)) =
      tyat (Γ ++ nullary_whisk_context K) (S (S (length Γ)))).
    { replace (S (S (length Γ))) with (length Γ + 2) by lia.
      replace (S (length Γ)) with (length Γ + 1) by lia.
      rewrite !reflexivity_prefix_lookup. exact (f_equal (wk_ty (length Γ)) same). }
    assert (tip : tyat (Γ ++ nullary_whisk_context K) (length Γ) =
      cell To g (tyat (Γ ++ nullary_whisk_context K) (S (S (length Γ))))
        (var (S (S (length Γ)))) (var (S (length Γ)))).
    { pose proof (reflexivity_prefix_lookup Γ (nullary_whisk_context K) 0) as lookup.
      rewrite Nat.add_0_r in lookup. rewrite lookup. fold (nullary_whisk_look K 0).
      replace (S (S (length Γ))) with (length Γ + 2) by lia.
      replace (S (length Γ)) with (length Γ + 1) by lia.
      rewrite reflexivity_prefix_lookup, top. reflexivity. }
    destruct (nullary_globe_extend_spec _ _ _ _ _ parallel tip globe) as (extended & labels).
    exists (nullary_globe_extend (length Γ) G). split; [exact extended|].
    rewrite size_plug. cbn [seq]. eapply Permutation_trans; [exact labels|]. now apply perm_skip, perm_skip.
Qed.

Local Lemma nullary_globe_globular D g p A G :
  reflexivity_globe D g p A G -> globular D g A G.
Proof.
  induction 1 as [A top|A x y P source target child IH].
  - constructor; [exact top|constructor].
  - constructor; [exact source|]. now constructor; [exact IH|exact target|constructor].
Qed.

Local Lemma nullary_edge_names xs :
  flat_map tree_vars (map Edge xs) = xs.
Proof. induction xs; cbn [flat_map map tree_vars app]; congruence. Qed.

Lemma nullary_whisk_pasting Xs Z g fs :
  g < length Xs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in pasting (nullary_whisk_look H) (nullary_whisk_names H).
Proof.
  intros gap directed. cbn zeta. set (H := Hom (Some (Xs,Z)) g fs).
  set (p := nullary_whisk_plug H). set (X := nullary_whisk_slot H). set (Y := nullary_whisk_root H).
  set (left := nullary_whisk_left H). set (right := nullary_whisk_right H).
  set (D := nullary_whisk_look H).
  destruct (nullary_prefix_ladder [] Xs Z g fs directed) as (G & globe & labels).
  change (reflexivity_globe D g 0 (maps (map var (nullary_whisk_inputs H)) (var Y)) G) in globe.
  change (Permutation (globe_vars G) (seq 0 p)) in labels.
  destruct (nullary_whisk_input_split Xs Z g fs gap) as [inputs_split left_size].
  fold H X left right in inputs_split, left_size.
  destruct (nullary_whisk_lookup_declarations Xs Z g fs) as (_ & plug & objects).
  fold H D p X in plug, objects.
  assert (out_star : D Y = star) by (apply objects; unfold Y, nullary_whisk_root; lia).
  assert (slot_star : D X = star).
  { apply objects. unfold X, nullary_whisk_slot, nullary_whisk_root, p. lia. }
  assert (external_edges : Forall (planar D) (map Edge left ++ map Edge right)).
  { destruct (nullary_whisk_name_bounds Xs Z g fs gap) as (_ & _ & _ & _ & _ & _ & _ & _ & ext).
    fold H D left right in ext. rewrite <- map_app, Forall_map.
    eapply Forall_impl; [|exact ext]. intros i [_ object]. now constructor. }
  pose (inner := Vertex (Glob p []) 0 X []).
  exists (Vertex G g Y (map Edge left ++ inner :: map Edge right)).
  split.
  - constructor; [exact out_star| | |].
    + rewrite length_app, length_map. cbn [length]. rewrite left_size. lia.
    + rewrite map_app, !map_map. cbn [map].
      rewrite map_map.
      change (globular D g (maps (map var left ++ map var (X :: right)) (var Y)) G).
      rewrite <- map_app, <- inputs_split. now apply nullary_globe_globular in globe.
    + apply Forall_app. apply Forall_app in external_edges as [before after]. split; [exact before|].
      constructor; [|exact after]. unfold inner.
      constructor; [exact slot_star|exact (Nat.le_refl 0)| |constructor].
      constructor; [exact plug|constructor].
  - change (Permutation
      (Y :: globe_vars G ++ flat_map tree_vars (map Edge left ++ inner :: map Edge right))
      (nullary_whisk_names H)).
    rewrite flat_map_app. cbn [flat_map tree_vars globe_vars app]. rewrite !nullary_edge_names.
    eapply Permutation_trans with (l' := Y :: p :: globe_vars G ++ nullary_whisk_inputs H).
    + apply perm_skip. rewrite inputs_split.
      pose proof (Permutation_middle (globe_vars G ++ left ++ [X]) right p) as moved.
      repeat rewrite <- app_assoc in moved. exact (Permutation_sym moved).
    + eapply Permutation_trans with (l' := p :: Y :: globe_vars G ++ nullary_whisk_inputs H); [apply perm_swap|].
      eapply Permutation_trans with (l' := globe_vars G ++ p :: Y :: nullary_whisk_inputs H).
      * exact (Permutation_middle2 (globe_vars G) [] (nullary_whisk_inputs H) p Y).
      * unfold nullary_whisk_names. pose proof (nullary_whisk_context_length Xs Z g fs) as size.
        fold H in size. rewrite size.
        change (Permutation (globe_vars G ++ [p;Y] ++ nullary_whisk_inputs H)
          (seq 0 (S (nullary_whisk_root H) + length Xs))).
        rewrite seq_app, app_assoc. apply Permutation_app.
        -- change (Permutation (globe_vars G ++ [p;Y]) (seq 0 (S (nullary_whisk_root H)))).
           replace (S (nullary_whisk_root H)) with (p + 2) by (unfold Y, nullary_whisk_root; lia).
           rewrite seq_app. apply Permutation_app; [exact labels|reflexivity].
        -- unfold nullary_whisk_inputs. symmetry. apply Permutation_rev.
Qed.

Lemma nullary_whisk_now H x :
  now (nullary_whisk_context H) (nullary_whisk_state H) x = nullary_whisk_look H x.
Proof. unfold now, nullary_whisk_look. apply sub_ty_identity. intros i. reflexivity. Qed.

Lemma nullary_whisk_ct Xs Z g fs :
  g < length Xs -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some (Xs,Z)) g fs in ct (nullary_whisk_context H) (nullary_whisk_state H).
Proof.
  intros gap directed. cbn zeta. set (H := Hom (Some (Xs,Z)) g fs).
  split.
  - split; [constructor|]. intros c _. rewrite nullary_whisk_now.
    destruct (nullary_whisk_lookup_declarations Xs Z g fs) as (globe & plug & objects).
    fold H in globe, plug, objects.
    destruct (Nat.lt_trichotomy c (nullary_whisk_plug H)) as [less|[->|greater]].
    + destruct (globe c less) as (_ & typed & _). specialize (typed directed).
      destruct (nullary_whisk_look H c) as [|As B|[|] h B t u]; cbn [all_to is_eq] in *; intuition congruence.
    + now rewrite plug.
    + now rewrite objects by exact greater.
  - pose proof (nullary_whisk_pasting Xs Z g fs gap directed) as pasted.
    fold H in pasted.
    pose proof (pasting_rename_on (nullary_whisk_look H)
      (now (nullary_whisk_context H) (nullary_whisk_state H)) (nullary_whisk_names H)
      (fun i => i) pasted) as renamed.
    rewrite map_id in renamed. apply renamed. intros i _. now rewrite nullary_whisk_now, ren_ty_id.
Qed.
