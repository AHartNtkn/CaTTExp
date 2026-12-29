(* The lower sphere shared by both boundary terms of the arrow tensor. *)
From Stdlib Require Import Arith.Wf_nat Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel ArrowTensorBoundarySyntax CompositeBoundarySyntax
  CompositeScope CompositeTemplate WhiskScope.
Import ListNotations.

Lemma arrow_tensor_join_row_before after m H t f i :
  after = true \/ S m < dim H -> i < m -> i < dim H ->
  nth i (faces (hom_of (arrow_tensor_join after m (Cel H t) f))) dface = nth i (faces H) dface.
Proof.
  intros plain earlier inside. rewrite arrow_tensor_join_hom, composite_boundary_nth by assumption.
  rewrite (Logic.proj2 (Nat.ltb_lt i m)) by lia. now destruct (nth i (faces H) dface) as [[k x] y].
Qed.

Lemma arrow_tensor_join_row_at after m H t f :
  after = true \/ S m < dim H -> m < dim H ->
  nth m (faces (hom_of (arrow_tensor_join after m (Cel H t) f))) dface = composite_join after m H (hom_of f).
Proof.
  intros plain inside. rewrite arrow_tensor_join_hom, composite_boundary_nth by assumption.
  rewrite Nat.ltb_irrefl, Nat.eqb_refl. now destruct (nth m (faces H) dface) as [[k x] y].
Qed.

Definition arrow_tensor_directed_faces H :=
  Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H).

Local Lemma tensor_flat_ins_same Xs l r x y :
  flat_ins Xs (one_plug l r [] x) = flat_ins Xs (one_plug l r [] y).
Proof.
  revert Xs. induction l as [|l IH]; intros [|X Xs]; unfold one_plug in *;
    cbn [repeat app flat_ins]; try reflexivity.
  now rewrite IH.
Qed.

Lemma arrow_tensor_end_base_side I H b :
  base_of (end_hom I b H) = base_of (end_hom I false H).
Proof.
  unfold end_hom, at_end, whisk. cbn [hom_of].
  set (n := length (inputs H) - S (I_at I)).
  change (base_of (hom_of (whisk_ (S (S (dim H))) (one_plug (I_at I) n [] (if b then I_1 I else I_0 I)) None (Cel H (var 0)))) =
    base_of (hom_of (whisk_ (S (S (dim H))) (one_plug (I_at I) n [] (I_0 I)) None (Cel H (var 0))))).
  rewrite !whisk_one_step. cbn [hom_of whisk_hom base_of].
  now rewrite (tensor_flat_ins_same _ _ _ (if b then I_1 I else I_0 I) (I_0 I)).
Qed.

Lemma arrow_tensor_end_base_prefix I H b i :
  i <= dim H -> base_of (end_hom I b (upto i H)) = base_of (end_hom I b H).
Proof.
  intro within. symmetry. exact (f_equal base_of (end_hom_upto I b H i 0 within)).
Qed.

Local Lemma tensor_endpoint_directed I H b t :
  arrow_tensor_directed_faces H ->
  arrow_tensor_directed_faces (hom_of (arrow_tensor_endpoint I H b t)).
Proof.
  unfold arrow_tensor_endpoint, arrow_tensor_directed_faces, end_hom, at_end, whisk. cbn [hom_of].
  set (n := length (inputs H) - S (I_at I)). intro directed.
  change (Forall (fun f : kind * tm * tm => fst (fst f) = To)
    (faces (set_gap (I_at I)
      (hom_of (whisk_ (S (S (dim H))) (one_plug (I_at I) n [] (if b then I_1 I else I_0 I)) None (Cel H (var 0))))))).
  rewrite whisk_one_step. cbn [set_gap hom_of whisk_hom faces].
  apply Forall_map, Forall_forall. intros [i [[k t1] t2]] inside. cbn [fst snd].
  apply in_combine_r in inside. now apply Forall_forall with (x := (k,t1,t2)) in directed.
Qed.

Local Lemma tensor_composite_directed fuel after m H f :
  arrow_tensor_directed_faces H -> arrow_tensor_directed_faces (composite_boundary fuel after m H f).
Proof.
  unfold arrow_tensor_directed_faces, composite_boundary, replace_faces. cbn [faces].
  intro directed. apply Forall_map, Forall_forall. intros [i [[k s] t]] inside.
  pose proof inside as at_index. apply in_combine_l, in_seq in at_index as [_ range].
  apply in_combine_r in inside.
  pose proof (Logic.proj1 (Forall_forall _ _) directed _ inside) as kind.
  cbn [fst] in kind. subst k.
  destruct (i <? m); [reflexivity|]. destruct (i =? m) eqn:same; [|reflexivity].
  apply Nat.eqb_eq in same. subst i.
  assert (at_cut : composite_face_kind H m = To).
  { unfold composite_face_kind. apply Forall_forall with (x := nth m (faces H) dface) in directed;
      [exact directed|now apply nth_In]. }
  unfold composite_join. destruct after; exact at_cut.
Qed.

Lemma arrow_tensor_pad_directed I H after r c :
  r < dim (hom_of c) -> r <= dim H ->
  arrow_tensor_directed_faces (hom_of c) ->
  arrow_tensor_directed_faces (hom_of (arrow_tensor_pad I H after r c)).
Proof.
  revert after. induction r as [|r IH]; intros after enough available directed; [exact directed|].
  cbn [arrow_tensor_pad].
  destruct (arrow_tensor_pad I H (negb after) r c) as [K u] eqn:body.
  assert (dim_K : dim K = dim (hom_of c)).
  { pose proof (arrow_tensor_pad_dimension I H (negb after) r c ltac:(lia) ltac:(lia)) as size.
    now rewrite body in size. }
  rewrite arrow_tensor_join_hom by (right; lia). apply tensor_composite_directed.
  pose proof (IH (negb after) ltac:(lia) ltac:(lia) directed) as prior.
  now rewrite body in prior.
Qed.

Local Lemma tensor_face_kind H i :
  arrow_tensor_directed_faces H -> i < dim H -> composite_face_kind H i = To.
Proof.
  intros directed inside. apply Forall_forall with (x := nth i (faces H) dface) in directed.
  - exact directed.
  - now apply nth_In.
Qed.

Lemma arrow_tensor_pad_rows I H after r t :
  r < dim H -> arrow_tensor_directed_faces H ->
  let z := arrow_tensor_endpoint_side after r in
  let K := hom_of (arrow_tensor_pad I H after r (arrow_tensor_endpoint I H z t)) in
  forall i, i < r -> nth i (faces K) dface = arrow_tensor_lower_row I H i.
Proof.
  revert after. induction r as [|r IH]; intros after enough directed; [cbn zeta; lia|].
  cbn zeta. rewrite arrow_tensor_endpoint_side_next. cbn [arrow_tensor_pad].
  set (z := arrow_tensor_endpoint_side (negb after) r).
  set (c := arrow_tensor_endpoint I H z t).
  set (v := arrow_tensor_pad I H (negb after) r c).
  assert (dim_c : dim (hom_of c) = dim H) by apply arrow_tensor_endpoint_dimension.
  assert (dim_v : dim (hom_of v) = dim H).
  { unfold v. now rewrite arrow_tensor_pad_dimension by lia. }
  assert (all_v : arrow_tensor_directed_faces (hom_of v)).
  { unfold v. apply arrow_tensor_pad_directed; [lia|lia|]. now apply tensor_endpoint_directed. }
  pose proof (IH (negb after) ltac:(lia) directed) as prior.
  cbn zeta in prior. fold z c v in prior.
  pose proof (arrow_tensor_pad_top_face I H (negb after) r t (negb after) ltac:(lia)) as retained.
  cbn zeta in retained. fold z c v in retained.
  intros i below. destruct (Nat.lt_ge_cases i r) as [earlier|last].
  - destruct v as [K u]. rewrite arrow_tensor_join_row_before by (try right; cbn [hom_of] in *; lia).
    now apply prior.
  - replace i with r by lia.
    destruct v as [K u].
    rewrite arrow_tensor_join_row_at by (try right; cbn [hom_of] in *; lia).
    unfold composite_join. rewrite tensor_face_kind by (try exact all_v; cbn [hom_of] in *; lia).
    unfold arrow_tensor_lower_row, arrow_tensor_face_term in *.
    destruct after; cbn [negb hom_of] in retained; now rewrite retained.
Qed.

Local Lemma tensor_sphere_identified I H K r :
  r <= dim K ->
  base_of K = base_of (end_hom I false H) -> gap_of K = I_at I ->
  (forall i, i < r -> nth i (faces K) dface = arrow_tensor_lower_row I H i) ->
  upto r K = arrow_tensor_sphere I H r.
Proof.
  intros enough base gap rows. unfold upto, arrow_tensor_sphere. rewrite base, gap. f_equal.
  apply nth_ext with (d := dface) (d' := dface).
  - now rewrite length_map, length_seq, length_firstn, Nat.min_l by exact enough.
  - rewrite length_firstn, Nat.min_l by exact enough. intros i inside.
    rewrite nth_firstn, (Logic.proj2 (Nat.ltb_lt i r)) by exact inside. rewrite rows by exact inside.
    rewrite (@nth_indep _ _ i dface (arrow_tensor_lower_row I H 0))
      by (now rewrite length_map, length_seq).
    rewrite map_nth, seq_nth by exact inside. reflexivity.
Qed.

Lemma arrow_tensor_pad_prefix I H after r t :
  r < dim H -> arrow_tensor_directed_faces H ->
  let z := arrow_tensor_endpoint_side after r in
  upto r (hom_of (arrow_tensor_pad I H after r (arrow_tensor_endpoint I H z t))) = arrow_tensor_sphere I H r.
Proof.
  intros enough directed. cbn zeta. set (c := arrow_tensor_endpoint I H (arrow_tensor_endpoint_side after r) t).
  assert (dim_c : dim (hom_of c) = dim H) by apply arrow_tensor_endpoint_dimension.
  destruct (arrow_tensor_pad_shape I H after r c ltac:(lia) ltac:(lia)) as [base gap].
  apply tensor_sphere_identified.
  - rewrite arrow_tensor_pad_dimension by lia. lia.
  - rewrite base. unfold c, arrow_tensor_endpoint. cbn [hom_of set_gap base_of].
    apply arrow_tensor_end_base_side.
  - exact gap.
  - now apply arrow_tensor_pad_rows.
Qed.

Local Lemma tensor_directed_prefix H i :
  arrow_tensor_directed_faces H -> arrow_tensor_directed_faces (upto i H).
Proof.
  unfold arrow_tensor_directed_faces, upto. cbn [faces].
  intros directed. rewrite <- (firstn_skipn i (faces H)) in directed at 1.
  now apply Forall_app in directed as [prefix _].
Qed.

Lemma arrow_tensor_sphere_outer_prefix I H r i :
  i <= r -> r <= dim H ->
  arrow_tensor_sphere I (upto r H) i = arrow_tensor_sphere I H i.
Proof.
  intros prefix within. unfold arrow_tensor_sphere.
  rewrite arrow_tensor_end_base_prefix by exact within. f_equal.
  apply map_ext_in. intros j present. apply in_seq in present.
  unfold arrow_tensor_lower_row. now rewrite !arrow_tensor_nested_face by lia.
Qed.

Local Lemma tensor_sphere_dimension I H i : dim (arrow_tensor_sphere I H i) = i.
Proof.
  unfold arrow_tensor_sphere, dim. cbn [faces]. now rewrite length_map, length_seq.
Qed.

Local Lemma tensor_sphere_next I H i :
  let '(k,s,t) := arrow_tensor_lower_row I H i in
  arrow_tensor_sphere I H (S i) = with_face (arrow_tensor_sphere I H i) k s t.
Proof.
  unfold arrow_tensor_sphere, arrow_tensor_lower_row, with_face. cbn [base_of gap_of faces].
  rewrite seq_S, map_app. now rewrite Nat.add_0_l.
Qed.

Local Lemma tensor_upto_before_last H k x y :
  upto (dim H) (with_face H k x y) = H.
Proof.
  destruct H as [base gap fs]. unfold upto, with_face, dim. cbn [base_of gap_of faces].
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r.
Qed.

Local Lemma tensor_last_kind H k x y :
  composite_face_kind (with_face H k x y) (dim H) = k.
Proof.
  unfold composite_face_kind, with_face, dim. cbn [faces].
  rewrite app_nth2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma arrow_tensor_at_arrow_last_kind I c :
  composite_face_kind (hom_of (at_arrow I c)) (dim (hom_of c)) = To.
Proof.
  rewrite at_arrow_hom.
  destruct (dim (hom_of c)) as [|r] eqn:depth.
  - rewrite arrow_tensor_tens_zero by exact depth.
    rewrite <- (arrow_tensor_endpoint_dimension I (hom_of c) false (term (at_end I false c))) in depth.
    replace 0 with (dim (hom_of (arrow_tensor_endpoint I (hom_of c) false (term (at_end I false c))))) at 1 by lia.
    apply tensor_last_kind.
  - rewrite (arrow_tensor_tens_step I (hom_of c) (term (at_end I false c)) (term (at_end I true c)) r) by exact depth.
    set (B := arrow_tensor_boundary I (hom_of c) (term (at_end I false c)) (term (at_end I true c)) r).
    change (composite_face_kind (with_face (hom_of (fst B)) To (term (fst B)) (term (snd B))) (S r) = To).
    assert (last : dim (hom_of (fst B)) = S r).
    { unfold B, arrow_tensor_boundary. cbn [fst]. rewrite cmp_dimension, arrow_tensor_at_arrow_dimension.
      cbn [face hom_of]. rewrite upto_dimension. lia. }
    rewrite <- last. apply tensor_last_kind.
Qed.

Local Lemma tensor_cmp_at_cut m t f :
  dim (hom_of t) = S m ->
  hom_of (cmp m t f) = with_face (upto m (hom_of t)) (composite_face_kind (hom_of t) m)
    (src (hom_of t) m) (tgt (hom_of f) m).
Proof.
  destruct t as [H t]. intro depth. unfold cmp.
  rewrite composite_boundary_cmp. now apply composite_boundary_at_cut.
Qed.

Local Lemma tensor_boundary_spheres I H p q r :
  dim H = S r -> arrow_tensor_directed_faces H ->
  (forall b, upto r (hom_of (at_arrow I (face b r H))) = arrow_tensor_sphere I H r) ->
  let '(s,t) := arrow_tensor_boundary I H p q r in
  hom_of s = arrow_tensor_sphere I H (S r) /\ hom_of t = arrow_tensor_sphere I H (S r).
Proof.
  intros depth directed lower.
  set (F := fun b => at_arrow I (face b r H)).
  set (z := fun after => arrow_tensor_endpoint_side after r).
  set (u := fun (b : bool) => if b then q else p).
  set (c := fun after => arrow_tensor_endpoint I H (z after) (u (z after))).
  set (P := fun after => arrow_tensor_pad I H after r (c after)).
  change (hom_of (cmp r (F false) (P true)) = arrow_tensor_sphere I H (S r) /\
    hom_of (cmp r (P false) (F true)) = arrow_tensor_sphere I H (S r)).
  assert (dim_F : forall b, dim (hom_of (F b)) = S r).
  { intros b. unfold F. rewrite arrow_tensor_at_arrow_dimension.
    cbn [face hom_of]. rewrite upto_dimension. lia. }
  assert (dim_c : forall b, dim (hom_of (c b)) = dim H).
  { intros b. exact (arrow_tensor_endpoint_dimension I H (z b) (u (z b))). }
  assert (dim_P : forall b, dim (hom_of (P b)) = S r).
  { intros b. unfold P. rewrite (arrow_tensor_pad_dimension I H b r (c b))
      by (try rewrite dim_c; lia).
    rewrite dim_c. exact depth. }
  assert (kind_F : composite_face_kind (hom_of (F false)) r = To).
  { unfold F. pose proof (arrow_tensor_at_arrow_last_kind I (face false r H)) as fact.
    cbn [face hom_of] in fact. rewrite upto_dimension, Nat.min_l in fact by lia. exact fact. }
  assert (kind_P : composite_face_kind (hom_of (P false)) r = To).
  { refine (tensor_face_kind (hom_of (P false)) r _ ltac:(rewrite dim_P; lia)).
    refine (arrow_tensor_pad_directed I H false r (c false) ltac:(rewrite dim_c; lia) ltac:(lia) _).
    exact (tensor_endpoint_directed I H (z false) (u (z false)) directed). }
  assert (prefix_P : upto r (hom_of (P false)) = arrow_tensor_sphere I H r).
  { exact (arrow_tensor_pad_prefix I H false r (u (z false)) ltac:(lia) directed). }
  assert (retained_left : tgt (hom_of (P true)) r = tgt (hom_of (F true)) r).
  { exact (arrow_tensor_pad_top_face I H true r (u (z true)) true ltac:(lia)). }
  assert (retained_right : src (hom_of (P false)) r = src (hom_of (F false)) r).
  { exact (arrow_tensor_pad_top_face I H false r (u (z false)) false ltac:(lia)). }
  change (forall b, upto r (hom_of (F b)) = arrow_tensor_sphere I H r) in lower.
  rewrite (tensor_cmp_at_cut r (F false) (P true) (dim_F false)),
    (tensor_cmp_at_cut r (P false) (F true) (dim_P false)).
  rewrite (lower false), prefix_P, kind_F, kind_P, retained_left, retained_right.
  rewrite tensor_sphere_next. now split.
Qed.

Theorem arrow_tensor_tens_sphere I H p q :
  arrow_tensor_directed_faces H ->
  upto (dim H) (tens I H p q) = arrow_tensor_sphere I H (dim H).
Proof.
  remember (dim H) as d eqn:dim_H. revert H p q dim_H.
  induction d as [d IH] using lt_wf_ind.
  intros H p q dim_H directed. destruct d as [|r].
  - rewrite arrow_tensor_tens_zero by lia. reflexivity.
  - assert (lower : forall b, upto r (hom_of (at_arrow I (face b r H))) = arrow_tensor_sphere I H r).
    { intros b. rewrite at_arrow_hom. cbn [face hom_of].
      rewrite IH with (m := r); try lia.
      - apply arrow_tensor_sphere_outer_prefix; lia.
      - rewrite upto_dimension. lia.
      - now apply tensor_directed_prefix. }
    pose proof (arrow_tensor_tens_step I H p q r ltac:(lia)) as step.
    pose proof (tensor_boundary_spheres I H p q r ltac:(lia) directed lower) as formed.
    destruct (arrow_tensor_boundary I H p q r) as [s t]. cbn zeta in step, formed.
    destruct formed as [sphere_s _]. rewrite step, sphere_s.
    rewrite <- (tensor_sphere_dimension I H (S r)) at 1.
    apply tensor_upto_before_last.
Qed.

Lemma arrow_tensor_prefix_at_arrow I c :
  arrow_tensor_directed_faces (hom_of c) ->
  upto (dim (hom_of c)) (hom_of (at_arrow I c)) =
  arrow_tensor_sphere I (hom_of c) (dim (hom_of c)).
Proof. rewrite at_arrow_hom. apply arrow_tensor_tens_sphere. Qed.

Lemma arrow_tensor_lower_prefix I H b i :
  i < dim H -> arrow_tensor_directed_faces H ->
  upto i (hom_of (at_arrow I (face b i H))) = arrow_tensor_sphere I H i.
Proof.
  intros inside directed. pose proof (arrow_tensor_prefix_at_arrow I (face b i H)) as lower.
  cbn [face hom_of] in lower. rewrite upto_dimension, Nat.min_l in lower by lia.
  rewrite lower by now apply tensor_directed_prefix.
  apply arrow_tensor_sphere_outer_prefix; lia.
Qed.

Theorem arrow_tensor_boundary_spheres I H p q r :
  dim H = S r -> arrow_tensor_directed_faces H ->
  let '(s,t) := arrow_tensor_boundary I H p q r in
  hom_of s = arrow_tensor_sphere I H (S r) /\ hom_of t = arrow_tensor_sphere I H (S r).
Proof.
  intros depth directed. apply tensor_boundary_spheres; try assumption.
  intros b. apply arrow_tensor_lower_prefix; [lia|exact directed].
Qed.

Lemma arrow_tensor_pad_step_prefix I H after m t :
  m < dim H -> arrow_tensor_directed_faces H ->
  let z := arrow_tensor_endpoint_side after (S m) in
  upto m (hom_of (arrow_tensor_pad I H (negb after) m (arrow_tensor_endpoint I H z t))) =
  upto m (hom_of (at_arrow I (face after m H))).
Proof.
  intros inside directed. cbn zeta. rewrite arrow_tensor_endpoint_side_next.
  now rewrite arrow_tensor_pad_prefix, arrow_tensor_lower_prefix.
Qed.

Lemma arrow_tensor_boundary_joins I H p q r :
  r < dim H ->
  let endpoint after :=
    let z := arrow_tensor_endpoint_side after r in
    arrow_tensor_endpoint I H z (if z then q else p) in
  tgt (hom_of (at_arrow I (face false r H))) r =
    src (hom_of (arrow_tensor_pad I H true r (endpoint true))) r /\
  tgt (hom_of (arrow_tensor_pad I H false r (endpoint false))) r =
    src (hom_of (at_arrow I (face true r H))) r.
Proof.
  intro inside. cbn zeta. split.
  - symmetry. exact (arrow_tensor_pad_top_face I H true r
      (if arrow_tensor_endpoint_side true r then q else p) false inside).
  - exact (arrow_tensor_pad_top_face I H false r
      (if arrow_tensor_endpoint_side false r then q else p) true inside).
Qed.

Lemma arrow_tensor_boundary_parallel I H p q r :
  dim H = S r -> arrow_tensor_directed_faces H ->
  hom_of (fst (arrow_tensor_boundary I H p q r)) =
  hom_of (snd (arrow_tensor_boundary I H p q r)).
Proof.
  intros depth directed. pose proof (arrow_tensor_boundary_spheres I H p q r depth directed) as equal.
  destruct (arrow_tensor_boundary I H p q r) as [s t]. cbn [fst snd]. intuition congruence.
Qed.

Lemma arrow_tensor_tens_shape I H p q :
  arrow_tensor_directed_faces H ->
  base_of (tens I H p q) = base_of (end_hom I false H) /\
  gap_of (tens I H p q) = I_at I.
Proof.
  intro directed. pose proof (arrow_tensor_tens_sphere I H p q directed) as sphere.
  split; [exact (f_equal base_of sphere)|exact (f_equal gap_of sphere)].
Qed.

Lemma arrow_tensor_at_arrow_shape I c :
  arrow_tensor_directed_faces (hom_of c) ->
  base_of (hom_of (at_arrow I c)) = base_of (end_hom I false (hom_of c)) /\
  gap_of (hom_of (at_arrow I c)) = I_at I.
Proof. rewrite at_arrow_hom. apply arrow_tensor_tens_shape. Qed.

Lemma arrow_tensor_end_base_at_slot I left X right Z g fs b :
  I_at I = length left ->
  base_of (end_hom I b (Hom (Some (left ++ X :: right, Z)) g fs)) = Some (left ++ right, Z).
Proof.
  intro slot. unfold end_hom, at_end, whisk.
  set (H := Hom (Some (left ++ X :: right, Z)) g fs).
  set (n := length (inputs H) - S (I_at I)).
  change (base_of (hom_of (whisk_ (S (S (dim H)))
    (one_plug (I_at I) n [] (if b then I_1 I else I_0 I)) None (Cel H (var 0)))) = Some (left ++ right, Z)).
  rewrite whisk_one_step. cbn [H hom_of whisk_hom base_of inputs output].
  rewrite slot, WhiskScope.flat_ins_one. reflexivity.
Qed.
