(* The generic one-vertex pasting context for [cmp_]. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import CompositeScope NamedScope ReflexivityTemplate
  ContractionReflexivityTyping ReflexivityDirected ContractionIdentity RenamingSyntax FiniteSubstitution WhiskScope.

Definition composite_face_kind H m := fst (fst (nth m (faces H) dface)).

Definition composite_partner (after : bool) (m : nat) (H : hom) : hom :=
  let G := generic 0 H in
  let o := shape_size H in
  with_face (upto m G) (composite_face_kind H m)
    (if after then tgt G m else var (S o))
    (if after then var (S o) else src G m).

Definition composite_template_levels after m H :=
  let G := generic 0 H in
  generic_ctx 0 H ++ [ty_of G; ty_of (upto m G); ty_of (composite_partner after m H)].

Definition composite_template_context after m H :=
  tel_ctx (composite_template_levels after m H).

Lemma composite_template_levels_length after m H :
  length (composite_template_levels after m H) = shape_size H + 3.
Proof.
  unfold composite_template_levels. now rewrite length_app, generic_ctx_length.
Qed.

Lemma composite_template_context_length after m H :
  length (composite_template_context after m H) = shape_size H + 3.
Proof. unfold composite_template_context. now rewrite tel_ctx_length, composite_template_levels_length. Qed.

Definition composite_template_result fuel after m H :=
  let o := shape_size H in
  lower_ty (o + 3) (ty_of (hom_of
    (cmp_ (S fuel) after m (Cel (generic 0 H) (var o))
      (Cel (composite_partner after m H) (var (S (S o))))))).

Lemma composite_template_term fuel after m H t F f :
  term (cmp_ (S fuel) after m (Cel H t) (Cel F f)) =
  coh (composite_template_context after m H) (composite_template_result fuel after m H)
    (rev (shape_args H ++ [t; if after then tgt F m else src F m; f])).
Proof.
  match goal with |- _ = ?rhs =>
    change (gencoh (composite_template_levels after m H)
      (ty_of (hom_of (cmp_ (S fuel) after m (Cel (generic 0 H) (var (shape_size H)))
       (Cel (composite_partner after m H) (var (S (S (shape_size H))))))))
      (shape_args H ++ [t; if after then tgt F m else src F m; f]) = rhs)
  end.
  unfold gencoh, composite_template_context, composite_template_result.
  now rewrite composite_template_levels_length.
Qed.

Lemma composite_template_context_cons after m H :
  composite_template_context after m H =
    lower_ty (S (S (shape_size H))) (ty_of (composite_partner after m H)) ::
    lower_ty (S (shape_size H)) (ty_of (upto m (generic 0 H))) ::
    reflexivity_context H.
Proof.
  unfold composite_template_context, composite_template_levels, reflexivity_context,
    reflexivity_shape_context, reflexivity_shape_type.
  rewrite tel_ctx_app, generic_ctx_length. reflexivity.
Qed.

Local Lemma numbered_prefix {A} (l : list A) i j :
  i <= length l ->
  firstn i (combine (seq j (length l)) l) =
  combine (seq j i) (firstn i l).
Proof.
  revert l j. induction i as [|i IH]; intros [|a l] j bound; cbn in *;
    try reflexivity; try lia.
  f_equal. apply IH. lia.
Qed.

Lemma composite_generic_upto H i :
  i <= dim H -> upto i (generic 0 H) = generic 0 (upto i H).
Proof.
  intro bound. unfold upto, generic, dim in *. destruct H as [b g fs].
  cbn [base_of gap_of faces inputs] in *. rewrite firstn_map, numbered_prefix by exact bound.
  now rewrite length_firstn, Nat.min_l by exact bound.
Qed.

Lemma composite_upto_size H i :
  i <= dim H -> shape_size (upto i H) + 2 * (dim H - i) = shape_size H.
Proof.
  intro bound. unfold shape_size. rewrite upto_dimension.
  change (base_of (upto i H)) with (base_of H).
  rewrite Nat.min_l by exact bound. lia.
Qed.

Local Lemma face_at_prefix H i :
  i < dim H ->
  upto (S i) H = with_face (upto i H) (fst (fst (nth i (faces H) dface))) (src H i) (tgt H i).
Proof.
  destruct H as [b g fs]. unfold upto, with_face, src, tgt, dim.
  cbn [base_of gap_of faces]. intro bound.
  assert (S i <= length fs) by lia. f_equal.
  revert fs bound H. induction i as [|i IH]; intros [|[[k s] t] fs] bound enough;
    cbn in *; try lia; [reflexivity|].
  f_equal. now apply IH; lia.
Qed.

Lemma composite_generic_face H i :
  i < dim H ->
  nth i (faces (generic 0 H)) dface =
    (fst (fst (nth i (faces H) dface)), var (shape_size (upto i H)), var (S (shape_size (upto i H)))).
Proof.
  intro bound.
  pose proof (face_at_prefix (generic 0 H) i) as generic_cut.
  rewrite generic_dimension in generic_cut. specialize (generic_cut bound).
  rewrite !composite_generic_upto in generic_cut by lia.
  rewrite (face_at_prefix H i bound), reflexivity_generic_add_face in generic_cut.
  assert (same : [(fst (fst (nth i (faces H) dface)),
      var (shape_size (upto i H)), var (S (shape_size (upto i H))))] =
      [(fst (fst (nth i (faces (generic 0 H)) dface)), src (generic 0 H) i, tgt (generic 0 H) i)]).
  { apply (f_equal faces) in generic_cut.
    cbn [with_face faces] in generic_cut. now apply app_inv_head in generic_cut. }
  assert (triple : forall f : kind * tm * tm, (fst (fst f), snd (fst f), snd f) = f).
  { intros [[k s] t]. reflexivity. }
  unfold src, tgt in same. rewrite triple in same. now inversion same.
Qed.

Lemma composite_prefix_step H i :
  i < dim H ->
  upto (S i) (generic 0 H) = with_face (upto i (generic 0 H))
    (fst (fst (nth i (faces H) dface))) (var (shape_size (upto i H))) (var (S (shape_size (upto i H)))).
Proof.
  intro bound. rewrite composite_generic_upto by lia.
  rewrite (face_at_prefix H i bound), reflexivity_generic_add_face.
  now rewrite composite_generic_upto by lia.
Qed.

Lemma composite_partner_scope after m H :
  m < dim H -> scoped_hom (shape_size H + 2) (composite_partner after m H).
Proof.
  intros bound. set (G := generic 0 H).
  assert (inside : m < dim G) by (unfold G; now rewrite generic_dimension).
  assert (scope : scoped_hom (shape_size H + 2) G).
  { eapply scoped_hom_weaken_depth; [|apply generic_hom_scope]. lia. }
  destruct (hom_face_scope _ G m inside scope) as [source target].
  unfold composite_partner. fold G. apply with_face_scope; [now apply scoped_upto| |];
    destruct after; first [assumption | cbn [scoped_tm]; lia].
Qed.

Lemma composite_template_levels_scope after m H :
  m < dim H -> levels_scope 0 (composite_template_levels after m H).
Proof.
  intros bound. unfold composite_template_levels. apply levels_scope_app; [apply generic_ctx_levels|].
  rewrite generic_ctx_length, Nat.add_0_l.
  intros [|[|[|i]]] A found; try (destruct i; discriminate).
  - injection found as <-. rewrite Nat.add_0_r. apply ty_of_scope, generic_hom_scope.
  - injection found as <-. apply ty_of_scope, scoped_upto.
    eapply scoped_hom_weaken_depth; [|apply generic_hom_scope]. lia.
  - injection found as <-. now apply ty_of_scope, composite_partner_scope.
Qed.

Lemma lowered_telescope_lookup D i A :
  levels_scope 0 D -> nth_error D i = Some A ->
  tyat (tel_ctx D) (length D - 1 - i) = lower_ty (length D) A.
Proof.
  induction D as [|B D IH] using rev_ind in i, A |- *.
  - intros _ found. destruct i; discriminate.
  - intros scope found. rewrite tel_ctx_app. cbn [tel_ctx_from].
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
    assert (scoped : scoped_ty i A).
    { pose proof (scope i A found) as valid. exact valid. }
    assert (inside : i < S (length D)).
    { replace (S (length D)) with (length (D ++ [B])) by (rewrite length_app; cbn; lia).
      apply nth_error_Some. now rewrite found. }
    destruct (Nat.eq_dec i (length D)) as [->|earlier].
    + replace (S (length D) - 1 - length D) with 0 by lia.
      change (wk_ty 1 (lower_ty (length D) B) = lower_ty (S (length D)) A).
      rewrite nth_error_app2, Nat.sub_diag in found by lia. injection found as <-.
      replace (S (length D)) with (length D + 1) by lia.
      now rewrite reflexivity_lower_ambient.
    + assert (before : i < length D) by lia.
      rewrite nth_error_app1 in found by exact before.
      replace (S (length D) - 1 - i) with (1 + (length D - 1 - i)) by lia.
      change (tyat ([lower_ty (length D) B] ++ tel_ctx D)
        (length [lower_ty (length D) B] + (length D - 1 - i)) = lower_ty (S (length D)) A).
      rewrite reflexivity_prefix_lookup.
      cbn [length]. rewrite (IH i A).
      * replace (S (length D)) with (length D + 1) by lia.
        symmetry. apply reflexivity_lower_ambient.
        eapply scoped_ty_weaken_depth; [|exact scoped]. lia.
      * intros j C member. apply scope. now rewrite nth_error_app1 by (apply nth_error_Some; rewrite member; discriminate).
      * exact found.
Qed.

Definition composite_carrier H i := lower_ty (shape_size H + 3) (ty_of (upto i (generic 0 H))).
Definition composite_src_index H i := shape_size H + 2 - shape_size (upto i H).
Definition composite_tgt_index H i := shape_size H + 2 - S (shape_size (upto i H)).

Lemma composite_template_binding_lookup after m H i A :
  m < dim H -> nth_error (composite_template_levels after m H) i = Some A ->
  tyat (composite_template_context after m H) (shape_size H + 2 - i) =
    lower_ty (shape_size H + 3) A.
Proof.
  intros bound found.
  pose proof (lowered_telescope_lookup _ i A (composite_template_levels_scope after m H bound) found) as lookup.
  rewrite composite_template_levels_length in lookup.
  replace (shape_size H + 2 - i) with (shape_size H + 3 - 1 - i) by lia.
  exact lookup.
Qed.

Lemma composite_upto_all H : upto (dim H) H = H.
Proof.
  destruct H as [b g fs]. unfold upto, dim. cbn [base_of gap_of faces].
  now rewrite firstn_all.
Qed.

Lemma composite_template_lookup_t after m H :
  m < dim H ->
  tyat (composite_template_context after m H) 2 = composite_carrier H (dim H).
Proof.
  intro bound.
  assert (level : nth_error (composite_template_levels after m H) (shape_size H) =
    Some (ty_of (generic 0 H))).
  { unfold composite_template_levels. rewrite nth_error_app2, generic_ctx_length, Nat.sub_diag
      by now rewrite generic_ctx_length. reflexivity. }
  pose proof (composite_template_binding_lookup _ _ _ _ _ bound level) as lookup.
  replace (shape_size H + 2 - shape_size H) with 2 in lookup by lia.
  unfold composite_carrier. rewrite composite_generic_upto by lia.
  now rewrite composite_upto_all.
Qed.

Lemma composite_template_lookup_new_end after m H :
  m < dim H ->
  tyat (composite_template_context after m H) 1 = composite_carrier H m.
Proof.
  intro bound.
  assert (level : nth_error (composite_template_levels after m H) (S (shape_size H)) =
     Some (ty_of (upto m (generic 0 H)))).
  { unfold composite_template_levels. rewrite nth_error_app2, generic_ctx_length
      by (rewrite generic_ctx_length; lia).
    now replace (S (shape_size H) - shape_size H) with 1 by lia. }
  pose proof (composite_template_binding_lookup _ _ _ _ _ bound level) as lookup.
  replace (shape_size H + 2 - S (shape_size H)) with 1 in lookup by lia.
  exact lookup.
Qed.

Lemma composite_template_lookup_f after m H :
  m < dim H ->
  tyat (composite_template_context after m H) 0 =
    cell (fst (fst (nth m (faces H) dface))) (gap_of H) (composite_carrier H m)
      (var (if after then composite_tgt_index H m else 1))
      (var (if after then 1 else composite_src_index H m)).
Proof.
  intro bound.
  assert (level : nth_error (composite_template_levels after m H) (S (S (shape_size H))) =
     Some (ty_of (composite_partner after m H))).
  { unfold composite_template_levels. rewrite nth_error_app2, generic_ctx_length
      by (rewrite generic_ctx_length; lia).
    now replace (S (S (shape_size H)) - shape_size H) with 2 by lia. }
  pose proof (composite_template_binding_lookup _ _ _ _ _ bound level) as lookup.
  replace (shape_size H + 2 - S (S (shape_size H))) with 0 in lookup by lia.
  rewrite lookup. unfold composite_partner. rewrite reflexivity_type_add_face.
  unfold src, tgt. rewrite composite_generic_face by exact bound.
  unfold composite_carrier, composite_src_index, composite_tgt_index.
  replace (shape_size H + 3 - 1) with (shape_size H + 2) by lia.
  destruct after; cbn [lower_ty ren_ty tr_ty tr_tm fst snd gap_of upto generic];
    f_equal; f_equal; lia.
Qed.

Local Lemma pair_levels_lookup (F : nat -> ty) n d i :
  i < d ->
  let L := flat_map (fun j => [F j; F j]) (seq n d) in
  nth_error L (2 * i) = Some (F (n + i)) /\
  nth_error L (S (2 * i)) = Some (F (n + i)).
Proof.
  revert n d. induction i as [|i IH]; intros n [|d] inside; try lia.
  - cbn [seq flat_map app nth_error Nat.mul]. rewrite !Nat.add_0_r. now split.
  - replace (2 * S i) with (S (S (2 * i))) by lia.
    cbn [seq flat_map app nth_error].
    replace (n + S i) with (S n + i) by lia.
    apply IH. lia.
Qed.

Lemma composite_template_lookup_old_face after m H i :
  m < dim H -> i < dim H ->
  tyat (composite_template_context after m H) (composite_src_index H i) = composite_carrier H i /\
  tyat (composite_template_context after m H) (composite_tgt_index H i) = composite_carrier H i.
Proof.
  intros cut inside.
  assert (levels :
    nth_error (composite_template_levels after m H) (shape_size (upto i H)) =
      Some (ty_of (upto i (generic 0 H))) /\
    nth_error (composite_template_levels after m H) (S (shape_size (upto i H))) =
      Some (ty_of (upto i (generic 0 H)))).
  { pose proof (composite_upto_size H i ltac:(lia)) as size.
    assert (first : S (shape_size (upto i H)) < length (generic_ctx 0 H)).
    { rewrite generic_ctx_length. lia. }
    unfold composite_template_levels. rewrite !nth_error_app1 by lia.
    unfold generic_ctx.
    set (Objects := match base_of H with
      | Some (Xs, _) => repeat star (S (length Xs)) | None => [] end).
    assert (arity : shape_size (upto i H) = length Objects + 2 * i).
    { unfold shape_size, Objects.
      change (base_of (upto i H)) with (base_of H).
      rewrite upto_dimension, Nat.min_l by lia.
      destruct (base_of H) as [[Xs Z]|]; [now rewrite repeat_length|reflexivity]. }
    rewrite !nth_error_app2, arity by lia.
    replace (length Objects + 2 * i - length Objects) with (2 * i) by lia.
    replace (S (length Objects + 2 * i) - length Objects) with (S (2 * i)) by lia.
    unfold generic_faces. pose proof (pair_levels_lookup (fun j => ty_of (upto j (generic 0 H)))
      0 (dim H) i inside) as lookup. exact lookup. }
  unfold composite_src_index, composite_tgt_index, composite_carrier.
  destruct levels as [source target]. split; now apply composite_template_binding_lookup.
Qed.

Lemma composite_directed_kind H i :
  all_to (ty_of H) -> i < dim H -> fst (fst (nth i (faces H) dface)) = To.
Proof.
  intros directed bound.
  assert (directed_faces : Forall (fun f => fst (fst f) = To) (faces H)).
  { clear bound i. destruct H as [b g fs]. cbn [faces].
    induction fs as [|[[k s] t] fs IH] using rev_ind; [constructor|].
    change (all_to (ty_of (with_face (Hom b g fs) k s t))) in directed.
    rewrite reflexivity_type_add_face in directed.
    destruct directed as [-> directed]. apply Forall_app. split; [now apply IH|].
    now repeat constructor. }
  rewrite Forall_forall in directed_faces. apply directed_faces. now apply nth_In.
Qed.

Lemma composite_carrier_step H i :
  i < dim H ->
  composite_carrier H (S i) =
  cell (fst (fst (nth i (faces H) dface))) (gap_of H) (composite_carrier H i)
    (var (composite_src_index H i)) (var (composite_tgt_index H i)).
Proof.
  intro inside. unfold composite_carrier. rewrite composite_prefix_step by exact inside.
  rewrite reflexivity_type_add_face. unfold composite_src_index, composite_tgt_index.
  match goal with |- _ = ?rhs =>
    change (cell (fst (fst (nth i (faces H) dface))) (gap_of H)
      (lower_ty (shape_size H + 3) (ty_of (upto i (generic 0 H))))
      (var (shape_size H + 3 - 1 - shape_size (upto i H)))
      (var (shape_size H + 3 - 1 - S (shape_size (upto i H)))) = rhs)
  end.
  now replace (shape_size H + 3 - 1) with (shape_size H + 2) by lia.
Qed.

Lemma composite_carrier_levels H i :
  i <= dim H -> levels (composite_carrier H i) = i.
Proof.
  induction i as [|i IH]; intro bound.
  - unfold composite_carrier. destruct H as [[[]|] g fs]; reflexivity.
  - rewrite composite_carrier_step by lia. cbn [levels]. now rewrite IH by lia.
Qed.

(* A cut reads the two names at depth [m] in the type of the ladder's tip. *)
Local Fixpoint composite_cut (m : nat) (A : ty) : option (ty * tm * tm) :=
  match A with
  | cell _ _ B s t => if levels B =? m then Some (B, s, t) else composite_cut m B
  | _ => None
  end.

Local Lemma composite_cut_empty m A :
  levels A <= m -> composite_cut m A = None.
Proof.
  induction A as [|Xs Z|k g B IH s t]; intros bound; [reflexivity|reflexivity|].
  cbn [levels] in bound. cbn [composite_cut].
  assert ((levels B =? m) = false) as lower by (apply Nat.eqb_neq; lia).
  rewrite lower. apply IH. lia.
Qed.

Local Lemma composite_carrier_cut H m i :
  m < i -> i <= dim H ->
  composite_cut m (composite_carrier H i) =
    Some (composite_carrier H m, var (composite_src_index H m), var (composite_tgt_index H m)).
Proof.
  induction i as [|i IH]; intros lower bound; [lia|].
  rewrite composite_carrier_step by lia. cbn [composite_cut].
  rewrite composite_carrier_levels by lia.
  destruct (i =? m) eqn:same.
  - now apply Nat.eqb_eq in same as ->.
  - apply Nat.eqb_neq in same. apply IH; lia.
Qed.

Local Lemma composite_old_globe_globular D g p A G :
  reflexivity_globe D g p A G -> globular D g A G.
Proof.
  induction 1 as [A top|A x y child source target shape typed].
  - constructor; [exact top|constructor].
  - constructor; [exact source|]. constructor; [exact typed|exact target|constructor].
Qed.

Local Lemma composite_cut_through_globe D g p A G :
  reflexivity_globe D g p A G ->
  forall m, m < levels A -> composite_cut m (D p) = composite_cut m A.
Proof.
  induction 1 as [A top|A x y child source target shape IH]; intros m smaller.
  - now rewrite top.
  - rewrite IH by (cbn [levels]; lia). cbn [composite_cut].
    assert ((levels A =? m) = false) as higher by (apply Nat.eqb_neq; lia).
    now rewrite higher.
Qed.

Local Lemma permute_two_fresh (x : nat) xs :
  Permutation (x :: 0 :: 1 :: xs) (0 :: 1 :: x :: xs).
Proof.
  eapply Permutation_trans; [apply perm_swap|].
  apply perm_skip, perm_swap.
Qed.

Local Lemma composite_globe_insert D g p A G :
  reflexivity_globe D g p A G ->
  forall (after : bool) m B s t, levels A <= m ->
  composite_cut m (D p) = Some (B, var s, var t) ->
  D 1 = B ->
  D 0 = cell To g B (var (if after then t else 1)) (var (if after then 1 else s)) ->
  exists G', globular D g A G' /\ Permutation (globe_vars G') (0 :: 1 :: globe_vars G).
Proof.
  induction 1 as [A top|A x y child source target shape IH];
    intros after m B s t upper cut new_end new_cell.
  - rewrite top, composite_cut_empty in cut by exact upper. discriminate.
  - destruct (Nat.eq_dec (levels A) m) as [at_cut|before_cut].
    + rewrite (composite_cut_through_globe _ _ _ _ _ shape m) in cut by (cbn [levels]; lia).
      cbn [composite_cut] in cut. rewrite at_cut, Nat.eqb_refl in cut.
      injection cut as <- <- <-.
      pose proof (composite_old_globe_globular _ _ _ _ _ shape) as child_typed.
      destruct after.
      * exists (Glob x [(child, y); (Glob 0 [], 1)]). split.
        -- constructor; [exact source|].
           constructor; [exact child_typed|exact target|].
           constructor; [constructor; [exact new_cell|constructor]|exact new_end|constructor].
        -- change (Permutation (x :: globe_vars child ++ [y;0;1])
              (0 :: 1 :: x :: globe_vars child ++ [y])).
           change (Permutation ([x] ++ globe_vars child ++ [y] ++ [0;1])
              ([0;1] ++ [x] ++ globe_vars child ++ [y])).
           rewrite (app_assoc (globe_vars child) [y] [0;1]).
           exact (Permutation_app_comm ([x] ++ (globe_vars child ++ [y])) [0;1]).
      * exists (Glob 1 [(Glob 0 [], x); (child, y)]). split.
        -- constructor; [exact new_end|].
           constructor; [constructor; [exact new_cell|constructor]|exact source|].
           constructor; [exact child_typed|exact target|constructor].
        -- cbn [globe_vars app]. apply perm_swap.
    + assert (below : levels (cell To g A (var x) (var y)) <= m) by (cbn [levels]; lia).
      destruct (IH after m B s t below cut new_end new_cell) as (child' & typed & names).
      exists (Glob x [(child', y)]). split.
      * constructor; [exact source|]. constructor; [exact typed|exact target|constructor].
      * cbn [globe_vars].
        eapply Permutation_trans.
        -- apply perm_skip, Permutation_app_tail. exact names.
        -- cbn [app]. apply permute_two_fresh.
Qed.

Local Lemma composite_edges_names Xs :
  flat_map tree_vars (map Edge Xs) = Xs.
Proof. induction Xs; cbn [map tree_vars flat_map app]; congruence. Qed.

Lemma composite_template_pasting after m H :
  all_to (ty_of H) -> gap_of H <= length (inputs H) -> m < dim H ->
  let D := composite_template_context after m H in
  pasting (tyat D) (seq 0 (length D)).
Proof.
  intros directed arity bound. cbn zeta.
  set (P := [lower_ty (S (S (shape_size H))) (ty_of (composite_partner after m H));
             lower_ty (S (shape_size H)) (ty_of (upto m (generic 0 H)))]).
  pose proof (reflexivity_directed_ladder H P directed arity) as old.
  cbn zeta in old.
  assert (context : P ++ reflexivity_context H = composite_template_context after m H).
  { unfold P. symmetry. exact (composite_template_context_cons after m H). }
  rewrite context in old.
  destruct old as (G & Xs & Y & shape & out & ins & gap & names).
  change (let D := tyat (composite_template_context after m H) in
    reflexivity_globe D (gap_of H) 2 (maps (map var Xs) (var Y)) G) in shape.
  change (Permutation (Y :: globe_vars G ++ Xs) (seq 2 (length (reflexivity_context H)))) in names.
  pose proof (composite_template_lookup_new_end after m H bound) as new_end.
  pose proof (composite_template_lookup_f after m H bound) as new_cell.
  rewrite (composite_directed_kind H m directed bound) in new_cell.
  assert (cut : composite_cut m (tyat (composite_template_context after m H) 2) =
    Some (composite_carrier H m, var (composite_src_index H m), var (composite_tgt_index H m))).
  { rewrite composite_template_lookup_t by exact bound. now apply composite_carrier_cut. }
  destruct (composite_globe_insert _ _ _ _ _ shape after m _ _ _ (Nat.le_0_l _) cut new_end new_cell)
    as (G' & typed & extended_names).
  exists (Vertex G' (gap_of H) Y (map Edge Xs)). split.
  - constructor.
    + exact out.
    + now rewrite length_map.
    + now rewrite map_map.
    + apply Forall_map. eapply Forall_impl; [|exact ins]. intros x found. now constructor.
  - cbn [tree_vars]. rewrite composite_edges_names.
    rewrite <- context. change (Permutation (Y :: globe_vars G' ++ Xs)
      (0 :: 1 :: seq 2 (length (reflexivity_context H)))).
    eapply Permutation_trans.
    + apply perm_skip, Permutation_app_tail. exact extended_names.
    + cbn [app]. eapply Permutation_trans; [apply permute_two_fresh|].
      now apply perm_skip, perm_skip.
Qed.

Local Lemma composite_template_lookup_no_eq after m H :
  all_to (ty_of H) -> m < dim H ->
  forall x, In x (seq 0 (length (composite_template_context after m H))) ->
    ~ is_eq (tyat (composite_template_context after m H) x).
Proof.
  intros directed bound [|[|x]] member.
  - rewrite composite_template_lookup_f, composite_directed_kind by assumption.
    cbn [is_eq]. tauto.
  - rewrite composite_template_lookup_new_end by exact bound.
    destruct m as [|m].
    + unfold composite_carrier. destruct H as [[[]|] g fs]; cbn [is_eq]; tauto.
    + rewrite composite_carrier_step, composite_directed_kind by (try assumption; lia).
      cbn [is_eq]. tauto.
  - set (P := [lower_ty (S (S (shape_size H))) (ty_of (composite_partner after m H));
               lower_ty (S (shape_size H)) (ty_of (upto m (generic 0 H)))]).
    change (S (S x)) with (length P + x) in *.
    rewrite composite_template_context_cons in member |- *.
    change (~ is_eq (tyat (P ++ reflexivity_context H) (length P + x))).
    apply reflexivity_directed_lookup_no_eq; [exact directed|].
    change (In (S (S x)) (seq 2 (length (reflexivity_context H)))).
    change (In (S (S x)) (seq 0 (2 + length (reflexivity_context H)))) in member.
    apply in_seq in member. apply in_seq. lia.
Qed.

Lemma composite_template_ct after m H :
  all_to (ty_of H) -> gap_of H <= length (inputs H) -> m < dim H ->
  let D := composite_template_context after m H in
  ct D (State var (seq 0 (length D))).
Proof.
  intros directed gap bound. cbn zeta.
  apply equality_free_contraction.
  - apply Forall_forall. intros A present.
    apply In_nth_error in present as (x & found).
    assert (inside : In x (seq 0 (length (composite_template_context after m H)))).
    { apply in_seq. split; [lia|]. apply nth_error_Some. now rewrite found. }
    pose proof (composite_template_lookup_no_eq after m H directed bound x inside) as not_eq.
    unfold tyat in not_eq. rewrite found in not_eq.
    destruct A as [|Xs Z|[|] g B s t]; cbn [wk_ty ren_ty tr_ty is_eq] in *; tauto.
  - split; [reflexivity|now apply composite_template_pasting].
Qed.
