(* Full globular tables and their ordered tensor in a planar piece. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation ZArith.BinInt Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarComplexOrder
  TensorTables BasisAtoms.
Import ListNotations.
Open Scope Z_scope.


(* A finite list of full vertex tables. Its product follows the given
   order, including the empty product at the end of the word. *)
Inductive vertex_tables : list directed_complex -> Type :=
| vertex_tables_nil : vertex_tables []
| vertex_tables_cons K Ks n (x : nu K n) (rest : vertex_tables Ks) :
    vertex_tables (K :: Ks).

Fixpoint vertex_tables_degree Ks (vs : vertex_tables Ks) : nat :=
  match vs with
  | vertex_tables_nil => O
  | vertex_tables_cons _ _ n _ rest => (n + vertex_tables_degree _ rest)%nat
  end.

Fixpoint tensor_vertex_tables Ks (vs : vertex_tables Ks) :
    nu (tensor_product Ks) (vertex_tables_degree Ks vs).
Proof.
  destruct vs as [|K Ks n x rest].
  - exact (exist _ point_table (atom_cell _ _ _ (point_basis_atom tt))).
  - pose (y := tensor_vertex_tables Ks rest).
    exact (exist _ (tensor_table K (tensor_product Ks) (proj1_sig x) (proj1_sig y))
      (tensor_table_cell K (tensor_product Ks) n (vertex_tables_degree Ks rest)
        _ _ (proj2_sig x) (proj2_sig y))).
Defined.

Lemma tensor_vertex_tables_top K Ks n (x : nu K n) (rest : vertex_tables Ks) side :
  proj1_sig (tensor_vertex_tables (K :: Ks) (vertex_tables_cons K Ks n x rest))
    (n + vertex_tables_degree Ks rest)%nat side =
  list_prod (proj1_sig x n side)
    (proj1_sig (tensor_vertex_tables Ks rest) (vertex_tables_degree Ks rest)
      (tensor_side n side)).
Proof.
  cbn [tensor_vertex_tables proj1_sig].
  apply tensor_table_top; apply proj2_sig.
Qed.

Section SuspendTable.
Context (K L : directed_complex) (embed : dc_basis K -> dc_basis L)
  (s t : dc_basis L).
Context (grade_shift : forall a, dc_degree (embed a) = S (dc_degree a))
  (s_grade : dc_degree s = O) (t_grade : dc_degree t = O)
  (s_aug : dc_augmentation s = 1) (t_aug : dc_augmentation t = 1)
  (zero_boundary : forall a f, dc_degree a = O ->
     boundary_test L f (embed a) = dc_augmentation a * (f t - f s))
  (positive_boundary : forall a f, dc_degree a <> O ->
     boundary_test L f (embed a) = boundary_test K (fun b => f (embed b)) a).

Definition suspend_table (x : table K) : table L :=
  fun i side => match i with
  | O => [if side then t else s]
  | S j => map embed (x j side)
  end.

Local Lemma evaluate_embed cs f :
  evaluate (positive_chain (map embed cs)) f =
  evaluate (positive_chain cs) (fun a => f (embed a)).
Proof.
  induction cs as [|a cs IH]; [reflexivity|].
  cbn [map]. now rewrite !evaluate_positive_cons, IH.
Qed.

Theorem suspend_table_cell n x :
  nu_cell K n x -> nu_cell L (S n) (suspend_table x).
Proof.
  intro valid. constructor.
  - intros [|i] side; cbn [suspend_table].
    + destruct side; constructor; auto.
    + apply Forall_map. eapply Forall_impl; [|apply (nu_grade K n x valid i side)].
      intros a degree. now rewrite grade_shift, degree.
  - intros side. unfold row. cbn [suspend_table].
    rewrite evaluate_positive_cons. destruct side; rewrite ?s_aug, ?t_aug; reflexivity.
  - intros [|i] side f; unfold row; cbn [suspend_table].
    + rewrite evaluate_embed, !evaluate_positive_cons.
      assert (zero_row : evaluate (positive_chain (x O side))
        (fun a => boundary_test L f (embed a)) =
        evaluate (positive_chain (x O side)) (fun a => dc_augmentation a * (f t - f s))).
      { apply evaluate_agree. intros a k occurs. apply zero_boundary.
        apply in_map_iff in occurs as (b & equal & member).
        injection equal as <- _. pose proof (nu_grade _ _ _ valid O side) as graded.
        now apply Forall_forall with (x := b) in graded. }
      rewrite zero_row, evaluate_factor_right.
      change (row K x O side dc_augmentation * (f t - f s) =
        f t + 0 - (f s + 0)).
      rewrite (nu_augment K n x valid). lia.
    + rewrite !evaluate_embed.
      assert (positive_row : evaluate (positive_chain (x (S i) side))
        (fun a => boundary_test L f (embed a)) =
        evaluate (positive_chain (x (S i) side)) (boundary_test K (fun a => f (embed a)))).
      { apply evaluate_agree. intros a k occurs. apply positive_boundary.
        apply in_map_iff in occurs as (b & equal & member).
        injection equal as <- _. pose proof (nu_grade _ _ _ valid (S i) side) as graded.
        apply Forall_forall with (x := b) in graded; congruence. }
      rewrite positive_row. exact (nu_boundary _ _ _ valid i side (fun a => f (embed a))).
  - intro f. unfold row. cbn [suspend_table].
    rewrite !evaluate_embed. apply (nu_top _ _ _ valid).
  - intros [|i] side above; [lia|]. cbn [suspend_table].
    rewrite (nu_truncate _ _ _ valid i side) by lia. reflexivity.
Qed.
End SuspendTable.

From CaTTExp.FreeStructure Require Import GlobeComplex GlobeAtoms.

Section GlobeBranch.
Context (D : look) (g : nat) (A : ty) (P Q : globe) (s t : nat)
  (outer : globular D g A P)
  (inner : globular D g (cell To g A (var s) (var t)) Q)
  (includes : incl (globe_vars Q) (globe_vars P))
  (S0 T0 : dc_basis (lambda_complex D A P g outer))
  (name_s : basis_name S0 = s) (name_t : basis_name T0 = t)
  (type_s : D s = A) (type_t : D t = A).

Local Abbreviation K := (lambda_complex D (cell To g A (var s) (var t)) Q g inner).
Local Abbreviation L := (lambda_complex D A P g outer).

Definition globe_branch_embed (b : dc_basis K) : dc_basis L :=
  exist _ (basis_name b) (proj2 (name_present_spec _ _) (includes _ (basis_present _ b))).

Local Lemma branch_type_floor (b : dc_basis K) :
  (S (levels A) <= levels (D (basis_name b)))%nat.
Proof.
  destruct (globular_local_faces D g _ Q inner _ (basis_present _ b))
    as [base|(B & x & y & cell_type & sx & ty & has_x & has_y & dim)].
  - rewrite base. cbn [levels]. lia.
  - rewrite cell_type. cbn [levels] in *. lia.
Qed.

Local Lemma branch_grade (b : dc_basis K) :
  dc_degree (globe_branch_embed b) = S (dc_degree b).
Proof.
  pose proof (branch_type_floor b).
  change ((levels (D (basis_name b)) - levels A)%nat =
    S (levels (D (basis_name b)) - S (levels A)))%nat. lia.
Qed.

Local Lemma branch_lookup (a : dc_basis L) :
  basis_lookup (globe_vars P) (basis_name a) = Some a.
Proof.
  destruct (basis_lookup_present _ _ (basis_present _ a)) as [b [lookup equal]].
  now apply basis_name_injective in equal; subst b.
Qed.

Local Lemma branch_zero b f : dc_degree b = O ->
    boundary_test L f (globe_branch_embed b) = dc_augmentation b * (f T0 - f S0).
Proof.
  intro zero.
  assert (base : D (basis_name b) = cell To g A (var s) (var t)).
  { destruct (globular_local_faces D g _ Q inner _ (basis_present _ b))
      as [base|(B & x & y & cell_type & sx & ty & has_x & has_y & dim)]; [exact base|].
    change ((levels (D (basis_name b)) - S (levels A))%nat = O) in zero.
    rewrite cell_type in zero. cbn [levels] in zero, dim. lia. }
  change (evaluate (globe_boundary D A P (globe_branch_embed b)) f =
    globe_augmentation D (cell To g A (var s) (var t)) Q b * (f T0 - f S0)).
  unfold globe_boundary, globe_augmentation.
  change (globe_degree D (cell To g A (var s) (var t)) Q b = O) in zero.
  rewrite <- (name_s), <- (name_t) in base.
  rewrite zero. cbn [Nat.eqb].
  assert (shift : globe_degree D A P (globe_branch_embed b) =
    S (globe_degree D (cell To g A (var s) (var t)) Q b)) by apply branch_grade.
  rewrite shift. cbn [Nat.eqb].
  cbn [globe_branch_embed basis_name proj1_sig].
  rewrite base, !branch_lookup. cbn [evaluate]. lia.
Qed.

Local Lemma branch_positive b f : dc_degree b <> O ->
    boundary_test L f (globe_branch_embed b) =
    boundary_test K (fun a => f (globe_branch_embed a)) b.
Proof.
  intro positive.
  destruct (globe_boundary_faces D _ Q g inner b ltac:(change (globe_degree D (cell To g A (var s) (var t)) Q b <> O) in positive; lia))
    as (B & a & c & cell_type & src & dst & degree & same & boundary).
  unfold boundary_test.
  change (evaluate (globe_boundary D A P (globe_branch_embed b)) f =
    evaluate (globe_boundary D (cell To g A (var s) (var t)) Q b) (fun a' => f (globe_branch_embed a'))).
  rewrite boundary. unfold globe_boundary at 1.
  assert (shift : globe_degree D A P (globe_branch_embed b) =
    S (globe_degree D (cell To g A (var s) (var t)) Q b)) by apply branch_grade.
  rewrite shift. cbn [Nat.eqb globe_branch_embed basis_name proj1_sig]. rewrite cell_type.
  replace (basis_name a) with (basis_name (globe_branch_embed a)) by reflexivity.
  replace (basis_name c) with (basis_name (globe_branch_embed c)) by reflexivity.
  now rewrite !branch_lookup.
Qed.

Theorem suspend_globe_branch n (x : table K) :
  nu_cell K n x -> nu_cell L (S n) (suspend_table K L globe_branch_embed S0 T0 x).
Proof.
  apply suspend_table_cell; try exact branch_grade; try exact branch_zero;
    try exact branch_positive.
  - change (globe_degree D A P S0 = O). unfold globe_degree. rewrite name_s, type_s. lia.
  - change (globe_degree D A P T0 = O). unfold globe_degree. rewrite name_t, type_t. lia.
  - change (globe_augmentation D A P S0 = 1).
    unfold globe_augmentation, globe_degree. rewrite name_s, type_s, Nat.sub_diag. reflexivity.
  - change (globe_augmentation D A P T0 = 1).
    unfold globe_augmentation, globe_degree. rewrite name_t, type_t, Nat.sub_diag. reflexivity.
Qed.
End GlobeBranch.

From CaTTExp.FreeStructure Require Import BasisTransport.

Local Definition named_inclusion ns ms (included : incl ns ms) (b : named_basis ns) :
  named_basis ms :=
  exist _ (basis_name b) (proj2 (name_present_spec _ _) (included _ (basis_present _ b))).

Local Lemma basis_lookup_self names (a : named_basis names) :
  basis_lookup names (basis_name a) = Some a.
Proof.
  destruct (basis_lookup_present _ _ (basis_present _ a)) as [b [lookup equal]].
  now apply basis_name_injective in equal; subst b.
Qed.

Local Lemma same_rank_globe_inclusion D g A Q P
    (inner : globular D g A Q) (outer : globular D g A P)
    (included : incl (globe_vars Q) (globe_vars P)) :
  basis_map (lambda_complex D A Q g inner) (lambda_complex D A P g outer)
    (named_inclusion _ _ included).
Proof.
  constructor; try reflexivity.
  intros a f.
  change (evaluate (globe_boundary D A P (named_inclusion _ _ included a)) f =
    evaluate (globe_boundary D A Q a) (fun b => f (named_inclusion _ _ included b))).
  destruct (Nat.eq_dec (globe_degree D A Q a) O) as [zero|positive].
  - unfold globe_boundary.
    assert (same : globe_degree D A P (named_inclusion _ _ included a) =
      globe_degree D A Q a) by reflexivity.
    now rewrite same, zero.
  - destruct (globe_boundary_faces D A Q g inner a ltac:(lia))
      as (B & s & t & type & _ & _ & _ & _ & boundary).
    rewrite boundary. unfold globe_boundary at 1.
    assert (same : globe_degree D A P (named_inclusion _ _ included a) =
      globe_degree D A Q a) by reflexivity.
    rewrite same, (proj2 (Nat.eqb_neq _ _) positive).
    change (D (basis_name (named_inclusion _ _ included a)) = cell To g B (var (basis_name s)) (var (basis_name t))) in type.
    rewrite type.
    replace (basis_name s) with (basis_name (named_inclusion _ _ included s)) by reflexivity.
    replace (basis_name t) with (basis_name (named_inclusion _ _ included t)) by reflexivity.
    now rewrite !basis_lookup_self.
Qed.

Local Lemma table_raise K n m x :
  nu_cell K n x -> (n <= m)%nat -> nu_cell K m x.
Proof.
  intros valid bound. induction bound; [exact valid|now apply identity_cell].
Qed.

Local Lemma compose_branch_tables K n m (x y : table K) s t u :
  nu_cell K (S n) x -> nu_cell K m y ->
  x O false = [s] -> x O true = [t] ->
  y O false = [t] -> y O true = [u] ->
  let z := compose K O x y in
  nu_cell K (Nat.max (S n) m) z /\ z O false = [s] /\ z O true = [u].
Proof.
  intros valid_x valid_y left_x right_x left_y right_y z. split.
  - apply compose_cell; [lia| | |].
    + eapply table_raise; [exact valid_x|apply Nat.le_max_l].
    + eapply table_raise; [exact valid_y|apply Nat.le_max_r].
    + intros [|i] side f; unfold row.
      * now rewrite !face_at, right_x, left_y.
      * now rewrite !face_above by lia.
  - subst z. cbn [compose Nat.compare]. now split.
Qed.

Fixpoint globe_last (x : nat) (branches : list (globe * nat)) : nat :=
  match branches with [] => x | (_,y) :: rest => globe_last y rest end.

Fixpoint globe_height (P : globe) : nat :=
  match P with Glob _ branches =>
    (fix heights bs := match bs with
    | [] => O
    | (Q,_) :: rest => Nat.max (S (globe_height Q)) (heights rest)
    end) branches
  end.

(* Positive rows concatenate the preceding rows of the branches. *)
Fixpoint globe_rows (P : globe) (i : nat) (side : bool) : list nat :=
  match P with
  | Glob s bs =>
    match i with
    | O => [if side then globe_last s bs else s]
    | S j =>
      (fix rows branches :=
        match branches with
        | [] => []
        | (Q, _) :: tail => globe_rows Q j side ++ rows tail
        end) bs
    end
  end.

Definition globe_has_total_table D g A P :=
  forall (typed : globular D g A P), NoDup (globe_vars P) ->
  match P as p return globular D g A p -> Prop with
  | Glob s bs => fun shape =>
    exists (x : table (lambda_complex D A (Glob s bs) g shape)) source target,
      nu_cell _ (globe_height (Glob s bs)) x /\
      x O false = [source] /\ x O true = [target] /\
      basis_name source = s /\ basis_name target = globe_last s bs /\
      forall i side, map basis_name (x i side) = globe_rows (Glob s bs) i side
  end typed.

Theorem globular_total_table D g :
  (forall A P, globular D g A P -> globe_has_total_table D g A P) /\
  (forall A s bs, globulars D g A s bs -> D s = A ->
    globe_has_total_table D g A (Glob s bs)).
Proof.
  apply (local_globular_mutind D g).
  - intros A s bs ds _ IH. exact (IH ds).
  - intros A s ds typed distinct.
    assert (has_s : In s (globe_vars (Glob s []))) by now left.
    destruct (basis_lookup_present _ _ has_s) as (source & _ & name_s).
    destruct (lambda_unital_basis D g A (Glob s []) typed distinct source) as (x & atom).
    assert (zero : dc_degree (d:=lambda_complex D A (Glob s []) g typed) source = O).
    { change (globe_degree D A (Glob s []) source = O).
      unfold globe_degree. rewrite name_s, ds. lia. }
    exists x, source, source.
    pose proof (atom_cell _ _ _ atom) as cell_ok.
    pose proof (atom_top _ _ _ atom) as top.
    rewrite zero in cell_ok, top. split; [exact cell_ok|].
    split; [exact (top false)|]. split; [exact (top true)|].
    split; [exact name_s|]. split; [exact name_s|].
    intros [|i] side.
    + rewrite (top side), map_cons, name_s. now destruct side.
    + rewrite (nu_truncate _ _ _ cell_ok (S i) side) by lia. reflexivity.
  - intros A s Q t bs inner IH dt tail IH_tail ds typed distinct.
    set (whole := Glob s ((Q,t)::bs)).
    set (rest := Glob t bs).
    assert (shape_rest : globular D g A rest) by now constructor.
    assert (has_s : In s (globe_vars whole)) by now left.
    assert (has_t : In t (globe_vars whole)).
    { apply local_faces_cons. right. right. now left. }
    assert (inside_Q : incl (globe_vars Q) (globe_vars whole)).
    { intros a inside. apply local_faces_cons. now right; left. }
    assert (inside_rest : incl (globe_vars rest) (globe_vars whole)).
    { intros a inside. apply local_faces_cons. now right; right. }
    assert (distinct_Q : NoDup (globe_vars Q)).
    { apply NoDup_cons_iff in distinct as [_ tail_distinct].
      exact (NoDup_app_remove_r _ _ tail_distinct). }
    assert (distinct_rest : NoDup (globe_vars rest)).
    { apply NoDup_cons_iff in distinct as [_ tail_distinct].
      exact (NoDup_app_remove_l _ _ tail_distinct). }
    destruct (basis_lookup_present _ _ has_s) as (source & _ & name_source).
    destruct (basis_lookup_present _ _ has_t) as (join & _ & name_join).
    pose proof (IH inner distinct_Q) as full_inner.
    destruct Q as [q qb].
    destruct full_inner as (x & x_source & x_target & cell_x & _ & _ & _ & _ & rows_x).
    destruct (IH_tail dt shape_rest distinct_rest)
      as (y & y_source & y_target & cell_y & from_y & to_y & name_left & name_right & rows_y).
    set (inj := named_inclusion _ _ inside_rest).
    set (K := lambda_complex D A whole g typed).
    set (X := suspend_table _ K (globe_branch_embed D g A whole (Glob q qb) s t typed inner inside_Q)
      source join x).
    set (Y := map_table (lambda_complex D A rest g shape_rest) K inj y).
    assert (suspended : nu_cell K (S (globe_height (Glob q qb))) X).
    { eapply suspend_globe_branch; eassumption. }
    assert (transported : nu_cell K (globe_height rest) Y).
    { eapply map_table_cell; [apply same_rank_globe_inclusion|exact cell_y]. }
    assert (target_left : Y O false = [join]).
    { unfold Y, map_table. rewrite from_y. cbn [map]. f_equal.
      apply basis_name_injective. now rewrite name_join. }
    destruct (compose_branch_tables K _ _ X Y source join (inj y_target)
      suspended transported eq_refl eq_refl target_left
      ltac:(unfold Y, map_table; now rewrite to_y)) as [composed [first last]].
    exists (compose K O X Y), source, (inj y_target).
    split; [exact composed|]. split; [exact first|]. split; [exact last|].
    split; [exact name_source|]. split; [exact name_right|].
    intros [|i] side.
    + destruct side.
      * rewrite last, map_cons. exact (f_equal (fun a => [a]) name_right).
      * rewrite first, map_cons. exact (f_equal (fun a => [a]) name_source).
    + change (map basis_name (X (S i) side ++ Y (S i) side) =
        globe_rows (Glob q qb) i side ++ globe_rows rest (S i) side).
      rewrite map_app. unfold X, Y, suspend_table, map_table. rewrite !map_map.
      change (map basis_name (x i side) ++ map basis_name (y (S i) side) =
        globe_rows (Glob q qb) i side ++ globe_rows rest (S i) side).
      now rewrite rows_x, rows_y.
Qed.

Theorem globe_height_bounds D g :
  (forall A P, globular D g A P ->
     forall a, In a (globe_vars P) -> (levels (D a) <= levels A + globe_height P)%nat) /\
  (forall A s bs, globulars D g A s bs -> D s = A ->
     forall a, In a (globe_vars (Glob s bs)) ->
       (levels (D a) <= levels A + globe_height (Glob s bs))%nat).
Proof.
  apply (local_globular_mutind D g).
  - intros A s bs ds _ IH. now apply IH.
  - intros A s ds a [<-|[]]. rewrite ds. apply Nat.le_add_r.
  - intros A s Q t bs _ IH dt _ tail ds a member.
    apply local_faces_cons in member as [->|[inside|inside]].
    + rewrite ds. apply Nat.le_add_r.
    + pose proof (IH a inside) as bigger. cbn [levels] in bigger.
      change (levels (D a) <= levels A + Nat.max (S (globe_height Q)) (globe_height (Glob t bs)))%nat.
      pose proof (Nat.le_max_l (S (globe_height Q)) (globe_height (Glob t bs))). lia.
    + pose proof (tail dt a inside) as smaller.
      change (levels (D a) <= levels A + Nat.max (S (globe_height Q)) (globe_height (Glob t bs)))%nat.
      pose proof (Nat.le_max_r (S (globe_height Q)) (globe_height (Glob t bs))). lia.
Qed.

Definition vertex_globe_height V :=
  match V with Edge _ => O | Vertex P _ _ _ => globe_height P end.

Definition vertex_globe_rows V i side :=
  match V with Edge _ => [] | Vertex P _ _ _ => globe_rows P i side end.

(* The ambient vertex list indexes the labels that may occur in each table. *)
Inductive canonical_vertex_tables D :
  forall vertices (typed : Forall (vertex_globular D) vertices),
    vertex_tables (vertex_complexes D vertices typed) -> Prop :=
| canonical_vertex_tables_nil typed :
    canonical_vertex_tables D [] typed vertex_tables_nil
| canonical_vertex_tables_cons V vertices typed n
    (x : nu (vertex_complex D V (Forall_inv typed)) n)
    (tail : vertex_tables (vertex_complexes D vertices (Forall_inv_tail typed))) :
    n = vertex_globe_height V ->
    (forall i side, map (vertex_basis_name D V (Forall_inv typed)) (proj1_sig x i side) =
      vertex_globe_rows V i side) ->
    canonical_vertex_tables D vertices (Forall_inv_tail typed) tail ->
    canonical_vertex_tables D (V :: vertices) typed (vertex_tables_cons _ _ n x tail).

Theorem full_vertex_tables_canonical D vertices (typed : Forall (vertex_globular D) vertices) :
  Forall (fun V => NoDup (vertex_variables V)) vertices ->
  exists tables : vertex_tables (vertex_complexes D vertices typed),
    vertex_tables_degree _ tables = fold_right
      (fun V n => (vertex_globe_height V + n)%nat) O vertices /\
    canonical_vertex_tables D vertices typed tables.
Proof.
  revert typed. induction vertices as [|V vertices IH]; intros typed distinct.
  - exists vertex_tables_nil. split; [reflexivity|constructor].
  - destruct (IH (Forall_inv_tail typed) (Forall_inv_tail distinct)) as (tail & tail_grade & tail_rows).
    pose proof (Forall_inv typed) as shape.
    destruct V as [X|[a bs] g Y Ts]; [contradiction|].
    destruct (proj1 (globular_total_table D g) _ _ shape (Forall_inv typed) (Forall_inv distinct))
      as (x & source & target & valid & _ & _ & _ & _ & rows).
    exists (vertex_tables_cons _ _ _ (exist _ x valid) tail). split.
    + cbn [vertex_tables_degree fold_right vertex_globe_height].
      now rewrite tail_grade.
    + constructor; [reflexivity|exact rows|exact tail_rows].
Qed.

Lemma gap_factor_variables_nodup T g :
  NoDup (tree_vars T) ->
  Forall (fun V => NoDup (vertex_variables V)) (gap_factors T g).
Proof.
  intros distinct. apply Forall_forall. intros V factor.
  apply (vertex_variables_nodup T V distinct).
  apply (Permutation_in V (word_vertices_exact T)).
  apply (gap_vertex_word T g).
  now apply gap_factors_spec in factor.
Qed.

Theorem piece_total_tensor_canonical D T (typed : planar D T) g :
  NoDup (tree_vars T) ->
  exists tables : vertex_tables (vertex_complexes D (gap_factors T g)
    (gap_factors_typed D T g typed)),
    vertex_tables_degree _ tables = fold_right
      (fun V n => (vertex_globe_height V + n)%nat) O (gap_factors T g) /\
    canonical_vertex_tables D (gap_factors T g) (gap_factors_typed D T g typed) tables.
Proof.
  intro distinct. apply full_vertex_tables_canonical.
  now apply gap_factor_variables_nodup.
Qed.

(* Decode the tensor table into ordered lists of vertex declaration names. *)
Fixpoint total_label_rows (vertices : list tree) (i : nat) (side : bool) : list (list nat) :=
  match vertices with
  | [] => match i with O => [[]] | S _ => [] end
  | V :: rest =>
    flat_map (fun j =>
      map (fun '(name, labels) => name :: labels)
        (list_prod (vertex_globe_rows V j side)
          (total_label_rows rest (i - j)%nat (tensor_side j side))))
      (seq 0 (S i))
  end.

Local Lemma map_flat_map_total {A B C} (f : B -> C) (h : A -> list B) xs :
  map f (flat_map h xs) = flat_map (fun x => map f (h x)) xs.
Proof.
  induction xs; cbn [flat_map]; [reflexivity|now rewrite map_app, IHxs].
Qed.

Local Lemma tensor_product_labels D V vertices typed xs ys :
  map (tensor_basis_names D (V :: vertices) typed) (list_prod xs ys) =
  map (fun '(name, labels) => name :: labels)
    (list_prod (map (vertex_basis_name D V (Forall_inv typed)) xs)
      (map (tensor_basis_names D vertices (Forall_inv_tail typed)) ys)).
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  change (map (tensor_basis_names D (V :: vertices) typed)
      (map (fun b => (a,b)) ys ++ list_prod xs ys) =
    map (fun '(name, labels) => name :: labels)
      (map (fun labels => (vertex_basis_name D V (Forall_inv typed) a, labels))
        (map (tensor_basis_names D vertices (Forall_inv_tail typed)) ys) ++
       list_prod (map (vertex_basis_name D V (Forall_inv typed)) xs)
         (map (tensor_basis_names D vertices (Forall_inv_tail typed)) ys))).
  rewrite !map_app. apply f_equal2; [|exact IH].
  rewrite !map_map.
  apply map_ext. reflexivity.
Qed.

Theorem canonical_tensor_label_rows D vertices typed tables :
  canonical_vertex_tables D vertices typed tables ->
  forall i side,
    map (tensor_basis_names D vertices typed)
      (proj1_sig (tensor_vertex_tables (vertex_complexes D vertices typed) tables) i side) =
    total_label_rows vertices i side.
Proof.
  intro canonical. induction canonical as [typed|V vertices typed n x tail height rows _ IH].
  - now intros [|i] side.
  - intros i side. cbn [tensor_vertex_tables proj1_sig total_label_rows]. unfold tensor_table.
    rewrite map_flat_map_total. apply flat_map_ext. intro j.
    rewrite tensor_product_labels, rows, IH. reflexivity.
Qed.
From CaTTExp.Facts Require Import TopDegreeFillers.

Theorem vertex_complex_degree_bound D V (typed : vertex_globular D V) :
  degree_bound (vertex_complex D V typed) (vertex_globe_height V).
Proof.
  intro b. rewrite vertex_basis_degree.
  pose proof (vertex_basis_declared D V typed b) as present.
  destruct V as [X|P g Y Ts]; [contradiction|].
  exact (proj1 (globe_height_bounds D g) _ _ typed _ present).
Qed.

Theorem vertex_complexes_degree_bounds D vs (typed : Forall (vertex_globular D) vs) :
  Forall2 degree_bound (vertex_complexes D vs typed) (map vertex_globe_height vs).
Proof.
  revert typed. induction vs as [|V rest IH]; intro typed; cbn [vertex_complexes map].
  - constructor.
  - constructor; [apply vertex_complex_degree_bound|apply IH].
Qed.

Definition vertices_height vs :=
  fold_right (fun V n => (vertex_globe_height V + n)%nat) O vs.

Theorem vertex_complexes_degree_bound D vs (typed : Forall (vertex_globular D) vs) :
  degree_bound (tensor_product (vertex_complexes D vs typed)) (vertices_height vs).
Proof.
  assert (degree_sum : vertices_height vs =
    fold_right Nat.add O (map vertex_globe_height vs)).
  { clear typed D. unfold vertices_height. induction vs as [|V rest IH]; [reflexivity|].
    cbn [map fold_right]. now rewrite IH. }
  rewrite degree_sum. apply tensor_product_degree_bound, vertex_complexes_degree_bounds.
Qed.
