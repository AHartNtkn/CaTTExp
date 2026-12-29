(* The generic pasting context of reflexivity on a directed multimap ladder. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ReflexivityTemplate ContractionReflexivityTyping
  ContractionIdentity RenamingSyntax.

Local Lemma reflexivity_new_faces Γ Δ g B :
  let D := tyat (Γ ++ cell To g (wk_ty 2 B) (var 1) (var 0) :: wk_ty 1 B :: B :: Δ) in
  let p := length Γ in
  D (S p) = D (S (S p)) /\ D p = cell To g (D (S (S p))) (var (S (S p))) (var (S p)).
Proof.
  cbn zeta. set (p := length Γ).
  replace (S (S p)) with (p + 2) by lia.
  replace (S p) with (p + 1) by lia.
  replace p with (p + 0) at 3 by lia.
  unfold p. rewrite !reflexivity_prefix_lookup.
  change (wk_ty (length Γ) (wk_ty 2 (wk_ty 1 B)) = wk_ty (length Γ) (wk_ty 3 B) /\
    wk_ty (length Γ) (wk_ty 1 (cell To g (wk_ty 2 B) (var 1) (var 0))) =
    cell To g (wk_ty (length Γ) (wk_ty 3 B)) (var (length Γ + 2)) (var (length Γ + 1))).
  rewrite !wk_ty_plus. split; [f_equal; lia|].
  match goal with |- _ = ?rhs =>
    change (cell To g (wk_ty (length Γ + 1) (wk_ty 2 B))
      (var ((length Γ + 1)+1)) (var ((length Γ + 1)+0)) = rhs)
  end.
  rewrite wk_ty_plus. f_equal; try f_equal; lia.
Qed.

Inductive reflexivity_globe (D : look) (g p : nat) : ty -> globe -> Prop :=
| rg_tip A : D p = A -> reflexivity_globe D g p A (Glob p [])
| rg_face A x y P : D x = A -> D y = A ->
    reflexivity_globe D g p (cell To g A (var x) (var y)) P ->
    reflexivity_globe D g p A (Glob x [(P,y)]).

Local Fixpoint extend_globe (p : nat) (P : globe) : globe :=
  match P with
  | Glob x [] => Glob x [(Glob p [],S p)]
  | Glob x ((child,y) :: _) => Glob x [(extend_globe p child,y)]
  end.

Local Lemma reflexivity_globe_is_globular D g p A P :
  reflexivity_globe D g p A P -> globular D g A P.
Proof.
  induction 1 as [A top|A x y P source target child IH].
  - constructor; [exact top|constructor].
  - constructor; [exact source|]. now constructor; [exact IH|exact target|constructor].
Qed.

Local Lemma reflexivity_globe_add_cell D g p A P :
  D (S p) = D (S (S p)) ->
  D p = cell To g (D (S (S p))) (var (S (S p))) (var (S p)) ->
  reflexivity_globe D g (S (S p)) A P ->
  reflexivity_globe D g p A (extend_globe p P).
Proof.
  intros other top. induction 1 as [A bind|A x y P source target child IH].
  - cbn [extend_globe]. constructor; [exact bind|now rewrite other|].
    constructor. now rewrite <- bind.
  - cbn [extend_globe]. now constructor.
Qed.

Local Lemma reflexivity_globe_names_add_cell D g p q A P :
  reflexivity_globe D g q A P ->
  Permutation (globe_vars (extend_globe p P)) (p :: S p :: globe_vars P).
Proof.
  induction 1 as [A top|A x y P source target child IH].
  - change (Permutation [q;p;S p] [p;S p;q]).
    eapply Permutation_trans; [apply perm_swap|apply perm_skip, perm_swap].
  - cbn [extend_globe globe_vars].
    eapply Permutation_trans.
    + apply perm_skip, Permutation_app_tail. exact IH.
    + cbn [app]. eapply Permutation_trans; [apply perm_swap|apply perm_skip, perm_swap].
Qed.

Local Lemma reflexivity_globe_value_at_tip D g p A P :
  reflexivity_globe D g p A P -> all_to A ->
  all_to (D p) /\ base_of (view (D p)) = base_of (view A).
Proof.
  induction 1 as [A top|A x y P source target child IH].
  - now rewrite top.
  - intros directed. exact (IH (conj eq_refl directed)).
Qed.

Local Lemma reflexivity_ladder_star Γ B n i :
  0 < i -> i <= S n ->
  tyat (Γ ++ B :: repeat star (S n)) (length Γ + i) = star.
Proof.
  intros positive bound. rewrite reflexivity_prefix_lookup.
  destruct i as [|i]; [lia|]. unfold tyat.
  change (wk_ty (length Γ) (match nth_error (repeat star (S n)) i with
    | Some A => wk_ty (S (S i)) A | None => star end) = star).
  now rewrite nth_error_repeat by lia.
Qed.

Local Lemma edges_names Xs : flat_map tree_vars (map Edge Xs) = Xs.
Proof. induction Xs; cbn [map tree_vars flat_map app]; congruence. Qed.

Local Lemma reflexivity_directed_ladder H Γ :
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  let C := reflexivity_context H in
  let D := tyat (Γ ++ C) in
  let p := length Γ in
  exists G Xs Y,
    reflexivity_globe D (gap_of H) p (maps (map var Xs) (var Y)) G /\
    D Y = star /\ Forall (fun x => D x = star) Xs /\ gap_of H <= length Xs /\
    Permutation (Y :: globe_vars G ++ Xs) (seq p (length C)).
Proof.
  revert Γ. destruct H as [base g fs].
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|contradiction].
    intros Γ _ gap. cbn [inputs base_of gap_of] in gap.
    destruct (ContractionReflexivityTyping.reflexivity_shape_map_base Xs Z g) as (context & type & _).
    cbn zeta. unfold reflexivity_context. rewrite context, type. cbn [gap_of].
    set (n := length Xs). set (p := length Γ).
    set (B := ContractionReflexivityTyping.reflexivity_map_indices n 0).
    exists (Glob p []), (rev (seq (S (S p)) n)), (S p).
    split.
    + constructor.
      pose proof (reflexivity_prefix_lookup Γ (B :: repeat star (S n)) 0) as lookup.
      rewrite Nat.add_0_r in lookup. fold p in lookup. rewrite lookup.
      change (wk_ty (length Γ) (wk_ty 1 B) = maps (map var (rev (seq (S (S p)) n))) (var (S p))).
      rewrite wk_ty_plus. fold p. replace (p + 1) with (S p) by lia.
      unfold B. rewrite ContractionReflexivityTyping.reflexivity_map_indices_weaken, Nat.add_0_r. reflexivity.
    + split.
      * replace (S p) with (p+1) by lia. apply reflexivity_ladder_star; lia.
      * split.
        -- apply Forall_forall. intros x inside. apply in_rev, in_seq in inside.
           replace x with (p + (x-p)) by lia. apply reflexivity_ladder_star; lia.
        -- split; [now rewrite length_rev, length_seq|].
           rewrite length_cons, repeat_length. cbn [globe_vars app seq].
           eapply Permutation_trans; [apply perm_swap|].
           apply perm_skip, perm_skip, Permutation_sym, Permutation_rev.
  - intros Γ directed gap.
    change (all_to (ty_of (with_face (Hom base g fs) k t u))) in directed.
    rewrite reflexivity_type_add_face in directed. destruct directed as [-> directed].
    change (g <= length (inputs (Hom base g fs))) in gap.
    cbn zeta.
    change (reflexivity_context (Hom base g (fs ++ [(To,t,u)])))
      with (reflexivity_context (with_face (Hom base g fs) To t u)).
    rewrite reflexivity_context_add_face.
    set (H := Hom base g fs) in *.
    set (C := reflexivity_context H).
    set (B := reflexivity_shape_type H).
    change (gap_of H <= length (inputs H)) in gap.
    set (head := [cell To (gap_of H) (wk_ty 2 B) (var 1) (var 0); wk_ty 1 B]).
    change (let D := tyat (Γ ++ head ++ C) in
      exists G Xs Y,
      reflexivity_globe D (gap_of H) (length Γ) (maps (map var Xs) (var Y)) G /\
      D Y = star /\ Forall (fun x => D x = star) Xs /\ gap_of H <= length Xs /\
      Permutation (Y :: globe_vars G ++ Xs) (seq (length Γ) (length (head ++ C)))).
    destruct (IH (Γ ++ head) directed gap) as (G & Xs & Y & globe & out & ins & arity & names).
    clear IH. rewrite <- app_assoc in globe, out, ins. fold C in globe, out, ins, names.
    replace (length (Γ ++ head)) with (S (S (length Γ))) in globe, names
      by (rewrite length_app; unfold head; cbn [length]; lia).
    cbn zeta. exists (extend_globe (length Γ) G), Xs, Y.
    split.
    + destruct (reflexivity_new_faces Γ (reflexivity_shape_context H) (gap_of H) B) as (other & top).
      eapply reflexivity_globe_add_cell; eassumption.
    + split; [exact out|]. split; [exact ins|]. split; [exact arity|].
      assert (raised := reflexivity_globe_names_add_cell _ _ (length Γ) _ _ _ globe).
      eapply Permutation_trans.
      * apply perm_skip, Permutation_app_tail. exact raised.
      * cbn [app]. eapply Permutation_trans; [apply perm_swap|]. apply perm_skip.
        eapply Permutation_trans; [apply perm_swap|]. apply perm_skip. exact names.
Qed.

Lemma reflexivity_directed_template H Γ :
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  let C := reflexivity_context H in
  let D := tyat (Γ ++ C) in
  let names := seq (length Γ) (length C) in
  pasting D names /\ exists z, value_of D names (var (length Γ)) z.
Proof.
  intros directed gap. cbn zeta.
  destruct (reflexivity_directed_ladder H Γ directed gap)
    as (G & Xs & Y & globe & out & ins & arity & names).
  set (C := reflexivity_context H) in *.
  set (D := tyat (Γ ++ C)) in *.
  set (p := length Γ) in *.
  split.
  - exists (Vertex G (gap_of H) Y (map Edge Xs)). split.
    + constructor.
      * exact out.
      * now rewrite length_map.
      * rewrite map_map. now apply reflexivity_globe_is_globular in globe.
      * apply Forall_map. eapply Forall_impl; [|exact ins]. intros x found. now constructor.
    + cbn [tree_vars]. now rewrite edges_names.
  - destruct (reflexivity_globe_value_at_tip _ _ _ _ _ globe I) as (top & base).
    exists [GN p (map GE Xs)]. apply value_var with (Y := Y).
    + apply in_seq. unfold C, reflexivity_context. cbn [length]. lia.
    + apply Forall_forall. intros x inside. eapply Permutation_in; [exact names|].
      right. apply in_or_app. now right.
    + eapply Permutation_in; [exact names|]. now left.
    + exact base.
    + exact top.
Qed.

Local Lemma reflexivity_generic_map_free n o :
  operation_free_ty (reflexivity_map_indices n o).
Proof.
  unfold reflexivity_map_indices. constructor.
  - apply Forall_map, Forall_forall. intros; constructor.
  - constructor.
Qed.

Local Lemma reflexivity_shape_free H :
  Forall operation_free_ty (reflexivity_shape_context H) /\
  forall n, operation_free_ty (wk_ty n (reflexivity_shape_type H)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|split; [constructor|intros; constructor]].
    destruct (reflexivity_shape_map_base Xs Z g) as (context & type & _).
    rewrite context, type. split.
    + apply Forall_forall. intros A present. apply repeat_spec in present as ->. constructor.
    + intros n. rewrite reflexivity_map_indices_weaken. apply reflexivity_generic_map_free.
  - change (Forall operation_free_ty (reflexivity_shape_context (with_face (Hom base g fs) k t u)) /\
      forall n, operation_free_ty (wk_ty n (reflexivity_shape_type (with_face (Hom base g fs) k t u)))).
    rewrite reflexivity_shape_context_add_face, reflexivity_shape_type_add_face.
    destruct IH as (context & carrier). split.
    + constructor; [apply carrier|]. constructor; [|exact context].
      pose proof (carrier 0) as free. unfold wk_ty in free. now rewrite ren_ty_id in free.
    + intros n. cbn [wk_ty ren_ty tr_ty tr_tm]. constructor; try constructor.
      change (operation_free_ty (wk_ty n (wk_ty 2 (reflexivity_shape_type (Hom base g fs))))).
      rewrite wk_ty_plus. apply carrier.
Qed.

Lemma reflexivity_template_operation_free H :
  Forall operation_free_ty (reflexivity_context H) /\ operation_free_ty (reflexivity_result H).
Proof.
  destruct (reflexivity_shape_free H) as (context & carrier).
  unfold reflexivity_context, reflexivity_result. split.
  - constructor; [|exact context].
    pose proof (carrier 0) as free. unfold wk_ty in free. now rewrite ren_ty_id in free.
  - constructor; [apply carrier|constructor|constructor].
Qed.

Local Lemma reflexivity_directed_context_no_eq H :
  all_to (ty_of H) ->
  Forall (fun A => ~ is_eq A) (reflexivity_shape_context H) /\
  forall n, ~ is_eq (wk_ty n (reflexivity_shape_type H)).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|contradiction].
    destruct (reflexivity_shape_map_base Xs Z g) as (context & type & _).
    rewrite context, type. intros _. split.
    + apply Forall_forall. intros A present. apply repeat_spec in present as ->. cbn [is_eq]. tauto.
    + intros n. rewrite reflexivity_map_indices_weaken. cbn [reflexivity_map_indices is_eq]. tauto.
  - match goal with |- _ -> ?rhs =>
      change (all_to (ty_of (with_face (Hom base g fs) k t u)) -> rhs)
    end.
    rewrite reflexivity_type_add_face. intros [-> directed].
    change (Forall (fun A => ~ is_eq A) (reflexivity_shape_context (with_face (Hom base g fs) To t u)) /\
      forall n, ~ is_eq (wk_ty n (reflexivity_shape_type (with_face (Hom base g fs) To t u)))).
    rewrite reflexivity_shape_context_add_face, reflexivity_shape_type_add_face.
    destruct (IH directed) as (context & carrier). split.
    + constructor; [apply carrier|]. constructor; [|exact context].
      pose proof (carrier 0) as not_equal. unfold wk_ty in not_equal.
      now rewrite ren_ty_id in not_equal.
    + cbn [wk_ty ren_ty tr_ty is_eq]. tauto.
Qed.

Local Lemma reflexivity_directed_context_declarations H :
  all_to (ty_of H) -> Forall (fun A => ~ is_eq A) (reflexivity_context H).
Proof.
  intros directed. destruct (reflexivity_directed_context_no_eq H directed) as (context & carrier).
  constructor; [|exact context].
  pose proof (carrier 0) as not_equal. unfold wk_ty in not_equal.
  now rewrite ren_ty_id in not_equal.
Qed.

Lemma reflexivity_directed_lookup_no_eq H P x :
  all_to (ty_of H) -> In x (seq (length P) (length (reflexivity_context H))) ->
  ~ is_eq (tyat (P ++ reflexivity_context H) x).
Proof.
  intros directed inside. apply in_seq in inside.
  set (C := reflexivity_context H) in *.
  set (i := x - length P).
  assert (in_tail : In i (seq 0 (length C))) by (apply in_seq; unfold i; lia).
  replace x with (length P + i) by (unfold i; lia).
  rewrite reflexivity_prefix_lookup.
  pose proof (ContractionIdentity.initial_no_eq C (reflexivity_directed_context_declarations H directed) i in_tail)
    as not_equal.
  destruct (tyat C i) as [|Xs Z|[|] g B u v]; cbn [wk_ty ren_ty tr_ty is_eq] in *; tauto.
Qed.

Lemma reflexivity_view_gap_bound Σ Γ k g B u v :
  derivable Σ (j_ty Γ (cell k g B u v)) ->
  g <= length (inputs (view B)).
Proof.
  revert k g u v. induction B as [|Xs Z|k' g' B IH t r]; intros k g u v formed;
    destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ formed)
      as (base & _ & _ & [_ gap]).
  - destruct gap as [_ ->]; reflexivity.
  - exact gap.
  - change (g = g') in gap. subst g. exact (IH k' g' t r base).
Qed.
