(* The single coherence used by (arrow) to move a directed cell between
   multimaps along its two displayed boundary equalities. *)
From CaTTExp.Kernel Require Import VariableNames.
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping
  ArrowMapShape ContractionTrace GeneratorChecks NamedScope NullaryWhiskCoherence Presupposition ReflexivityTemplate RenamingSyntax
  Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Definition move_context n g :=
  let B := reflexivity_map_indices n in
  [cell To g (B 6) (var 5) (var 2);
   cell Eq n (B 5) (var 1) (var 0);
   B 4; B 3;
   cell Eq n (B 2) (var 1) (var 0);
   B 1; B 0] ++ repeat star (S n).

Local Definition move_result n g :=
  cell To g (reflexivity_map_indices n 7) (var 5) (var 2).

Local Lemma move_template Xs Z g h a b a' b' m k l :
  let H := Hom (Some (Xs,Z)) h [] in
  let G := set_gap g (generic 0 H) in let L := set_gap (length Xs) G in let o := shape_size H in
  gencoh (generic_ctx 0 H ++ [ty_of G; ty_of G; eq_ L (var o) (var (o+1));
    ty_of G; ty_of G; eq_ L (var (o+3)) (var (o+4)); to_ G (var o) (var (o+3))])
    (to_ G (var (o+1)) (var (o+4))) (shape_args H ++ [a;a';k;b;b';l;m]) =
  coh (move_context (length Xs) g) (move_result (length Xs) g)
    ([m;l;b';b;k;a';a] ++ rev (shape_args H)).
Proof.
  cbn zeta. set (H := Hom (Some (Xs,Z)) h []).
  set (G := set_gap g (generic 0 H)).
  set (L := set_gap (length Xs) G).
  set (o := shape_size H).
  assert (Lgap : gap_of L = length Xs) by reflexivity.
  assert (Ggap : gap_of G = g) by reflexivity.
  assert (Ltype : ty_of L = ty_of (generic 0 H)) by reflexivity.
  assert (Gtype : ty_of G = ty_of (generic 0 H)) by reflexivity.
  assert (base : lower_ty o (ty_of (generic 0 H)) = reflexivity_map_indices (length Xs) 0).
  { exact (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z h))). }
  assert (lower_base : forall j,
    lower_ty (o+j) (ty_of (generic 0 H)) = reflexivity_map_indices (length Xs) j).
  { intros j. rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
    now rewrite base, reflexivity_map_indices_weaken, Nat.add_0_r. }
  unfold gencoh, eq_, to_. rewrite Ltype, Gtype, Lgap, Ggap.
  rewrite tel_ctx_app, length_app, generic_ctx_length, rev_app_distr. fold o.
  cbn [rev app length tel_ctx_from].
  assert (stars : tel_ctx (generic_ctx 0 H) = repeat star (S (length Xs))).
  { exact (Logic.proj1 (reflexivity_shape_map_base Xs Z h)). }
  rewrite stars.
  unfold move_context, move_result.
  cbn [lower_ty ren_ty tr_ty tr_tm] in *.
  match goal with |- _ = ?rhs =>
  change (coh
    (cell To g (lower_ty (S (S (S (S (S (S o)))))) (ty_of (generic 0 H))) (var (S (S (S (S (S (S o)))))-1-o)) (var (S (S (S (S (S (S o)))))-1-(o+3))) ::
     cell Eq (length Xs) (lower_ty (S (S (S (S (S o))))) (ty_of (generic 0 H))) (var (S (S (S (S (S o))))-1-(o+3))) (var (S (S (S (S (S o))))-1-(o+4))) ::
     lower_ty (S (S (S (S o)))) (ty_of (generic 0 H)) ::
     lower_ty (S (S (S o))) (ty_of (generic 0 H)) ::
     cell Eq (length Xs) (lower_ty (S (S o)) (ty_of (generic 0 H))) (var (S (S o)-1-o)) (var (S (S o)-1-(o+1))) ::
     lower_ty (S o) (ty_of (generic 0 H)) ::
     lower_ty o (ty_of (generic 0 H)) :: repeat star (S (length Xs)))
    (cell To g (lower_ty (o+7) (ty_of (generic 0 H))) (var (o+7-1-(o+1))) (var (o+7-1-(o+4))))
    (m :: l :: b' :: b :: k :: a' :: a :: rev (shape_args H)) = rhs) end.
  replace (S (S (S (S (S (S o)))))) with (o+6) by lia.
  replace (S (S (S (S (S o))))) with (o+5) by lia.
  replace (S (S (S (S o)))) with (o+4) by lia.
  replace (S (S (S o))) with (o+3) by lia.
  replace (S (S o)) with (o+2) by lia.
  replace (S o) with (o+1) by lia.
  rewrite !lower_base, base.
  cbn [app].
  repeat (f_equal; try lia).
Qed.

Local Lemma move_binding Σ Γ n i o :
  derivable Σ (j_ctx Γ) ->
  nth_error Γ i = Some (reflexivity_map_indices n o) ->
  derivable Σ (j_tm Γ (var i) (reflexivity_map_indices n (S i + o))).
Proof.
  intros ctx at_i. rewrite <- reflexivity_map_indices_weaken. now apply variable_derivable.
Qed.

Local Lemma move_map_formation Σ n P :
  derivable Σ (j_ctx (P ++ repeat star (S n))) ->
  derivable Σ (j_ty (P ++ repeat star (S n)) (reflexivity_map_indices n (length P))).
Proof.
  intros ctx. set (o := length P).
  assert (objects : forall i, o <= i <= o+n -> nth_error (P ++ repeat star (S n)) i = Some star).
  { intros i bound. rewrite nth_error_app2 by lia. apply nth_error_repeat. lia. }
  unfold reflexivity_map_indices.
  eapply derive; [apply r_maps|]. constructor; [exact ctx|].
  apply Forall_map. constructor.
  - apply (variable_derivable Σ _ _ star); [exact ctx|apply objects; lia].
  - apply Forall_map, Forall_forall. intros i inside. apply in_rev, in_seq in inside.
    apply (variable_derivable Σ _ _ star); [exact ctx|apply objects; lia].
Qed.

Local Lemma move_map_gap n o k g :
  g <= n -> side_holds (s_gap k g (reflexivity_map_indices n o)).
Proof.
  intros bound. unfold reflexivity_map_indices. cbn [side_holds directed].
  rewrite length_map, length_rev, length_seq. auto.
Qed.

Local Lemma move_context_formed Σ n g :
  g <= n -> derivable Σ (j_ctx (move_context n g)).
Proof.
  intros bound. unfold move_context.
  assert (stars : derivable Σ (j_ctx (repeat star (S n)))).
  { induction (S n); [eapply derive; [apply r_empty|constructor]|].
    apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor]. }
  cbn [app].
  repeat match goal with
  | |- derivable _ (j_ctx (reflexivity_map_indices _ _ :: _)) =>
    apply reflexivity_context_extend
  | |- derivable _ (j_ty ?D (reflexivity_map_indices ?d ?o)) =>
    let P := constr:(firstn o D) in
    change (derivable Σ (j_ty (P ++ repeat star (S d)) (reflexivity_map_indices d (length P))));
    apply move_map_formation; cbn [firstn app]
  | |- derivable _ (j_ctx (repeat star _)) => exact stars
  | |- derivable _ (j_ctx (cell _ _ _ _ _ :: _)) =>
    apply reflexivity_context_extend; apply reflexivity_cell_formation;
    [| | |apply move_map_gap; lia]
  | |- derivable _ (j_tm ?D (var ?i) (reflexivity_map_indices ?d ?o)) =>
    let offset := eval compute in (o - S i) in
    apply (move_binding Σ D d i offset); [|reflexivity]
  end.
Qed.

Local Lemma move_result_formed Σ n g :
  g <= n -> derivable Σ (j_ty (move_context n g) (move_result n g)).
Proof.
  intros bound. unfold move_result.
  pose proof (move_context_formed Σ n g bound) as context.
  apply reflexivity_cell_formation.
  - change (derivable Σ (j_ty (firstn 7 (move_context n g) ++ repeat star (S n))
      (reflexivity_map_indices n (length (firstn 7 (move_context n g)))))).
    now apply move_map_formation.
  - apply (move_binding Σ _ n 5 1); [exact context|reflexivity].
  - apply (move_binding Σ _ n 2 4); [exact context|reflexivity].
  - now apply move_map_gap.
Qed.

(* The two equality entries are independent. Remove b' and then a', keeping
   the declaration for m at its original name. *)
Local Definition move_initial n g := State var (seq 0 (length (move_context n g))).
Local Definition move_update_b n := contraction_update 1 2 n (reflexivity_map_indices n 7) (var 3).
Local Definition move_update_a n := contraction_update 4 5 n (reflexivity_map_indices n 7) (var 6).
Local Definition move_middle n g :=
  State (fun i => sub (move_update_b n) (kappa (move_initial n g) i))
    (without 1 2 (rest (move_initial n g))).
Local Definition move_final n g :=
  State (fun i => sub (move_update_a n) (kappa (move_middle n g) i))
    (without 4 5 (rest (move_middle n g))).

Local Lemma move_lookup n g :
  let D := move_context n g in let B := reflexivity_map_indices n 7 in
  tyat D 0 = cell To g B (var 6) (var 3) /\
  tyat D 1 = cell Eq n B (var 3) (var 2) /\
  tyat D 2 = B /\ tyat D 3 = B /\
  tyat D 4 = cell Eq n B (var 6) (var 5) /\
  tyat D 5 = B /\ tyat D 6 = B.
Proof.
  cbn zeta. unfold move_context.
  cbn [app tyat nth_error].
  repeat split; first [rewrite reflexivity_map_indices_weaken; reflexivity |
    match goal with |- wk_ty ?i (cell ?k ?g ?B (var ?x) (var ?y)) = ?rhs =>
      change (cell k g (wk_ty i B) (var (i+x)) (var (i+y)) = rhs);
      now rewrite reflexivity_map_indices_weaken
    end].
Qed.

Local Lemma move_object_lookup n g i :
  7 <= i -> tyat (move_context n g) i = star.
Proof.
  intros object. unfold move_context, tyat. rewrite nth_error_app2 by now cbn [length].
  destruct (nth_error (repeat star (S n)) (i - length _)) as [A|] eqn:found; [|reflexivity].
  apply nth_error_In, repeat_spec in found. now subst A.
Qed.

Local Lemma move_identify_b n i :
  i <> 1 -> i <> 2 -> move_update_b n i = var i.
Proof.
  intros not_eq not_target. unfold move_update_b, contraction_update.
  now apply Nat.eqb_neq in not_eq; apply Nat.eqb_neq in not_target; rewrite not_eq, not_target.
Qed.

Local Lemma move_identify_a n i :
  i <> 4 -> i <> 5 -> move_update_a n i = var i.
Proof.
  intros not_eq not_target. unfold move_update_a, contraction_update.
  now apply Nat.eqb_neq in not_eq; apply Nat.eqb_neq in not_target; rewrite not_eq, not_target.
Qed.

Local Lemma move_substitute_map n f :
  (forall i, 7 <= i -> f i = var i) ->
  sub_ty f (reflexivity_map_indices n 7) = reflexivity_map_indices n 7.
Proof.
  intros fixed. unfold reflexivity_map_indices. cbn [sub_ty tr_ty tr_tm].
  rewrite map_map, fixed by lia. f_equal. apply map_ext_in.
  intros i inside. apply in_rev, in_seq in inside. apply fixed. lia.
Qed.

Local Lemma move_lookup_priority n g st i :
  contraction_dimension (now (move_context n g) st i) <= 2.
Proof.
  unfold now. rewrite contraction_dimension_substitution.
  destruct (move_lookup n g) as (m & l & b' & b & k & a' & a).
  destruct i as [|[|[|[|[|[|[|i]]]]]]].
  all: try rewrite m; try rewrite l; try rewrite b'; try rewrite b;
    try rewrite k; try rewrite a'; try rewrite a.
  all: try rewrite move_object_lookup by lia.
  all: cbn [reflexivity_map_indices contraction_dimension]; lia.
Qed.

Local Lemma move_names n g :
  rest (move_initial n g) = [0;1;2;3;4;5;6] ++ seq 7 (S n) /\
  rest (move_middle n g) = [0;3;4;5;6] ++ seq 7 (S n) /\
  rest (move_final n g) = [0;3;6] ++ seq 7 (S n).
Proof.
  assert (unchanged : forall x y, x < 7 -> y < 7 -> without x y (seq 7 (S n)) = seq 7 (S n)).
  { intros x y xsmall ysmall. unfold without.
    remember (seq 7 (S n)) as names.
    assert (bound : Forall (fun i => 7 <= i) names).
    { subst names. apply Forall_forall. intros i inside. now apply in_seq in inside. }
    clear Heqnames.
    induction bound as [|i names bound _ IH]; [reflexivity|].
    cbn [filter]. assert (first : (i =? x) = false) by (apply Nat.eqb_neq; lia).
    assert (second : (i =? y) = false) by (apply Nat.eqb_neq; lia).
    now rewrite first, second, IH. }
  assert (initial : rest (move_initial n g) = [0;1;2;3;4;5;6] ++ seq 7 (S n)).
  { unfold move_initial, move_context. rewrite length_app, repeat_length. reflexivity. }
  assert (middle : rest (move_middle n g) = [0;3;4;5;6] ++ seq 7 (S n)).
  { unfold move_middle. cbn [rest]. rewrite initial.
    unfold without at 1. rewrite filter_app. change (without 1 2 (seq 7 (S n))) with
      (filter (fun x => negb ((x =? 1) || (x =? 2))) (seq 7 (S n))).
    fold (without 1 2 (seq 7 (S n))). now rewrite unchanged by lia. }
  split; [exact initial|]. split; [exact middle|].
  unfold move_final. cbn [rest]. rewrite middle. unfold without at 1.
  rewrite filter_app. fold (without 4 5 (seq 7 (S n))). now rewrite unchanged by lia.
Qed.

Local Lemma move_steps n g :
  steps (move_context n g) (move_initial n g) (move_final n g).
Proof.
  destruct (move_lookup n g) as (_ & l & _ & _ & k & _).
  destruct (move_names n g) as (initial & middle & _).
  eapply steps_one with (st' := move_middle n g); [|eapply steps_one; [|constructor]].
  - unfold move_middle, move_update_b, contraction_update.
    apply (step_at _ _ 1 2 (var 3) n (reflexivity_map_indices n 7) (var 3) (var 2)).
    + rewrite initial. now right; left.
    + rewrite initial. now right; right; left.
    + unfold now. change (sub_ty var (tyat (move_context n g) 1) = cell Eq n (reflexivity_map_indices n 7) (var 3) (var 2)).
      now rewrite (sub_ty_identity _ var (fun _ => eq_refl)), l.
    + now left.
    + exists (var 2). reflexivity.
    + intros i _ _. unfold now at 2. rewrite l, contraction_dimension_substitution.
      apply move_lookup_priority.
    + intros i same. injection same as <-. lia.
  - unfold move_final, move_update_a, contraction_update.
    apply (step_at _ _ 4 5 (var 6) n (reflexivity_map_indices n 7) (var 6) (var 5)).
    + rewrite middle. now right; right; left.
    + rewrite middle. now right; right; right; left.
    + unfold now. rewrite k. cbn [sub_ty tr_ty tr_tm].
      change (cell Eq n (sub_ty (move_update_b n) (reflexivity_map_indices n 7))
        (move_update_b n 6) (move_update_b n 5) = cell Eq n (reflexivity_map_indices n 7) (var 6) (var 5)).
      rewrite move_substitute_map by (intros; apply move_identify_b; lia).
      now rewrite !move_identify_b by lia.
    + now left.
    + exists (var 5). reflexivity.
    + intros i _ _. unfold now at 2. rewrite k, contraction_dimension_substitution.
      apply move_lookup_priority.
    + intros i same. injection same as <-. lia.
Qed.

Local Lemma move_final_fixed n g i :
  i <> 1 -> i <> 2 -> i <> 4 -> i <> 5 -> kappa (move_final n g) i = var i.
Proof.
  intros one two four five. change (sub (move_update_a n) (move_update_b n i) = var i).
  rewrite move_identify_b by assumption.
  change (move_update_a n i = var i). now apply move_identify_a.
Qed.

Local Lemma move_final_lookup n g :
  let D := now (move_context n g) (move_final n g) in
  let B := reflexivity_map_indices n 7 in
  D 0 = cell To g B (var 6) (var 3) /\ D 3 = B /\ D 6 = B /\
  (forall i, 7 <= i -> D i = star).
Proof.
  cbn zeta. unfold now.
  destruct (move_lookup n g) as (m & _ & _ & b & _ & _ & a).
  rewrite m, b, a. cbn [sub_ty tr_ty tr_tm].
  repeat split.
  - change (cell To g (sub_ty (kappa (move_final n g)) (reflexivity_map_indices n 7))
      (kappa (move_final n g) 6) (kappa (move_final n g) 3) = cell To g (reflexivity_map_indices n 7) (var 6) (var 3)).
    rewrite move_substitute_map by (intros; apply move_final_fixed; lia).
    now rewrite !move_final_fixed by lia.
  - apply move_substitute_map. intros i bound. apply move_final_fixed; lia.
  - apply move_substitute_map. intros i bound. apply move_final_fixed; lia.
  - intros i object. now rewrite move_object_lookup.
Qed.

Section MoveCoherence.
Context (n g : nat).
Let C := move_context n g.
Let st := move_final n g.
Let D := now C st.
Let names := rest st.
Let sources := rev (seq 8 n).
Let B := reflexivity_map_indices n 7.
Let node i := GN i (map GE sources).

Local Lemma move_source_bound i : In i sources -> 8 <= i < 8+n.
Proof. unfold sources. now rewrite <- in_rev, in_seq. Qed.

Local Lemma move_names_final : names = [0;3;6] ++ seq 7 (S n).
Proof. exact (Logic.proj2 (Logic.proj2 (move_names n g))). Qed.

Local Lemma move_input i : In i sources -> In i names /\ D i = star.
Proof.
  intros inside. apply move_source_bound in inside. split.
  - rewrite move_names_final. apply in_or_app. right. apply in_seq. lia.
  - exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (move_final_lookup n g))) i ltac:(lia)).
Qed.

Local Lemma move_output : In 7 names /\ D 7 = star.
Proof.
  split.
  - rewrite move_names_final. apply in_or_app. right. apply in_seq. lia.
  - exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (move_final_lookup n g))) 7 (le_n 7)).
Qed.

Local Lemma move_planar : g <= n -> pasting D names.
Proof.
  intros bound.
  destruct (move_final_lookup n g) as (top & target & source & objects).
  change (D 0 = cell To g B (var 6) (var 3)) in top.
  change (D 3 = B) in target. change (D 6 = B) in source.
  exists (Vertex (Glob 6 [(Glob 0 [],3)]) g 7 (map Edge sources)).
  split.
  - constructor.
    + exact (Logic.proj2 move_output).
    + unfold sources. now rewrite length_map, length_rev, length_seq.
    + change (globular D g (maps (map (fun T => var (root T)) (map Edge sources)) (var 7)) (Glob 6 [(Glob 0 [],3)])).
      rewrite map_map. change (globular D g B (Glob 6 [(Glob 0 [],3)])).
      constructor; [exact source|]. constructor; [|exact target|constructor].
      constructor; [exact top|constructor].
    + apply Forall_map, Forall_forall. intros i inside.
      constructor. exact (Logic.proj2 (move_input i inside)).
  - cbn [tree_vars globe_vars]. rewrite move_names_final.
    assert (edges : flat_map tree_vars (map Edge sources) = sources).
    { unfold sources. generalize (rev (seq 8 n)). induction l; cbn [map flat_map tree_vars app]; congruence. }
    rewrite edges.
    change (Permutation ([7;6;0;3] ++ sources) ([0;3;6;7] ++ seq 8 n)).
    apply Permutation_app.
    + apply (Permutation_cons_app [0;3;6] []); cbn [app].
      apply (Permutation_cons_app [0;3] []); cbn [app]. apply Permutation_refl.
    + unfold sources. symmetry. apply Permutation_rev.
Qed.

Local Lemma move_base i Xs Y :
  In i names -> base_of (view (D i)) = Some (map var Xs, var Y) ->
  (i = 0 \/ i = 3 \/ i = 6) /\ Xs = sources /\ Y = 7.
Proof.
  intros inside base. destruct (move_final_lookup n g) as (top & target & source & objects).
  fold C st D B in top, target, source, objects.
  rewrite move_names_final, in_app_iff in inside. cbn [In] in inside.
  destruct inside as [[<-|[<-|[<-|[]]]]|inside].
  - rewrite top in base. cbn [view base_of] in base.
    change (Some (map var sources, var 7) = Some (map var Xs, var Y)) in base.
    injection base as same <-. split; [now left|]. split; [|reflexivity].
    apply (f_equal VariableNames.names) in same. rewrite !names_vars in same. congruence.
  - rewrite target in base. change (Some (map var sources, var 7) = Some (map var Xs, var Y)) in base.
    injection base as same <-. split; [now right; left|]. split; [|reflexivity].
    apply (f_equal VariableNames.names) in same. rewrite !names_vars in same. congruence.
  - rewrite source in base. change (Some (map var sources, var 7) = Some (map var Xs, var Y)) in base.
    injection base as same <-. split; [now right; right|]. split; [|reflexivity].
    apply (f_equal VariableNames.names) in same. rewrite !names_vars in same. congruence.
  - apply in_seq in inside. rewrite objects in base by lia. discriminate.
Qed.

Local Lemma move_input_pieces :
  pieces D names (map GE sources) sources sources.
Proof.
  apply NullaryWhiskCoherence.edge_forest_exists.
  apply Forall_forall. exact move_input.
Qed.

Local Lemma move_input_pieces_only roots Gs leaves :
  Forall (fun i => 8 <= i) roots -> pieces D names Gs leaves roots ->
  Gs = map GE roots /\ leaves = roots.
Proof.
  intros bound built. induction built as [|G Gs ins ins' i roots typed rest IH]; [auto|].
  inversion bound as [|? ? ibound tail]; subst. destruct (IH tail) as [-> ->].
  inversion typed as [|c Xs Y children child_leaves inside output base directed pieces_typed]; subst; [auto|].
  destruct (move_base _ _ _ inside base) as (_ & _ & absurd). lia.
Qed.

Local Lemma move_edge_degrees Xs :
  sum (degree D) (map GE Xs) = 0.
Proof. induction Xs; cbn [sum map degree fold_right] in *; auto. Qed.

Local Lemma move_chain_generator :
  g <= n -> piece D names (node 0) sources 7 /\ degree D (node 0) = 1 /\ stands D g 0 (node 0).
Proof.
  intros bound.
  destruct (move_final_lookup n g) as (top & _).
  fold C st D B in top.
  assert (inside : In 0 names) by (rewrite move_names_final; now left).
  split.
  - unfold node. eapply piece_vertex with (Xs := sources).
    + exact inside.
    + exact (Logic.proj1 move_output).
    + now rewrite top.
    + rewrite top. cbn [B reflexivity_map_indices all_to]. auto.
    + exact move_input_pieces.
  - split.
    + change (levels (D 0) + sum (degree D) (map GE sources) = 1).
      now rewrite top, move_edge_degrees.
    + unfold node. cbn [stands]. rewrite top. cbn [view gap_of].
      split; [right|].
      * clear top. enough (sum leaves (firstn g (map GE sources)) = g) as -> by reflexivity.
        rewrite firstn_map.
        assert (leaves_count : forall Xs, sum leaves (map GE Xs) = length Xs).
        { intros Xs. rewrite (NullaryWhiskCoherence.sum_map_edges leaves 1 Xs) by reflexivity. lia. }
        unfold sources. rewrite leaves_count, length_firstn, length_rev, length_seq. apply Nat.min_l.
        exact bound.
      * lazymatch goal with |- ?walk 0 _ => set (go := walk) end.
        assert (edges : forall Xs offset, go offset (map GE Xs)).
        { induction Xs as [|i Xs IH]; intros offset; [reflexivity|].
          change (True /\ go (offset+1) (map GE Xs)). auto. }
        apply edges.
Qed.

Local Lemma move_only_generator G :
  piece D names G sources 7 -> degree D G = 1 -> G = node 0.
Proof.
  intros typed positive.
  inversion typed as [ignored inside0 typed0|c Xs Y Gs ins inside output based directed children]; subst; [discriminate|].
  destruct (move_base _ _ _ inside based) as (is_map & -> & _).
  assert (bounds : Forall (fun i => 8 <= i) sources).
  { apply Forall_forall. intros i here. apply move_source_bound in here. lia. }
  destruct (move_input_pieces_only _ _ _ bounds children) as [-> _].
  change (levels (D c) + sum (degree D) (map GE sources) = 1) in positive.
  rewrite move_edge_degrees in positive.
  destruct (move_final_lookup n g) as (_ & target & source & _).
  fold C st D B in target, source.
  destruct is_map as [-> | [-> | ->]]; [reflexivity|rewrite target in positive|rewrite source in positive];
    discriminate.
Qed.

Local Lemma move_boundary :
  boundary D (node 0) = [(false, node 3); (true, node 6)].
Proof.
  destruct (move_final_lookup n g) as (top & _). fold C st D B in top.
  unfold node at 1. rewrite NullaryWhiskCoherence.boundary_with_empty_children.
  - rewrite top. cbn [view gap_of faces rev app].
    rewrite firstn_map, move_edge_degrees. reflexivity.
  - apply Forall_map, Forall_forall. reflexivity.
Qed.

Local Lemma move_chain_unique :
  g <= n ->
  exactly_one (is_cell D names g sources 7 1 [node 6] [node 3]) [node 0].
Proof.
  intros bound.
  destruct (move_chain_generator bound) as (built & degree_one & stands_here).
  apply NullaryWhiskCoherence.singleton_cell_unique; try assumption.
  - apply Forall_forall. intros i inside. exact (Logic.proj1 (move_input i inside)).
  - exact (Logic.proj1 move_output).
  - exact move_only_generator.
  - unfold part. cbn [flat_map]. now rewrite move_boundary.
  - unfold part. cbn [flat_map]. now rewrite move_boundary.
  - unfold node. discriminate.
Qed.

Local Lemma move_result_cell : g <= n -> SC D names (sub_ty (kappa st) (move_result n g)).
Proof.
  intros bound. unfold move_result. cbn [sub_ty tr_ty tr_tm].
  change (SC D names (cell To g (sub_ty (kappa st) B) (kappa st 5) (kappa st 2))).
  assert (a : kappa st 5 = var 6) by reflexivity.
  assert (b : kappa st 2 = var 3) by reflexivity.
  assert (base_fixed : sub_ty (kappa st) B = B).
  { unfold B. apply move_substitute_map. intros i outside. apply move_final_fixed; lia. }
  rewrite a, b, base_fixed.
  exists [node 0].
  destruct (move_final_lookup n g) as (_ & target & source & _).
  fold C st D B in target, source.
  assert (inputs : Forall (fun i => In i names) sources).
  { apply Forall_forall. intros i here. exact (Logic.proj1 (move_input i here)). }
  eapply one_cell with (Xs := sources) (Z := 7) (a := [node 6]) (b := [node 3]).
  - reflexivity.
  - apply (value_var D names 6 sources 7); [rewrite move_names_final; now right; right; left|exact inputs|exact (Logic.proj1 move_output)|now rewrite source|now rewrite source].
  - apply (value_var D names 3 sources 7); [rewrite move_names_final; now right; left|exact inputs|exact (Logic.proj1 move_output)|now rewrite target|now rewrite target].
  - exact (move_chain_unique bound).
Qed.

Local Lemma move_contracts : contracts C st.
Proof.
  split; [apply move_steps|].
  destruct (move_final_lookup n g) as (top & target & source & objects).
  fold C st D B in top, target, source, objects.
  intros i inside. change (~ is_eq (D i)).
  change (In i names) in inside.
  rewrite move_names_final, in_app_iff in inside. cbn [In] in inside.
  destruct inside as [[<-|[<-|[<-|[]]]]|inside].
  - rewrite top. exact (fun impossible => impossible).
  - rewrite target. exact (fun impossible => impossible).
  - rewrite source. exact (fun impossible => impossible).
  - apply in_seq in inside. rewrite objects by lia. exact (fun impossible => impossible).
Qed.
End MoveCoherence.

Local Lemma move_map_free n o : operation_free_ty (reflexivity_map_indices n o).
Proof.
  unfold reflexivity_map_indices. constructor; [|constructor].
  apply Forall_map, Forall_forall. intros; constructor.
Qed.

Local Lemma move_coherent n g :
  g <= n -> coherent (move_context n g) (move_result n g).
Proof.
  intros bound. split; [discriminate|].
  split.
  - unfold move_context. apply Forall_app. split.
    + repeat (constructor; try apply move_map_free).
    + induction (S n); constructor; [constructor|assumption].
  - split.
    + unfold move_result. constructor; [apply move_map_free|constructor|constructor].
    + exists (move_final n g). split.
      * split; [apply move_contracts|now apply move_planar].
      * now apply move_result_cell.
Qed.

Local Lemma move_instantiated_map Xs Z g prefix :
  let H := Hom (Some (Xs,Z)) g [] in
  (reflexivity_shape_type H)[^ rev (shape_args H)] = maps Xs Z ->
  (reflexivity_map_indices (length Xs) (length prefix))[^ prefix ++ rev (shape_args H)] = maps Xs Z.
Proof.
  cbn zeta. intros instance.
  pose proof (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z g))) as base.
  rewrite <- Nat.add_0_r with (n := length prefix) at 1.
  rewrite <- reflexivity_map_indices_weaken, <- base, reflexivity_substitute_outer. exact instance.
Qed.

Local Lemma move_template_typed Σ Γ Xs Z g a b a' b' m k l :
  let B := maps Xs Z in let n := length Xs in
  derivable Σ (j_ty Γ (cell To g B a b)) ->
  derivable Σ (j_tm Γ a' B) -> derivable Σ (j_tm Γ b' B) ->
  derivable Σ (j_tm Γ m (cell To g B a b)) ->
  derivable Σ (j_tm Γ k (cell Eq n B a a')) ->
  derivable Σ (j_tm Γ l (cell Eq n B b b')) ->
  let H := Hom (Some (Xs,Z)) g [] in
  derivable Σ (j_tm Γ (coh (move_context n g) (move_result n g)
    ([m;l;b';b;k;a';a] ++ rev (shape_args H))) (cell To g B a' b')).
Proof.
  cbn zeta. intros m_formed a'_typed b'_typed m_typed k_typed l_typed.
  set (H := Hom (Some (Xs,Z)) g []).
  set (args := rev (shape_args H)).
  set (B := maps Xs Z) in *.
  set (n := length Xs) in *.
  destruct (reflexivity_cell_premises Σ Γ _ _ _ _ _ m_formed)
    as (formed & a_typed & b_typed & gap).
  assert (bound : g <= n) by exact (Logic.proj2 gap).
  change (derivable Σ (j_ty Γ (ty_of H))) in formed.
  destruct (reflexivity_shape_arguments Σ Γ H formed) as (typed_args & instance).
  unfold H in typed_args.
  rewrite (Logic.proj1 (reflexivity_shape_map_base Xs Z g)) in typed_args.
  fold H n args in typed_args.
  assert (inst : forall prefix, (reflexivity_map_indices n (length prefix))[^ prefix ++ args] = B).
  { intros prefix. now apply (move_instantiated_map Xs Z g prefix). }
  assert (result : (move_result n g)[^ [m;l;b';b;k;a';a] ++ args] = cell To g B a' b').
  { unfold move_result. cbn [sub_ty tr_ty tr_tm].
    change (cell To g ((reflexivity_map_indices n (length [m;l;b';b;k;a';a]))[^ [m;l;b';b;k;a';a] ++ args]) a' b' =
      cell To g B a' b'). now rewrite inst. }
  rewrite <- result. apply reflexivity_apply_coherence.
  - now apply move_result_formed.
  - now apply move_coherent.
  - apply substitution_iff. split; [now apply move_context_formed|].
    unfold move_context. cbn [app].
    repeat match goal with
    | |- derivable _ (j_args _ (_ :: _) (_ :: _)) => apply arguments_ext_iff; split
    end.
    + exact typed_args.
    + change (derivable Σ (j_tm Γ a ((reflexivity_map_indices n (length ([] : list tm)))[^ [] ++ args]))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ a' ((reflexivity_map_indices n (length [a]))[^ [a] ++ args]))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ k (cell Eq n
        ((reflexivity_map_indices n (length [a';a]))[^ [a';a] ++ args]) a a'))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ b ((reflexivity_map_indices n (length [k;a';a]))[^ [k;a';a] ++ args]))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ b' ((reflexivity_map_indices n (length [b;k;a';a]))[^ [b;k;a';a] ++ args]))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ l (cell Eq n
        ((reflexivity_map_indices n (length [b';b;k;a';a]))[^ [b';b;k;a';a] ++ args]) b b'))).
      now rewrite inst.
    + change (derivable Σ (j_tm Γ m (cell To g
        ((reflexivity_map_indices n (length [l;b';b;k;a';a]))[^ [l;b';b;k;a';a] ++ args]) a b))).
      now rewrite inst.
Qed.

Theorem arrow_move_zero_typed Σ Γ Xs Ys Z a b p q m k l :
  let B := maps (Xs ++ Ys) Z in let n := length Xs in
  let H := arr_hom Xs Ys Z [] in let I := the_I n in
  derivable Σ (j_ty Γ (cell To n B a b)) ->
  derivable Σ (j_tm Γ p B) -> derivable Σ (j_tm Γ q B) ->
  derivable Σ (j_tm Γ m (cell To n B a b)) ->
  derivable Σ (j_tm Γ k (cell Eq (length (Xs ++ Ys)) B a p)) ->
  derivable Σ (j_tm Γ l (cell Eq (length (Xs ++ Ys)) B b q)) ->
  derivable Σ (j_tm Γ (mv n H a b p q m k l) (ty_of (tens I H p q))).
Proof.
  cbn zeta.
  assert (move : let H := Hom (Some (Xs ++ Ys, Z)) (length Xs) [] in
    mv (length Xs) (arr_hom Xs Ys Z []) a b p q m k l =
    coh (move_context (length (Xs ++ Ys)) (length Xs))
        (move_result (length (Xs ++ Ys)) (length Xs))
        ([m;l;q;b;k;p;a] ++ rev (shape_args H))).
  { cbn zeta. unfold mv. cbn [arr_hom faces map].
    pose proof (arrow_endpoint_map_shape Xs Ys Z false) as endpoint.
    unfold end_hom in endpoint. rewrite endpoint.
    exact (move_template (Xs ++ Ys) Z (length Xs) 0 a b p q m k l). }
  cbn zeta in move. rewrite arrow_tensor_map_shape, move. apply move_template_typed.
Qed.

(* The (arrow) comparison uses the named move at the two actual endpoints
   of c. Once c[i] is formed and typed, the supplied k₀, k₁ and r suffice. *)
Theorem arrow_part_zero_formed_from_at_arrow Σ Γ Xs Ys Z p q r c k0 k1 :
  let n := length Xs in let H := arr_hom Xs Ys Z [] in let I := the_I n in
  let C := Cel H c in let c0 := term (at_end I false C) in let c1 := term (at_end I true C) in
  derivable Σ (j_ty Γ (ty_of (tens I H c0 c1))) ->
  derivable Σ (j_tm Γ (term (at_arrow I C)) (ty_of (tens I H c0 c1))) ->
  derivable Σ (j_tm Γ p (ty_of (arr_end n H false))) ->
  derivable Σ (j_tm Γ q (ty_of (arr_end n H true))) ->
  derivable Σ (j_tm Γ k0 (arr_part Xs Ys Z [] p q r 1 c k0 k1)) ->
  derivable Σ (j_tm Γ k1 (arr_part Xs Ys Z [] p q r 2 c k0 k1)) ->
  derivable Σ (j_tm Γ r (ty_of (tens I H p q))) ->
  derivable Σ (j_ty Γ (arr_part Xs Ys Z [] p q r 3 c k0 k1)).
Proof.
  cbn zeta. intros formed typed point0 point1 equal0 equal1 target.
  rewrite arrow_tensor_map_shape in formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & _ & _ & gap).
  unfold arr_end in point0, point1. rewrite arrow_endpoint_map_shape in point0, point1.
  cbn [ty_of set_gap base_ty base_of faces fold_left] in point0, point1.
  assert (moved : derivable Σ (j_tm Γ
    (mv (length Xs) (arr_hom Xs Ys Z [])
       (term (at_end (the_I (length Xs)) false (Cel (arr_hom Xs Ys Z []) c)))
       (term (at_end (the_I (length Xs)) true (Cel (arr_hom Xs Ys Z []) c)))
       p q (term (at_arrow (the_I (length Xs)) (Cel (arr_hom Xs Ys Z []) c))) k0 k1)
    (ty_of (tens (the_I (length Xs)) (arr_hom Xs Ys Z []) p q)))).
  { apply arrow_move_zero_typed; try assumption.
    - now rewrite arrow_tensor_map_shape in typed.
    - unfold arr_part, arr_end in equal0. now rewrite arrow_endpoint_map_shape in equal0.
    - unfold arr_part, arr_end in equal1. now rewrite arrow_endpoint_map_shape in equal1. }
  unfold arr_part, eq_. cbn [gap_of].
  apply reflexivity_cell_formation; [|exact moved|exact target|].
  - rewrite arrow_tensor_map_shape. now apply reflexivity_cell_formation.
  - rewrite arrow_tensor_map_shape. cbn [side_holds]. intuition discriminate.
Qed.
