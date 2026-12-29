(* Dependency ranks for contractions and the closure condition for solving a trace. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionComparison ContractionJoining
  ContractionNameSupport ContractionTrace ContractionTraceSolutions NamedScope RenamingSyntax
  ScopeTraversal Substitution TypingScope.

(* Rank transport for a finite dependency graph. *)

Definition dependency_closed (deps : nat -> list nat) (names : list nat) : Prop :=
  forall x, In x names -> List.incl (deps x) names.

Definition dependency_rank (deps : nat -> list nat) (names : list nat) (rank : nat -> nat) : Prop :=
  forall x d, In x names -> In d (deps x) -> In d names /\ rank d < rank x.

Lemma survives_removal c y names x :
  In x (without c y names) <-> In x names /\ x <> c /\ x <> y.
Proof.
  unfold without. now rewrite filter_In, negb_true_iff, orb_false_iff, !Nat.eqb_neq.
Qed.

Lemma endpoint_dependencies_omit_removed_names deps names rank c y base endpoint :
  dependency_rank deps names rank ->
  In y names ->
  deps y = base ->
  In y (deps c) ->
  ~ In y endpoint ->
  dependency_closed deps (base ++ endpoint) ->
  ~ In y base /\ ~ In c base /\ ~ In c endpoint.
Proof.
  intros increasing y_here type_y c_uses_y no_y closed.
  assert (no_y_base : ~ In y base).
  { intros recursive. rewrite <- type_y in recursive.
    destruct (increasing y y y_here recursive) as [_ impossible]. lia. }
  assert (no_c : ~ In c (base ++ endpoint)).
  { intros c_here. apply (closed c c_here) in c_uses_y.
    apply in_app_or in c_uses_y. tauto. }
  split; [exact no_y_base|].
  split; intros uses; apply no_c, in_or_app; [now left|now right].
Qed.

Definition move_dependencies c y (for_cell for_endpoint : list nat) x :=
  if x =? y then for_endpoint else if x =? c then for_cell else [x].

Theorem dependency_rank_after_replacement deps deps' names rank c y V for_cell for_endpoint :
  dependency_rank deps names rank ->
  List.incl V names ->
  dependency_closed deps V ->
  ~ In c V -> ~ In y V ->
  List.incl for_cell V -> List.incl for_endpoint V ->
  (forall x, In x (without c y names) ->
    List.incl (deps' x) (flat_map (move_dependencies c y for_cell for_endpoint) (deps x))) ->
  exists rank', dependency_rank deps' (without c y names) rank'.
Proof.
  intros increasing V_inside V_closed no_c no_y cell_inside endpoint_inside moved.
  set (shift := S (list_max (map rank V))).
  assert (V_rank : forall d, In d V -> rank d < shift).
  { intros d inside. unfold shift.
    apply (Logic.proj2 (Nat.lt_succ_r _ _)).
    pose proof (Logic.proj1 (list_max_le (map rank V) _) (Nat.le_refl (list_max (map rank V)))) as bound.
    apply (Logic.proj1 (Forall_forall _ _) bound). now apply in_map. }
  set (new_rank := fun x => if in_dec Nat.eq_dec x V then rank x else shift + rank x).
  exists new_rank. intros x d x_left d_dep.
  assert (x_here : In x names) by (apply survives_removal in x_left as [keep _]; exact keep).
  apply (moved x x_left) in d_dep. apply in_flat_map in d_dep as (w & w_dep & d_image).
  destruct (increasing x w x_here w_dep) as [w_here rises].
  unfold move_dependencies in d_image.
  assert (inserted : (w = y \/ w = c) -> In d V -> In d (without c y names) /\ new_rank d < new_rank x).
  { intros dropped dV. split.
    - apply survives_removal. split; [now apply V_inside|].
      split; intros same; subst d; contradiction.
    - assert (outside : ~ In x V).
      { intros xV. pose proof (V_closed x xV w w_dep) as wV.
        destruct dropped as [-> | ->]; contradiction. }
      unfold new_rank. destruct (in_dec Nat.eq_dec d V), (in_dec Nat.eq_dec x V); try contradiction.
      pose proof (V_rank d dV). lia. }
  destruct (Nat.eqb_spec w y) as [->|different_y].
  - apply inserted; [now left|now apply endpoint_inside].
  - destruct (Nat.eqb_spec w c) as [->|different_c].
    + apply inserted; [now right|now apply cell_inside].
    + destruct d_image as [<-|[]]. split.
      * apply survives_removal. now repeat split.
      * unfold new_rank. destruct (in_dec Nat.eq_dec w V) as [wV|w_out],
          (in_dec Nat.eq_dec x V) as [xV|x_out].
        -- exact rises.
        -- pose proof (V_rank w wV). lia.
        -- exfalso. exact (w_out (V_closed x xV w w_dep)).
        -- lia.
Qed.

(* Application to the kernel’s variable supports. *)

Lemma tyat_scoped D x :
  scoped_ctx 0 D -> scoped_ty (length D) (tyat D x).
Proof.
  intros scope. unfold tyat.
  destruct (nth_error D x) as [A|] eqn:found; [|exact I].
  pose proof (scoped_ctx_lookup 0 D x A scope found) as tail.
  assert (bound : x < length D) by (apply nth_error_Some; congruence).
  replace (length D) with (S x + (length D - S x + 0)) at 1 by lia.
  now apply (Logic.proj2 (wk_ty_scope_iff A _ (S x))).
Qed.

Definition scoped_state (D : list ty) st :=
  forall i, i < length D -> scoped_tm (length D) (kappa st i).

Lemma now_scoped D st x :
  scoped_ctx 0 D -> scoped_state D st -> scoped_ty (length D) (now D st x).
Proof.
  intros scope images. unfold now.
  apply (substitute_ty_scope (tyat D x) (length D)); [exact images|now apply tyat_scoped].
Qed.

Local Lemma refl_at_scoped n g B t :
  scoped_ty n B -> scoped_tm n t -> scoped_tm n (refl_at g B t).
Proof.
  intros base target. unfold refl_at.
  pose proof (view_scope n B base) as view_typed.
  destruct (faces (view B)); apply refl_scope; [apply scoped_view_unchanged_gap|exact target|exact view_typed|exact target].
  exact view_typed.
Qed.

Lemma scoped_state_step D st c y g B l r u :
  scoped_ctx 0 D ->
  scoped_state D st ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  scoped_state D
    (State (compose_sub (kappa st) (contraction_update c y g B u)) (without c y (rest st))).
Proof.
  intros ctx images type ends i within.
  pose proof (now_scoped D st c ctx images) as scope.
  rewrite type in scope. destruct scope as [base [left right]].
  assert (term : scoped_tm (length D) u) by (destruct ends as [[<- _]|[_ <-]]; assumption).
  cbn [kappa compose_sub].
  apply (substitute_tm_scope _ (length D)); [|now apply images].
  intros x x_in. unfold contraction_update.
  destruct (x =? y), (x =? c); try exact term; try exact x_in.
  now apply refl_at_scoped.
Qed.

Lemma surviving_endpoint_original_type Σ D st c y g B l r :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  now D st c = cell Eq g B l r ->
  l = var y \/ r = var y ->
  now D st y = B.
Proof.
  intros typed run declaration endpoint. unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A t u] eqn:found; try discriminate.
  destruct (original_equality_variable_endpoints _ _ _ _ _ _ _ typed found)
    as [left right].
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) u) =
    cell Eq g B l r) in declaration.
  injection declaration as _ <- <- <-.
  assert (origin : tyat D y = A).
  { destruct endpoint as [read|read]; apply variable_before_substitution in read as (j & term & reaches).
    - destruct (left j term) as [bound j_type].
      destruct (contraction_preserves_declaration_types Σ D st typed run _ _ bound reaches)
        as [_ y_type]. congruence.
    - destruct (right j term) as [bound j_type].
      destruct (contraction_preserves_declaration_types Σ D st typed run _ _ bound reaches)
        as [_ y_type]. congruence. }
  unfold now. now rewrite origin.
Qed.

Lemma absent_term_name n y u :
  misses y u -> ~ In y (tm_names n u).
Proof.
  intros [t <-] used.
  assert (within : y < n).
  { apply filter_In in used as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (tm_name_detection n (ren (skip y) t) y within)); [|exact used].
  rewrite !ren_tm_as_sub.
  apply sub_tm_comp. intros i. change (omit_name y (skip y i) = var (skip y i)).
  unfold omit_name, skip. destruct (i <? y) eqn:order.
  - apply Nat.ltb_lt in order.
    now rewrite (Logic.proj2 (Nat.eqb_neq i y) ltac:(lia)).
  - apply Nat.ltb_ge in order.
    now rewrite (Logic.proj2 (Nat.eqb_neq (S i) y) ltac:(lia)).
Qed.

Lemma reflexivity_names n g B u :
  List.incl (tm_names n (refl_at g B u)) (ty_names n B ++ tm_names n u).
Proof.
  intros x used. destruct (in_dec Nat.eq_dec x (ty_names n B ++ tm_names n u))
    as [inside|outside]; [exact inside|exfalso].
  assert (within : x < n).
  { apply filter_In in used as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (tm_name_detection n (refl_at g B u) x within)); [|exact used].
  rewrite subst_refl_at.
  rewrite (Logic.proj1 (ty_name_detection n B x within)),
    (Logic.proj1 (tm_name_detection n u x within)).
  - reflexivity.
  - intros h. apply outside, in_or_app. now right.
  - intros h. apply outside, in_or_app. now left.
Qed.

Lemma variable_names n x : List.incl (tm_names n (var x)) [x].
Proof.
  intros y used. destruct (Nat.eq_dec y x) as [->|different]; [now left|exfalso].
  assert (within : y < n).
  { apply filter_In in used as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (tm_name_detection n (var x) y within)); [|exact used].
  change (omit_name y x = var x). unfold omit_name.
  now rewrite (Logic.proj2 (Nat.eqb_neq x y) ltac:(congruence)).
Qed.

Lemma equality_names n g B l r :
  List.incl (ty_names n B ++ tm_names n l ++ tm_names n r)
    (ty_names n (cell Eq g B l r)).
Proof.
  intros x relevant.
  destruct (in_dec Nat.eq_dec x (ty_names n (cell Eq g B l r))) as [inside|outside]; [exact inside|exfalso].
  assert (within : x < n).
  { repeat rewrite in_app_iff in relevant.
    destruct relevant as [base | [left | right]];
      apply filter_In in base || apply filter_In in left || apply filter_In in right;
      match goal with range : In x (seq _ _) /\ _ |- _ =>
        destruct range as [range _]; apply in_seq in range; lia
      end. }
  pose proof (Logic.proj1 (ty_name_detection n _ x within) outside) as fixed.
  change (cell Eq g (sub_ty (omit_name x) B) (sub (omit_name x) l) (sub (omit_name x) r) =
    cell Eq g B l r) in fixed.
  injection fixed as base left right.
  repeat rewrite in_app_iff in relevant.
  destruct relevant as [used | [used | used]].
  - exact (Logic.proj2 (ty_name_detection n B x within) base used).
  - exact (Logic.proj2 (tm_name_detection n l x within) left used).
  - exact (Logic.proj2 (tm_name_detection n r x within) right used).
Qed.

Lemma endpoint_variable_name n y :
  y < n -> In y (tm_names n (var y)).
Proof.
  intros within. unfold tm_names. apply filter_In. split; [apply in_seq; lia|].
  change (negb (eqtm (omit_name y y) (var y)) = true).
  unfold omit_name. rewrite Nat.eqb_refl. reflexivity.
Qed.

Definition current_dependencies D st x := ty_names (length D) (now D st x).
Definition endpoint_support (D : list ty) B u := ty_names (length D) B ++ tm_names (length D) u.

Lemma dependency_base_rank D :
  dependency_rank (current_dependencies D (State var (seq 0 (length D)))) (seq 0 (length D))
    (fun x => length D - x).
Proof.
  intros x dep x_inside has_name.
  unfold current_dependencies, now in has_name. cbn [kappa] in has_name.
  rewrite (sub_ty_identity _ var (fun _ => eq_refl)) in has_name.
  destruct (original_declaration_dependencies D x dep has_name) as [older inside].
  apply in_seq in x_inside. split; [apply in_seq|]; lia.
Qed.

Lemma ranked_endpoint_removal Σ D st c y g B l r u rank :
  derivable Σ (j_ctx D) ->
  scoped_ctx 0 D ->
  steps D (State var (seq 0 (length D))) st ->
  scoped_state D st ->
  In y (rest st) ->
  now D st c = cell Eq g B l r ->
  ((l = u /\ r = var y) \/ (l = var y /\ r = u)) ->
  misses y u ->
  dependency_rank (current_dependencies D st) (rest st) rank ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u) ->
  now D st y = B /\ In y (current_dependencies D st c) /\
  ~ In y (endpoint_support D B u) /\ ~ In c (endpoint_support D B u).
Proof.
  intros typed ctx path images y_here declaration ends absent ranked closed.
  assert (y_typed : now D st y = B).
  { exact (surviving_endpoint_original_type Σ D st c y g B l r typed path declaration ltac:(tauto)). }
  pose proof (now_scoped D st c ctx images) as type_scope. rewrite declaration in type_scope.
  destruct type_scope as [base_scope [left_scope right_scope]].
  assert (y_bound : y < length D) by (destruct ends as [[_ ->]|[-> _]] in left_scope, right_scope; assumption).
  assert (uses_y : In y (current_dependencies D st c)).
  { unfold current_dependencies. rewrite declaration. apply equality_names.
    apply in_or_app. right. destruct ends as [[-> ->]|[-> ->]]; apply in_or_app;
      [right|left]; now apply endpoint_variable_name. }
  destruct (endpoint_dependencies_omit_removed_names (current_dependencies D st) (rest st)
    rank c y (ty_names (length D) B) (tm_names (length D) u)
    ranked y_here ltac:(unfold current_dependencies; now rewrite y_typed) uses_y
    (absent_term_name _ _ _ absent) closed) as (base_no_y & base_no_c & term_no_c).
  assert (V_no_y : ~ In y (endpoint_support D B u)).
  { unfold endpoint_support. rewrite in_app_iff. intros [in_base|in_term].
    - exact (base_no_y in_base).
    - exact (absent_term_name _ _ _ absent in_term). }
  assert (V_no_c : ~ In c (endpoint_support D B u)).
  { unfold endpoint_support. rewrite in_app_iff. tauto. }
  now repeat split.
Qed.

Lemma ranked_endpoint_names D st c y g B l r u rank :
  dependency_rank (current_dependencies D st) (rest st) rank ->
  In c (rest st) ->
  now D st c = cell Eq g B l r ->
  ((l = u /\ r = var y) \/ (l = var y /\ r = u)) ->
  List.incl (endpoint_support D B u) (rest st).
Proof.
  intros ranked c_here declaration ends d relevant.
    assert (in_cell : In d (current_dependencies D st c)).
    { unfold current_dependencies. rewrite declaration. apply equality_names.
      unfold endpoint_support in relevant. apply in_app_or in relevant as [in_base | in_term].
      - apply in_or_app. now left.
      - apply in_or_app. right. destruct ends as [[-> ->]|[-> ->]];
          apply in_or_app; [now left|now right]. }
  exact (Logic.proj1 (ranked c d c_here in_cell)).
Qed.

Theorem ranked_step_preservation Σ D st c y g B l r u rank :
  derivable Σ (j_ctx D) ->
  scoped_ctx 0 D ->
  steps D (State var (seq 0 (length D))) st ->
  scoped_state D st ->
  In c (rest st) -> In y (rest st) ->
  now D st c = cell Eq g B l r ->
  ((l = u /\ r = var y) \/ (l = var y /\ r = u)) ->
  misses y u ->
  dependency_rank (current_dependencies D st) (rest st) rank ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u) ->
  let next := State (compose_sub (kappa st) (contraction_update c y g B u)) (without c y (rest st)) in
  (exists rank', dependency_rank (current_dependencies D next) (rest next) rank') /\
  scoped_state D next /\
  sub (contraction_update c y g B u) u = u /\
  sub_ty (contraction_update c y g B u) B = B.
Proof.
  intros typed ctx path images c_here y_here declaration ends absent ranked closed.
  destruct (ranked_endpoint_removal Σ D st c y g B l r u rank
    typed ctx path images y_here declaration ends absent ranked closed)
    as (_ & _ & V_no_y & V_no_c).
  pose proof (now_scoped D st c ctx images) as type_scope. rewrite declaration in type_scope.
  destruct type_scope as [base_scope [left_scope right_scope]].
  assert (term_scope : scoped_tm (length D) u) by (destruct ends as [[<- _]|[_ <-]]; assumption).
  pose proof (ranked_endpoint_names D st c y g B l r u rank ranked c_here declaration ends) as V_here.
  cbv zeta. split.
  - eapply dependency_rank_after_replacement with
      (deps := current_dependencies D st) (rank := rank)
      (V := endpoint_support D B u)
      (for_cell := tm_names (length D) (refl_at g B u))
      (for_endpoint := tm_names (length D) u); try eassumption.
    + apply reflexivity_names.
    + intros d in_term. apply in_or_app. now right.
    + intros x live dep in_new.
      unfold current_dependencies, now in in_new. cbn [kappa] in in_new.
      rewrite <- (sub_ty_comp _ _ _ (compose_sub (kappa st) (contraction_update c y g B u)))
        in in_new by reflexivity.
      fold (now D st x) in in_new.
      apply (names_after_type_substitution (length D)) in in_new;
        [|exact (now_scoped D st x ctx images)].
      apply in_flat_map in in_new as (w & old & arrives).
      apply in_flat_map. exists w. split; [exact old|].
      unfold move_dependencies, contraction_update in *.
      destruct (w =? y), (w =? c); try exact arrives.
      now apply variable_names in arrives.
  - split.
    + exact (scoped_state_step D st c y g B l r u ctx images declaration ends).
    + split.
      * transitivity (sub var u); [|now apply sub_tm_identity].
        apply (substitute_agree_on_tm_names (length D)); [exact term_scope|].
        intros i used. unfold contraction_update.
        assert (relevant : In i (endpoint_support D B u)) by (apply in_or_app; now right).
        rewrite (Logic.proj2 (Nat.eqb_neq i y) ltac:(intros ->; exact (V_no_y relevant))).
        now rewrite (Logic.proj2 (Nat.eqb_neq i c) ltac:(intros ->; exact (V_no_c relevant))).
      * transitivity (sub_ty var B); [|now apply sub_ty_identity].
        apply (substitute_agree_on_ty_names (length D)); [exact base_scope|].
        intros i used. unfold contraction_update.
        assert (relevant : In i (endpoint_support D B u)) by (apply in_or_app; now left).
        rewrite (Logic.proj2 (Nat.eqb_neq i y) ltac:(intros ->; exact (V_no_y relevant))).
        now rewrite (Logic.proj2 (Nat.eqb_neq i c) ltac:(intros ->; exact (V_no_c relevant))).
Qed.

(* The typed dependency argument must provide this closure at each ranked
   prefix. The rank and the raw occurs check then supply step stability. *)
Definition ranked_endpoint_closure D : Prop :=
  forall st c y g B l r u rank,
  steps D (State var (seq 0 (length D))) st ->
  scoped_state D st ->
  dependency_rank (current_dependencies D st) (rest st) rank ->
  In c (rest st) -> In y (rest st) ->
  now D st c = cell Eq g B l r ->
  ((l = u /\ r = var y) \/ (l = var y /\ r = u)) ->
  misses y u ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u).

Theorem ranked_prefixes_from_endpoint_closure Σ D finish :
  derivable Σ (j_ctx D) ->
  scoped_ctx 0 D ->
  ranked_endpoint_closure D ->
  steps D (State var (seq 0 (length D))) finish ->
  scoped_state D finish /\ exists rank, dependency_rank (current_dependencies D finish) (rest finish) rank.
Proof.
  intros typed ctx closed run.
  assert (preserved : forall before after, steps D before after ->
    steps D (State var (seq 0 (length D))) before ->
    (scoped_state D before /\ exists rank, dependency_rank (current_dependencies D before) (rest before) rank) ->
    scoped_state D after /\ exists rank, dependency_rank (current_dependencies D after) (rest after) rank).
  { intros before after tail. induction tail as [st|st middle out next rest IH]; [tauto|].
    intros prefix [images [rank ranked]].
    apply IH.
    - eapply append_steps; [exact prefix|].
      exact (steps_one D st middle middle next (steps_none D middle)).
    - destruct next as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
      pose proof (closed _ _ _ _ _ _ _ _ _ prefix images ranked c_here y_here declaration ends absent) as closure.
      destruct (ranked_step_preservation Σ D st c y g B l r u rank
        typed ctx prefix images c_here y_here declaration ends absent ranked closure)
        as [next_rank [scope _]].
      exact (conj scope next_rank). }
  apply (preserved _ _ run (steps_none D _)). split.
  - intros i within. exact within.
  - exists (fun x => length D - x). exact (dependency_base_rank D).
Qed.

Theorem own_trace_solutions_from_endpoint_closure Σ D finish run cells :
  derivable Σ (j_ctx D) ->
  scoped_ctx 0 D ->
  ranked_endpoint_closure D ->
  contraction_cells D (State var (seq 0 (length D))) finish run cells ->
  Forall (solves_equality D (kappa finish)) cells.
Proof.
  intros typed ctx closed recorded.
  apply (contraction_solves_trace D _ finish run cells recorded).
  intros st next taken c prefix which.
  destruct which as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
  destruct (ranked_prefixes_from_endpoint_closure Σ D st typed ctx closed prefix) as [scope [rank ranked]].
  pose proof (closed _ _ _ _ _ _ _ _ _ prefix scope ranked c_here y_here declaration ends absent) as closure.
  destruct (ranked_step_preservation Σ D st c y g B l r u rank
    typed ctx prefix scope c_here y_here declaration ends absent ranked closure)
    as [_ [_ [fixed_u fixed_B]]].
  exact (formed_contraction_step_solves Σ D st c y g B l r u
    typed prefix c_here declaration ends fixed_u fixed_B).
Qed.


Corollary well_formed_contractions_agree_from_endpoint_closure Σ D s t :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  ranked_endpoint_closure D ->
  ct D s -> ct D t ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros registry typed closed first second.
  eapply completed_contractions_agree; [exact typed| |exact first|exact second].
  intros finish run cells traced.
  exact (own_trace_solutions_from_endpoint_closure Σ D finish run cells typed
    (checked_context_scope Σ registry D typed) closed traced).
Qed.
