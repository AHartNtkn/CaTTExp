(* Ranks for the recursive calls of raw coherence evaluation. *)
From Stdlib Require Import Arith.Wf_nat Wellfounded.Wellfounded.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Checker Require Export CoherenceEvalRank.
From CaTTExp.Facts Require Import BoundaryFaces OperationHeadBounds Substitution.
Import ListNotations.

Local Lemma bound_in_list {T} (rank : T -> nat) xs x n :
  list_head_bound rank xs <= n -> In x xs -> rank x <= n.
Proof. rewrite list_head_bound_iff, Forall_forall. auto. Qed.

Local Lemma bound_map {T U} (rank : U -> nat) (f : T -> U) xs n :
  (forall x, In x xs -> rank (f x) <= n) -> list_head_bound rank (map f xs) <= n.
Proof. rewrite list_head_bound_iff, Forall_map, Forall_forall. auto. Qed.

Local Lemma list_all_at {T} (P : T -> Prop) xs :
  list_all T P xs -> forall x, In x xs -> P x.
Proof. induction 1; intros z inside; [contradiction|]. destruct inside as [<-|inside]; auto. Qed.

Local Lemma substitute_head_bounds :
  (forall A s n, coherence_type_heads A <= n ->
    (forall x, coherence_term_heads (s x) <= n) -> coherence_type_heads (sub_ty s A) <= n) /\
  (forall t s n, coherence_term_heads t <= n ->
    (forall x, coherence_term_heads (s x) <= n) -> coherence_term_heads (sub s t) <= n).
Proof.
  enough (all :
    (forall A s n, coherence_type_heads A <= n ->
      (forall x, coherence_term_heads (s x) <= n) -> coherence_type_heads (sub_ty s A) <= n) /\
    (forall t s n, coherence_term_heads t <= n ->
      (forall x, coherence_term_heads (s x) <= n) -> coherence_term_heads (sub s t) <= n) /\
    (forall _ : tel, True) /\ (forall _ : sg, True) /\ (forall _ : entry, True) /\
    (forall _ : value, True) /\ (forall _ : family, True) /\
    (forall _ : contraction_motive, True) /\ (forall _ : motive_value, True)).
  { exact (conj (proj1 all) (proj1 (proj2 all))). }
  apply syntax_ind; intros; try exact I; cbn [coherence_type_heads coherence_term_heads] in *;
    try solve [apply Nat.le_0_l].
  - change (Nat.max (list_head_bound coherence_term_heads (map (sub s) Xs))
      (coherence_term_heads (sub s Z)) <= n).
    apply Nat.max_lub_iff in H1 as [inputs target].
    apply Nat.max_lub_iff. split; [|now apply H0].
    apply bound_map. intros t inside. apply (list_all_at _ _ H t inside); [|exact H2].
    now apply (bound_in_list _ _ t n inputs).
  - change (coherence_type_heads (cell k g (sub_ty s A) (sub s t) (sub s u)) <= n).
    cbn [coherence_type_heads]. rewrite !Nat.max_lub_iff in H2 |- *.
    destruct H2 as [base [left right]]. repeat split; auto.
  - apply H0.
  - change (Nat.max (coherence_template_rank D A)
      (list_head_bound coherence_term_heads (map (sub s0) s)) <= n).
    apply Nat.max_lub_iff in H2 as [head args].
    apply Nat.max_lub_iff. split; [exact head|].
    apply bound_map. intros t inside. apply (list_all_at _ _ H1 t inside); [|exact H3].
    now apply (bound_in_list _ _ t n args).
Qed.

Lemma coherence_substitute_type_heads A s n :
  coherence_type_heads A <= n ->
  (forall x, coherence_term_heads (s x) <= n) -> coherence_type_heads (sub_ty s A) <= n.
Proof. apply substitute_head_bounds. Qed.

Lemma coherence_substitute_term_heads t s n :
  coherence_term_heads t <= n ->
  (forall x, coherence_term_heads (s x) <= n) -> coherence_term_heads (sub s t) <= n.
Proof. apply substitute_head_bounds. Qed.

Local Lemma ren_type_heads r A n :
  coherence_type_heads A <= n -> coherence_type_heads (ren_ty r A) <= n.
Proof.
  rewrite ren_ty_as_sub. intro below. apply coherence_substitute_type_heads; [exact below|].
  intros x. apply Nat.le_0_l.
Qed.

Local Lemma sub_levels s A : levels (sub_ty s A) = levels A.
Proof. induction A; cbn [levels]; try reflexivity. exact (f_equal S IHA). Qed.

Local Lemma ren_levels r A : levels (ren_ty r A) = levels A.
Proof. rewrite ren_ty_as_sub. apply sub_levels. Qed.

Local Definition hom_head_bound n (H : hom) : Prop :=
  Forall (fun t => coherence_term_heads t <= n) (inputs H) /\
  coherence_term_heads (output H) <= n /\
  Forall (fun p => coherence_term_heads (snd (fst p)) <= n /\
                   coherence_term_heads (snd p) <= n) (faces H).

Local Lemma view_head_bound n A : coherence_type_heads A <= n -> hom_head_bound n (view A).
Proof.
  induction A as [|Xs Z|k g A IH t u].
  - intros _. repeat split; try constructor. apply Nat.le_0_l.
  - cbn [coherence_type_heads]. rewrite Nat.max_lub_iff, list_head_bound_iff.
    intros [left right]. exact (conj left (conj right (Forall_nil _))).
  - cbn [coherence_type_heads]. rewrite !Nat.max_lub_iff.
    intros [inside [left right]]. apply IH in inside as [inputs [target parts]].
    split; [exact inputs|]. split; [exact target|].
    cbn [view faces]. apply Forall_app. split; [exact parts|].
    repeat constructor; assumption.
Qed.

Local Lemma ty_of_head_bound n H : hom_head_bound n H -> coherence_type_heads (ty_of H) <= n.
Proof.
  destruct H as [base gap bs]; intros [inputs_ [target parts]].
  cbn [faces] in parts.
  assert (fold : forall A, coherence_type_heads A <= n ->
    coherence_type_heads (fold_left (fun A '(k, t, u) => cell k gap A t u) bs A) <= n).
  { induction parts as [|[[k t] u] rest [left right] _ IH]; intros A below; [exact below|].
    apply IH; [exact inputs_|exact target|]. cbn [coherence_type_heads]. rewrite !Nat.max_lub_iff. auto. }
  unfold ty_of. cbn [faces gap_of base_of]. apply fold.
  destruct base as [[Xs Z]|]; [|apply Nat.le_0_l].
  cbn [base_ty coherence_type_heads]. rewrite Nat.max_lub_iff, list_head_bound_iff.
  now split.
Qed.

Local Lemma shape_args_head_bound n H : hom_head_bound n H ->
  Forall (fun t => coherence_term_heads t <= n) (shape_args H).
Proof.
  intros [inputs_ [target parts]]. unfold shape_args. apply Forall_app. split.
  - unfold inputs, output in *. destruct (base_of H) as [[Xs Z]|]; [|constructor].
    apply Forall_app. split; [exact inputs_|now constructor].
  - unfold face_args. induction parts as [|[[k t] u] bs [left right] _ IH]; [constructor|].
    cbn [flat_map app]. constructor; [exact left|]. now constructor.
Qed.

Local Lemma generic_head_zero o H : hom_head_bound 0 (generic o H).
Proof.
  unfold generic, hom_head_bound.
  destruct (base_of H) as [[Xs Z]|]; cbn [inputs output base_of faces].
  all: split; [try constructor; unfold vs; apply Forall_map, Forall_forall;
               intros i _; reflexivity|].
  all: split; [reflexivity|apply Forall_map, Forall_forall; intros p _; split; reflexivity].
Qed.

Local Lemma upto_preserves_head_bound n H i :
  hom_head_bound n H -> hom_head_bound n (upto i H).
Proof.
  intros [inputs_ [target parts]]. split; [exact inputs_|]. split; [exact target|].
  cbn [upto faces]. rewrite <- (firstn_skipn i (faces H)) in parts.
  now apply Forall_app in parts as [prefix _].
Qed.

Local Lemma ty_of_levels H : levels (ty_of H) = dim H.
Proof.
  destruct H as [base gap bs].
  assert (fold : forall A,
    levels (fold_left (fun A '(k, t, u) => cell k gap A t u) bs A) = levels A + length bs).
  { induction bs as [|[[k t] u] bs IH]; intros A; cbn [fold_left levels length].
    - lia.
    - rewrite IH. cbn [levels]. lia. }
  unfold ty_of, dim. cbn [faces gap_of base_of]. rewrite fold.
  now destruct base as [[]|].
Qed.

Local Lemma generic_dim o H : dim (generic o H) = dim H.
Proof.
  unfold dim at 1. unfold generic at 1. cbn [faces].
  rewrite length_map, length_combine, length_seq. unfold dim. apply Nat.min_id.
Qed.

Local Lemma upto_dim_le H i : dim (upto i H) <= dim H.
Proof. unfold dim, upto. cbn [faces]. rewrite length_firstn. apply Nat.le_min_r. Qed.

Local Lemma generic_context_bounds o H :
  Forall (fun A => coherence_type_heads A <= 0 /\ levels A <= dim H) (generic_ctx o H).
Proof.
  unfold generic_ctx, generic_faces. apply Forall_app. split.
  - destruct (base_of H) as [[Xs Z]|]; [|constructor].
    apply Forall_forall. intros A inside. apply repeat_spec in inside as ->.
    split; apply Nat.le_0_l.
  - rewrite Forall_flat_map. apply Forall_forall. intros i _.
    assert (bound : coherence_type_heads (ty_of (upto i (generic o H))) <= 0 /\
                    levels (ty_of (upto i (generic o H))) <= dim H).
    { split.
      - apply ty_of_head_bound, upto_preserves_head_bound, generic_head_zero.
      - rewrite ty_of_levels, <- (generic_dim o H). apply upto_dim_le. }
    constructor; [exact bound|]. constructor; [exact bound|constructor].
Qed.

Local Lemma lowered_context_bounds i D acc n :
  Forall (fun A => coherence_type_heads A <= 0 /\ levels A <= n) D ->
  Forall (fun A => coherence_type_heads A <= 0 /\ levels A <= n) acc ->
  Forall (fun A => coherence_type_heads A <= 0 /\ levels A <= n) (tel_ctx_from i D acc).
Proof.
  intros all. induction all as [|A D [heads lev] _ IH] in i, acc |- *; intros already;
    cbn [tel_ctx_from]; [exact already|].
  apply IH. constructor; [|exact already].
  unfold lower_ty. split; [now apply ren_type_heads|now rewrite ren_levels].
Qed.

Local Lemma refl_head_bound n H u :
  2 + dim H <= n -> hom_head_bound n H -> coherence_term_heads u <= n ->
  coherence_term_heads (refl H u) <= n.
Proof.
  intros outer H_heads u_heads. unfold refl, over_generic, gencoh.
  change (Nat.max (coherence_template_rank
    (tel_ctx (generic_ctx 0 H ++ [ty_of (generic 0 H)]))
    (lower_ty (length (generic_ctx 0 H ++ [ty_of (generic 0 H)]))
      (eq_ (generic 0 H) (var (shape_size H)) (var (shape_size H)))))
    (list_head_bound coherence_term_heads (rev (shape_args H ++ [u]))) <= n).
  apply Nat.max_lub_iff. split.
  - assert (ctx : Forall (fun A => coherence_type_heads A <= 0 /\ levels A <= dim H)
       (tel_ctx (generic_ctx 0 H ++ [ty_of (generic 0 H)]))).
    { apply lowered_context_bounds; [|constructor].
      apply Forall_app. split; [apply generic_context_bounds|].
      constructor; [|constructor]. split.
      - apply ty_of_head_bound, generic_head_zero.
      - now rewrite ty_of_levels, generic_dim. }
    assert (annotations : list_head_bound coherence_type_heads
      (tel_ctx (generic_ctx 0 H ++ [ty_of (generic 0 H)])) <= 0).
    { apply list_head_bound_iff. eapply Forall_impl; [|exact ctx]. now intros A [heads _]. }
    assert (dimensions : list_head_bound levels
      (tel_ctx (generic_ctx 0 H ++ [ty_of (generic 0 H)])) <= dim H).
    { apply list_head_bound_iff. eapply Forall_impl; [|exact ctx]. now intros A [_ lev]. }
    unfold coherence_template_rank, coherence_annotation_rank. rewrite !Nat.max_lub_iff.
    assert (result_heads : coherence_type_heads
      (lower_ty (length (generic_ctx 0 H ++ [ty_of (generic 0 H)]))
        (eq_ (generic 0 H) (var (shape_size H)) (var (shape_size H)))) <= 0).
    { apply ren_type_heads. cbn [eq_ coherence_type_heads coherence_term_heads].
      rewrite Nat.max_0_r. apply ty_of_head_bound, generic_head_zero. }
    split; [lia|lia].
  - apply list_head_bound_iff, Forall_rev, Forall_app. split.
    + now apply shape_args_head_bound.
    + now constructor.
Qed.

Local Lemma refl_at_head_bound n g B u :
  2 + levels B <= n -> coherence_type_heads B <= n -> coherence_term_heads u <= n ->
  coherence_term_heads (refl_at g B u) <= n.
Proof.
  intros degrees types terms.
  assert (dimension : 2 + dim (view B) <= n) by now rewrite view_dimension.
  pose proof (view_head_bound n B types) as input.
  unfold refl_at. destruct (faces (view B)); now apply refl_head_bound.
Qed.

Local Lemma tyat_head_bound D c n :
  list_head_bound coherence_type_heads D <= n -> coherence_type_heads (tyat D c) <= n.
Proof.
  intro bound. unfold tyat. destruct (nth_error D c) as [A|] eqn:found; [|apply Nat.le_0_l].
  apply ren_type_heads. apply (bound_in_list _ _ A n bound). now apply nth_error_In in found.
Qed.

Local Lemma tyat_level_bound D c :
  levels (tyat D c) <= list_head_bound levels D.
Proof.
  unfold tyat. destruct (nth_error D c) as [A|] eqn:found; [|apply Nat.le_0_l].
  unfold wk_ty. rewrite ren_levels.
  apply (bound_in_list levels D A _ (Nat.le_refl _)). now apply nth_error_In in found.
Qed.

Local Lemma step_preserves_coherence_heads D st st' n :
  list_head_bound coherence_type_heads D <= n ->
  2 + list_head_bound levels D <= S n ->
  step D st st' -> (forall x, coherence_term_heads (kappa st x) <= n) ->
  forall x, coherence_term_heads (kappa st' x) <= n.
Proof.
  intros declarations dimensions move images.
  destruct move as [st c y u g B l r declared endpoint declaration ends misses highest order].
  assert (bound : coherence_type_heads (now D st c) <= n).
  { unfold now. apply coherence_substitute_type_heads; [now apply tyat_head_bound|exact images]. }
  rewrite declaration in bound. cbn [coherence_type_heads] in bound.
  apply Nat.max_lub_iff in bound as [base endpoints].
  apply Nat.max_lub_iff in endpoints as [left right].
  assert (end_bound : coherence_term_heads u <= n).
  { destruct ends as [[<- _]|[_ <-]]; assumption. }
  assert (degree : 2 + levels B <= n).
  { apply (f_equal levels) in declaration. unfold now in declaration.
    rewrite sub_levels in declaration. cbn [levels] in declaration.
    pose proof (tyat_level_bound D c). lia. }
  intros x. cbn [kappa]. apply coherence_substitute_term_heads; [apply images|].
  intros i. destruct (i =? y), (i =? c); try exact end_bound; try apply Nat.le_0_l.
  now apply refl_at_head_bound.
Qed.

Theorem steps_preserve_coherence_heads D st st' n :
  list_head_bound coherence_type_heads D <= n ->
  2 + list_head_bound levels D <= S n ->
  steps D st st' -> (forall x, coherence_term_heads (kappa st x) <= n) ->
  forall x, coherence_term_heads (kappa st' x) <= n.
Proof.
  intros declarations dimensions trace.
  induction trace as [st|st mid st' first tail IH]; intros images.
  - exact images.
  - apply IH. eapply step_preserves_coherence_heads; eassumption.
Qed.

Theorem contracted_type_heads_below_template D A st :
  steps D (State var (seq 0 (length D))) st ->
  coherence_type_heads (sub_ty (kappa st) A) < coherence_template_rank D A.
Proof.
  intro trace.
  set (rank := coherence_template_rank D A).
  assert (nested : S (Nat.max (list_head_bound coherence_type_heads D) (coherence_type_heads A)) <= rank).
  { unfold rank, coherence_template_rank, coherence_annotation_rank. apply Nat.le_max_l. }
  assert (geometry : 2 + list_head_bound levels D <= rank).
  { unfold rank, coherence_template_rank, coherence_annotation_rank. apply Nat.le_max_r. }
  assert (context_heads : list_head_bound coherence_type_heads D <= Nat.pred rank).
  { pose proof (Nat.le_max_l (list_head_bound coherence_type_heads D) (coherence_type_heads A)). lia. }
  assert (type_heads : coherence_type_heads A <= Nat.pred rank).
  { pose proof (Nat.le_max_r (list_head_bound coherence_type_heads D) (coherence_type_heads A)). lia. }
  assert (images : forall i, coherence_term_heads (kappa st i) <= Nat.pred rank).
  { apply (steps_preserve_coherence_heads D _ st _ context_heads ltac:(lia) trace).
    intros i. apply Nat.le_0_l. }
  pose proof (coherence_substitute_type_heads A (kappa st) (Nat.pred rank) type_heads images).
  lia.
Qed.

(* These are the calls of both [Decide.eval]/[Decide.one] and the declarative
   rules, allowing every raw contraction trace rather than a chosen path. *)
Inductive coherence_query_call : coherence_query -> coherence_query -> Prop :=
| eval_calls_contracted_type D A s st :
    steps D (State var (seq 0 (length D))) st ->
    coherence_query_call (eval_type (sub_ty (kappa st) A)) (eval_term (coh D A s))
| eval_calls_argument D A s i :
    coherence_query_call (eval_term (nth i s (var 0))) (eval_term (coh D A s))
| one_calls_left k g A t u :
    coherence_query_call (eval_term t) (eval_type (cell k g A t u))
| one_calls_right k g A t u :
    coherence_query_call (eval_term u) (eval_type (cell k g A t u)).

Definition coherence_rank_lt (a b : nat * nat) : Prop :=
  fst a < fst b \/ (fst a = fst b /\ snd a < snd b).

Theorem coherence_query_call_decreases from to :
  coherence_query_call from to ->
  coherence_rank_lt (coherence_query_rank from) (coherence_query_rank to).
Proof.
  intros call. destruct call as [D A s st trace | D A s i | k g A t u | k g A t u];
    unfold coherence_rank_lt, coherence_query_rank; cbn [fst snd].
  - left. apply (Nat.lt_le_trans _ (coherence_template_rank D A)).
    + now apply contracted_type_heads_below_template.
    + apply Nat.le_max_l.
  - assert (heads : coherence_term_heads (nth i s (var 0)) <= list_head_bound coherence_term_heads s).
    { destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
      - apply (bound_in_list _ _ _ _ (Nat.le_refl _)), nth_In, inside.
      - rewrite nth_overflow by exact outside. apply Nat.le_0_l. }
    assert (depth : coherence_term_depth (nth i s (var 0)) <= list_head_bound coherence_term_depth s).
    { destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
      - apply (bound_in_list _ _ _ _ (Nat.le_refl _)), nth_In, inside.
      - rewrite nth_overflow by exact outside. apply Nat.le_0_l. }
    cbn [coherence_term_heads coherence_term_depth]. fold (coherence_template_rank D A).
    pose proof (Nat.le_max_r (coherence_template_rank D A) (list_head_bound coherence_term_heads s)).
    lia.
  - cbn [coherence_type_heads coherence_type_depth].
    pose proof (Nat.le_max_l (coherence_term_depth t) (coherence_term_depth u)).
    pose proof (Nat.le_max_l (coherence_term_heads t) (coherence_term_heads u)).
    pose proof (Nat.le_max_r (coherence_type_heads A)
      (Nat.max (coherence_term_heads t) (coherence_term_heads u))).
    lia.
  - cbn [coherence_type_heads coherence_type_depth].
    pose proof (Nat.le_max_r (coherence_term_depth t) (coherence_term_depth u)).
    pose proof (Nat.le_max_r (coherence_term_heads t) (coherence_term_heads u)).
    pose proof (Nat.le_max_r (coherence_type_heads A)
      (Nat.max (coherence_term_heads t) (coherence_term_heads u))).
    lia.
Qed.

Local Lemma coherence_rank_wf : well_founded coherence_rank_lt.
Proof.
  intros [h s]. revert s.
  induction h as [h primary] using lt_wf_ind.
  intros s. induction s as [s secondary] using lt_wf_ind.
  constructor. intros [h' s'] [lower|[same smaller]]; cbn [fst snd] in *.
  - now apply primary.
  - subst h'. now apply secondary.
Qed.

Theorem coherence_query_call_wf : well_founded coherence_query_call.
Proof.
  eapply wf_incl.
  - exact coherence_query_call_decreases.
  - apply wf_inverse_image, coherence_rank_wf.
Qed.

Lemma coherence_children_sound outcomes :
  (forall D st, In st (outcomes D) -> steps D (State var (seq 0 (length D))) st) ->
  forall q child, In child (coherence_children outcomes q) -> coherence_query_call child q.
Proof.
  intros traces [t|A] child.
  - destruct t as [x|D A s| | | | | | | |]; cbn [coherence_children]; try contradiction.
    intros [contraction|argument]%in_app_or.
    + apply in_map_iff in contraction as (st & <- & found).
      now apply eval_calls_contracted_type, traces.
    + apply in_map_iff in argument as (u & <- & [<-|inside]).
      * replace (var 0) with (nth (length s) s (var 0)) by (apply nth_overflow; lia).
        apply eval_calls_argument.
      * destruct (In_nth _ _ (var 0) inside) as (i & _ & <-). apply eval_calls_argument.
  - destruct A; cbn [coherence_children]; try contradiction.
    intros [<-|[<-|[]]]; constructor.
Qed.

Lemma coherence_children_contracted outcomes D A s st :
  In st (outcomes D) ->
  In (eval_type (sub_ty (kappa st) A)) (coherence_children outcomes (eval_term (coh D A s))).
Proof. intros inside. apply in_or_app. left. apply in_map_iff. now exists st. Qed.

Lemma coherence_children_argument outcomes D A s i :
  In (eval_term (nth i s (var 0))) (coherence_children outcomes (eval_term (coh D A s))).
Proof.
  apply in_or_app. right. apply in_map.
  destruct (Nat.lt_ge_cases i (length s)) as [inside|outside].
  - right. now apply nth_In.
  - rewrite nth_overflow by exact outside. now left.
Qed.

(* One more unit of fuel covers the current query. Its children all fit
   in the remaining fuel, even when their syntax grew after contraction. *)
Fixpoint coherence_fuel_covers outcomes fuel (q : coherence_query) : Prop :=
  match fuel with
  | 0 => False
  | S smaller => Forall (coherence_fuel_covers outcomes smaller) (coherence_children outcomes q)
  end.

Lemma coherence_fuel_covers_monotone outcomes fuel larger q :
  fuel <= larger -> coherence_fuel_covers outcomes fuel q ->
  coherence_fuel_covers outcomes larger q.
Proof.
  induction fuel as [|fuel IH] in larger, q |- *; [now intros _ []|].
  destruct larger as [|larger]; [lia|].
  intros fits covered. cbn [coherence_fuel_covers] in *.
  eapply Forall_impl; [|exact covered].
  intros child proven. apply IH; [lia|exact proven].
Qed.

Local Lemma coherence_size_budget_covers outcomes limit previous size :
  (forall q child, In child (coherence_children outcomes q) -> coherence_query_call child q) ->
  (forall child, fst (coherence_query_rank child) < limit ->
    coherence_fuel_covers outcomes (previous child) child) ->
  forall q, fst (coherence_query_rank q) <= limit ->
  snd (coherence_query_rank q) < size ->
  coherence_fuel_covers outcomes (coherence_fuel_by_size outcomes limit previous size q) q.
Proof.
  intros calls previous_covers. induction size as [|size IH]; intros q head_size body_size; [lia|].
  cbn [coherence_fuel_by_size coherence_fuel_covers]. apply Forall_forall. intros child inside.
  set (fuel_for := fun next =>
    if fst (coherence_query_rank next) <? limit then previous next
    else coherence_fuel_by_size outcomes limit previous size next).
  apply (coherence_fuel_covers_monotone outcomes (fuel_for child)).
  { apply (bound_in_list fuel_for _ _ _ (Nat.le_refl _)), inside. }
  unfold fuel_for. destruct (Nat.ltb_spec (fst (coherence_query_rank child)) limit) as [lower|at_limit].
  - now apply previous_covers.
  - pose proof (coherence_query_call_decreases child q (calls q child inside)) as [earlier|[same smaller]].
    + lia.
    + apply IH; lia.
Qed.

Theorem coherence_fuel_covers_all_outcomes outcomes q :
  (forall D st, In st (outcomes D) -> steps D (State var (seq 0 (length D))) st) ->
  coherence_fuel_covers outcomes (coherence_fuel outcomes q) q.
Proof.
  intro traces. unfold coherence_fuel.
  assert (enough : forall limit query, fst (coherence_query_rank query) < limit ->
    coherence_fuel_covers outcomes (coherence_fuel_by_rank outcomes limit query) query).
  { induction limit as [|limit IH]; intros query fits; [lia|].
    cbn [coherence_fuel_by_rank].
    apply coherence_size_budget_covers; [now apply coherence_children_sound|exact IH|lia|lia]. }
  apply enough. lia.
Qed.

Theorem eval_one_stable_with_covered_fuel outcomes :
  (forall D st, contract D = Some st -> In st (outcomes D)) ->
  forall fuel,
  (forall D xs t larger, fuel <= larger -> coherence_fuel_covers outcomes fuel (eval_term t) ->
    eval fuel D xs t = eval larger D xs t) /\
  (forall D xs A larger, fuel <= larger -> coherence_fuel_covers outcomes fuel (eval_type A) ->
    one fuel D xs A = one larger D xs A).
Proof.
  intros includes_chosen fuel. induction fuel as [|fuel [eval_smaller one_smaller]].
  - split; now intros D xs data larger fits [].
  - split.
    + intros D xs t [|larger] fits covered; [lia|].
      destruct t as [x|Θ A s| | | | | | | |]; cbn [eval]; try reflexivity.
      destruct (contract Θ) as [st|] eqn:contracted; [|reflexivity].
      destruct (pasting_b (now Θ st) (rest st)); [|reflexivity].
      cbn [coherence_fuel_covers] in covered. rewrite Forall_forall in covered.
      assert (head_covered : coherence_fuel_covers outcomes fuel
        (eval_type (sub_ty (kappa st) A))).
      { apply covered, coherence_children_contracted. now apply includes_chosen. }
      rewrite (one_smaller _ _ _ larger ltac:(lia) head_covered).
      destruct (one larger (now Θ st) (rest st) (sub_ty (kappa st) A)); [|reflexivity].
      assert (args_same : map (fun x =>
        if mem x (rest st) then eval fuel D xs (nth x s (var 0)) else Some [])
        (seq 0 (length Θ)) = map (fun x =>
          if mem x (rest st) then eval larger D xs (nth x s (var 0)) else Some [])
          (seq 0 (length Θ))).
      { apply map_ext. intros i. destruct (mem i (rest st)); [|reflexivity].
        apply eval_smaller; [lia|]. apply covered, coherence_children_argument. }
      now rewrite args_same.
    + intros D xs A [|larger] fits covered; [lia|].
      destruct A as [|Xs Z|k g A t u]; cbn [one]; try reflexivity.
      cbn [coherence_fuel_covers coherence_children] in covered.
      rewrite !Forall_cons_iff in covered. destruct covered as [left [right _]].
      now rewrite (eval_smaller D xs t larger ltac:(lia) left),
        (eval_smaller D xs u larger ltac:(lia) right).
Qed.
