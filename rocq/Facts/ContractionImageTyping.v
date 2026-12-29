(* Local typing of contraction images over an assignment on their support. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionCompactContext ContractionCompactTyping
  ContractionEndpointClosure ContractionJoining ContractionNameSupport ContractionPastingOrder
  ContractionRank ContractionReflexivity ContractionSurvivorSupport ContractionTrace
  ContractionTypedAgreement ContractionTypedSupport Presupposition Substitution TypingScope.

(* This action only concerns a declared endpoint and the images of the
   original names that its term and type use. *)
Definition declaration_endpoint_action Σ D : Prop :=
  forall Γ f c g A l r t,
    derivable Σ (j_ctx D) -> derivable Σ (j_ctx Γ) ->
    tyat D c = cell Eq g A l r -> (t = l \/ t = r) ->
    (forall i, In i (endpoint_support D A t) ->
      derivable Σ (j_tm Γ (f i) (sub_ty f (tyat D i)))) ->
    derivable Σ (j_ty Γ (cell Eq g (sub_ty f A) (sub f t) (sub f t))).

Local Definition supported_image_typing Σ D st : Prop :=
  forall Γ (f : nat -> tm) V,
    derivable Σ (j_ctx Γ) ->
    (forall d, In d V ->
      derivable Σ (j_tm Γ (f d) (sub_ty f (now D st d)))) ->
    forall i, i < length D ->
      List.incl (endpoint_support D (now D st i) (kappa st i)) V ->
      derivable Σ (j_tm Γ (sub f (kappa st i)) (sub_ty f (now D st i))).

Local Lemma supported_image_typing_initial Σ D :
  supported_image_typing Σ D (State var (seq 0 (length D))).
Proof.
  intros Γ f V formed assignment i bound used.
  apply assignment, used, in_or_app. right. now apply endpoint_variable_name.
Qed.

Local Lemma selected_endpoint_typed Σ D st Γ f c g B l r u :
  declaration_endpoint_action Σ D ->
  original_endpoint_closure D ->
  scoped_ctx 0 D ->
  derivable Σ (j_ctx D) -> derivable Σ (j_ctx Γ) ->
  supported_image_typing Σ D st ->
  now D st c = cell Eq g B l r ->
  (l = u \/ r = u) ->
  (forall i, In i (endpoint_support D B u) ->
    derivable Σ (j_tm Γ (f i) (sub_ty f (now D st i)))) ->
  derivable Σ (j_ty Γ (cell Eq g (sub_ty f B) (sub f u) (sub f u))).
Proof.
  intros transport original ctx formed target images declaration end_used assignment.
  pose proof (tyat_scoped D c ctx) as original_scope.
  unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A t v] eqn:source; try discriminate.
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) v) =
    cell Eq g B l r) in declaration.
  injection declaration as <- <- <- <-.
  destruct original_scope as [A_scope [t_scope v_scope]].
  assert (endpoint : forall a, a = t \/ a = v -> sub (kappa st) a = u ->
    derivable Σ (j_ty Γ
      (cell Eq h (sub_ty f (sub_ty (kappa st) A)) (sub f (sub (kappa st) a)) (sub f (sub (kappa st) a))))).
  { intros a chosen image. pose proof (original _ _ _ _ _ source) as closed.
    assert (support : dependency_closed (original_dependencies D) (endpoint_support D A a)).
    { destruct chosen as [-> | ->]; tauto. }
    assert (scope : scoped_tm (length D) a) by (destruct chosen as [-> | ->]; assumption).
    rewrite (sub_ty_comp _ _ _ (compose_sub (kappa st) f)) by reflexivity.
    rewrite (sub_tm_comp _ _ _ (compose_sub (kappa st) f)) by reflexivity.
    apply (transport Γ _ c h A t v a formed target source chosen).
    intros i used. unfold compose_sub.
    rewrite <- (sub_ty_comp _ _ _ (compose_sub (kappa st) f)) by reflexivity.
    apply (images Γ f (endpoint_support D (sub_ty (kappa st) A) (sub (kappa st) a)) target).
    - now rewrite image.
    - apply support_within_context, in_seq in used. lia.
    - exact (contraction_endpoint_image_support D st A a i ctx A_scope scope support used). }
  destruct end_used as [<- | <-]; apply endpoint; auto.
Qed.

(* Pull the assignment back along the step. If the old image uses either
   removed name, its closed support supplies the whole selected endpoint. *)
Local Lemma supported_image_typing_step Σ D st next :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  declaration_endpoint_action Σ D ->
  steps D (State var (seq 0 (length D))) st ->
  step D st next ->
  supported_image_typing Σ D st -> supported_image_typing Σ D next.
Proof.
  intros checked formed transport prefix taken previous.
  destruct taken as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
  set (update := contraction_update c y g B u).
  set (next := State (compose_sub (kappa st) update) (without c y (rest st))).
  intros Γ f V target assignment i bound included.
  change (List.incl (endpoint_support D (now D next i) (kappa next i)) V) in included.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  pose proof (formed_contraction_endpoint_closure Σ D checked formed) as endpoint_closed.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx endpoint_closed prefix)
    as [scope [rank ranked]].
  pose proof (endpoint_closed _ _ _ _ _ _ _ _ _ prefix scope ranked c_here y_here declaration ends absent)
    as closed.
  destruct (ranked_endpoint_removal Σ D st c y g B l r u rank formed ctx prefix scope
    y_here declaration ends absent ranked closed) as (y_type & c_uses_y & no_y & no_c).
  pose proof (ranked_step_preservation Σ D st c y g B l r u rank formed ctx prefix scope
    c_here y_here declaration ends absent ranked closed) as (_ & _ & fixed_u & fixed_B).
  fold update in fixed_u, fixed_B.
  assert (fixed_name : forall d, d <> c -> d <> y -> update d = var d).
  { exact (replacement_fixes_surviving_name c y g B u). }
  assert (distinct : c <> y).
  { eapply contraction_end_distinct; [exact formed|exact prefix|exact declaration|tauto]. }
  assert (after_type : forall d, now D next d = sub_ty update (now D st d)).
  { intros d. unfold now at 1. cbn [next kappa].
    rewrite <- (sub_ty_comp _ _ _ (compose_sub (kappa st) update)) by reflexivity. reflexivity. }
  set (W := endpoint_support D (now D st i) (kappa st i)).
  assert (W_closed : dependency_closed (current_dependencies D st) W)
    by (exact (formed_contraction_image_support_closed Σ D st i checked formed prefix bound)).
  assert (after_support : List.incl (image_names (length D) update W) V).
  { intros d occurs. apply included. rewrite after_type.
    change (In d (endpoint_support D (sub_ty update (now D st i)) (sub update (kappa st i)))).
    apply (Logic.proj2 (support_after_substitution D _ _ update
      (now_scoped D st i ctx scope) (scope i bound) d)).
    exact occurs. }
  assert (old_type_fixed : forall d, In d (endpoint_support D B u) -> now D next d = now D st d).
  { intros d endpoint_name. rewrite after_type.
    transitivity (sub_ty var (now D st d)); [|now apply sub_ty_identity].
    apply (substitute_agree_on_ty_names (length D)); [now apply now_scoped|].
    intros e dependency. apply (closed d endpoint_name) in dependency.
    apply fixed_name; [intros ->; contradiction|intros ->; contradiction]. }
  assert (endpoint_typed : In y W ->
    derivable Σ (j_ty Γ (cell Eq g (sub_ty f B) (sub f u) (sub f u)))).
  { intros y_used.
    apply (selected_endpoint_typed Σ D st Γ f c g B l r u transport
      (formed_original_endpoint_closure Σ D checked formed) ctx formed target previous declaration);
      [tauto|].
    intros d endpoint_name.
    rewrite <- (old_type_fixed d endpoint_name).
    apply assignment, after_support.
    exact (surviving_support_image D st c y g B u W W_closed y_type no_y no_c y_used d endpoint_name). }
  assert (pullback : forall d, In d W ->
    derivable Σ (j_tm Γ (compose_sub update f d) (sub_ty (compose_sub update f) (now D st d)))).
  { intros d used. rewrite <- (sub_ty_comp _ _ _ (compose_sub update f)) by reflexivity.
    rewrite <- after_type. unfold compose_sub.
    destruct (Nat.eq_dec d y) as [->|different_y].
    - rewrite after_type, y_type, fixed_B.
      unfold update, contraction_update. rewrite Nat.eqb_refl.
      exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ (endpoint_typed used))).
    - destruct (Nat.eq_dec d c) as [->|different_c].
      + assert (y_used : In y W) by (exact (W_closed c used y c_uses_y)).
        assert (at_y : update y = u).
        { unfold update, contraction_update. now rewrite Nat.eqb_refl. }
        assert (at_c : update c = refl_at g B u).
        { unfold update, contraction_update.
          now rewrite (Logic.proj2 (Nat.eqb_neq _ _) distinct), Nat.eqb_refl. }
        rewrite after_type, declaration, at_c, subst_refl_at.
        change (derivable Σ (j_tm Γ (refl_at g (sub_ty f B) (sub f u))
          (cell Eq g (sub_ty f (sub_ty update B)) (sub f (sub update l)) (sub f (sub update r))))).
        rewrite fixed_B.
        destruct ends as [[-> ->]|[-> ->]];
          rewrite fixed_u; change (sub update (var y)) with (update y);
          rewrite at_y; apply (refl_at_typed Σ Γ _ _ _ _ (endpoint_typed y_used)).
      + rewrite (fixed_name d different_c different_y).
        apply assignment, after_support.
        apply in_flat_map. exists d. split; [exact used|].
        rewrite (fixed_name d different_c different_y).
        apply endpoint_variable_name. apply support_within_context, in_seq in used. lia. }
  pose proof (previous Γ (compose_sub update f) W target pullback i bound (fun d used => used)) as typed.
  rewrite <- (sub_tm_comp _ _ _ (compose_sub update f)) in typed by reflexivity.
  rewrite <- (sub_ty_comp _ _ _ (compose_sub update f)) in typed by reflexivity.
  change (derivable Σ (j_tm Γ (sub f (kappa next i)) (sub_ty f (now D next i)))).
  now rewrite after_type.
Qed.

Local Lemma supported_image_typing_run Σ D st :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  declaration_endpoint_action Σ D ->
  steps D (State var (seq 0 (length D))) st ->
  supported_image_typing Σ D st.
Proof.
  intros checked formed transport run.
  assert (preserved : forall start finish, steps D start finish ->
    steps D (State var (seq 0 (length D))) start ->
    supported_image_typing Σ D start -> supported_image_typing Σ D finish).
  { intros start finish path. induction path as [s|s middle out next later IH]; [tauto|].
    intros prefix typed. apply IH.
    - eapply append_steps; [exact prefix|].
      exact (steps_one D s middle middle next (steps_none D middle)).
    - exact (supported_image_typing_step Σ D s middle checked formed transport prefix next typed). }
  apply (preserved _ _ run (steps_none D _)).
  apply supported_image_typing_initial.
Qed.

Theorem partial_contraction_compact_images_from_endpoint_action Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  declaration_endpoint_action Σ D ->
  steps D (State var (seq 0 (length D))) st ->
  Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  derivable Σ (j_ctx (compact_context D st names)) ->
  forall i, i < length D ->
  derivable Σ (j_tm (compact_context D st names)
    (sub (compact_name names) (kappa st i)) (sub_ty (compact_name names) (now D st i))).
Proof.
  intros checked formed transport run reorder order target i bound.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  pose proof (formed_contraction_endpoint_closure Σ D checked formed) as closed.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx closed run) as [scope _].
  pose proof (survivor_support_from_endpoint_closure Σ D st checked formed closed run) as support.
  apply (supported_image_typing_run Σ D st checked formed transport run
    (compact_context D st names) (compact_name names) names target).
  - intros d present.
    apply ContractionCompactTyping.compact_variable_typable; try assumption.
    apply (Permutation_NoDup reorder).
    exact (Logic.proj1 (ContractionChecks.steps_rest D _ _ run (seq_NoDup (length D) 0))).
  - exact bound.
  - intros d used. apply (Permutation_in d reorder).
    apply in_app_or in used as [in_type|in_image]; [|exact (support i bound d in_image)].
    unfold now in in_type.
    apply (names_after_type_substitution (length D)) in in_type; [|now apply tyat_scoped].
    apply in_flat_map in in_type as (j & earlier & occurrence).
    exact (support j (ty_name_bound _ _ _ earlier) d occurrence).
Qed.

Theorem formed_contraction_compact_substitution_from_endpoint_action Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  declaration_endpoint_action Σ D ->
  ct D st -> Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed transport contracted reorder order.
  apply (compact_substitution_from_nonvariable_images Σ D st names checked formed contracted reorder order).
  intros i bound _.
  apply (partial_contraction_compact_images_from_endpoint_action Σ D st names checked formed transport
    (Logic.proj1 (Logic.proj1 contracted)) reorder order); [|exact bound].
  exact (formed_contraction_compact_target Σ D st names checked formed contracted reorder order).
Qed.

Corollary contraction_pasting_substitution_from_endpoint_action Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  declaration_endpoint_action Σ D ->
  contracts D st -> planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed transport contracted tree used names.
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  apply (formed_contraction_compact_substitution_from_endpoint_action Σ D st names
    checked formed transport); [|exact reorder|exact order].
  split; [exact contracted|]. exists T. now split.
Qed.
