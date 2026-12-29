(* Transport of endpoint dependency closure from the original context. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionRank ContractionNameSupport ContractionTrace
  Substitution TypingScope.

Definition original_dependencies D x := ty_names (length D) (tyat D x).

Definition original_endpoint_closure D : Prop :=
  forall c g B l r,
  tyat D c = cell Eq g B l r ->
  dependency_closed (original_dependencies D) (endpoint_support D B l) /\
  dependency_closed (original_dependencies D) (endpoint_support D B r).

Definition image_names n (f : nat -> tm) names := flat_map (fun i => tm_names n (f i)) names.

Local Lemma image_names_incl n f X Y :
  List.incl X Y -> List.incl (image_names n f X) (image_names n f Y).
Proof.
  intros included x image. apply in_flat_map in image as (i & in_X & occurs).
  apply in_flat_map. exists i. now split; [apply included|].
Qed.

Lemma support_after_substitution D B u f :
  scoped_ty (length D) B ->
  scoped_tm (length D) u ->
  forall x,
  In x (endpoint_support D (sub_ty f B) (sub f u)) <->
  In x (image_names (length D) f (endpoint_support D B u)).
Proof.
  intros base term x. unfold image_names, endpoint_support.
  rewrite flat_map_app, !in_app_iff.
  split; intros [used|used].
  - left. exact (names_after_type_substitution _ _ _ _ base _ used).
  - right. exact (names_after_term_substitution _ _ _ _ term _ used).
  - left. exact (type_substitution_uses_image_names _ _ _ _ _ used).
  - right. exact (term_substitution_uses_image_names _ _ _ _ _ used).
Qed.

Lemma contraction_endpoint_image_support D st A t i :
  scoped_ctx 0 D ->
  scoped_ty (length D) A ->
  scoped_tm (length D) t ->
  dependency_closed (original_dependencies D) (endpoint_support D A t) ->
  In i (endpoint_support D A t) ->
  List.incl (endpoint_support D (now D st i) (kappa st i))
    (endpoint_support D (sub_ty (kappa st) A) (sub (kappa st) t)).
Proof.
  intros ctx base term closed used x occurs.
  apply (Logic.proj2 (support_after_substitution D A t _ base term x)).
  apply in_app_or in occurs as [in_type|in_image].
  - unfold now in in_type.
    apply (names_after_type_substitution (length D)) in in_type; [|now apply tyat_scoped].
    apply in_flat_map in in_type as (dep & depends & image).
    apply in_flat_map. exists dep. split; [exact (closed i used dep depends)|exact image].
  - apply in_flat_map. now exists i.
Qed.

Local Lemma image_names_compose n f g W :
  (forall i, In i W -> scoped_tm n (f i)) ->
  forall x, In x (image_names n (compose_sub f g) W) <->
    In x (image_names n g (image_names n f W)).
Proof.
  intros scope x. unfold image_names.
  split; intro used.
  - apply in_flat_map in used as (i & inside & occurs).
    unfold compose_sub in occurs.
    apply (names_after_term_substitution n) in occurs; [|now apply scope].
    apply in_flat_map in occurs as (j & in_first & in_second).
    apply in_flat_map. exists j. split; [|exact in_second].
    apply in_flat_map. now exists i.
  - apply in_flat_map in used as (j & in_first & in_second).
    apply in_flat_map in in_first as (i & inside & occurs).
    apply in_flat_map. exists i. split; [exact inside|].
    unfold compose_sub. apply (term_substitution_uses_image_names n).
    apply in_flat_map. now exists j.
Qed.

Local Definition image_closure D st :=
  forall W, List.incl W (seq 0 (length D)) ->
  dependency_closed (original_dependencies D) W ->
  dependency_closed (current_dependencies D st) (image_names (length D) (kappa st) W).

Local Lemma image_closure_initial D :
  image_closure D (State var (seq 0 (length D))).
Proof.
  intros W bounds closed x used dep in_type.
  apply in_flat_map in used as (i & inside & occurs).
  apply variable_names in occurs. destruct occurs as [->|[]].
  unfold current_dependencies, now in in_type. cbn [kappa] in in_type.
  rewrite (sub_ty_identity _ var (fun _ => eq_refl)) in in_type.
  pose proof (closed _ inside _ in_type) as in_W.
  apply in_flat_map. exists dep. split; [exact in_W|].
  apply endpoint_variable_name. apply bounds, in_seq in in_W. lia.
Qed.

Lemma support_within_context D B t :
  List.incl (endpoint_support D B t) (seq 0 (length D)).
Proof.
  intros i used. unfold endpoint_support in used.
  apply in_app_or in used as [used|used]; now apply filter_In in used as [inside _].
Qed.

Local Lemma transported_selected_endpoint D st c y g B l r u :
  scoped_ctx 0 D ->
  original_endpoint_closure D ->
  image_closure D st ->
  now D st c = cell Eq g B l r ->
  ((l = u /\ r = var y) \/ (l = var y /\ r = u)) ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u).
Proof.
  intros scope original images declaration orient.
  pose proof (tyat_scoped D c scope) as original_scope.
  unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A a b] eqn:source; try discriminate.
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) a) (sub (kappa st) b) =
    cell Eq g B l r) in declaration.
  injection declaration as _ <- <- <-.
  destruct original_scope as [base_scope [left_scope right_scope]].
  assert (transfer : forall t, scoped_tm (length D) t ->
    dependency_closed (original_dependencies D) (endpoint_support D A t) ->
    dependency_closed (current_dependencies D st)
      (endpoint_support D (sub_ty (kappa st) A) (sub (kappa st) t))).
  { intros t term closed x used dep depends.
    apply (Logic.proj2 (support_after_substitution D A t _ base_scope term dep)).
    apply (images _ (support_within_context D A t) closed x); [|exact depends].
    now apply (Logic.proj1 (support_after_substitution D A t _ base_scope term x)). }
  destruct orient as [[<- _]|[_ <-]]; apply transfer; try assumption;
    exact ltac:(pose proof (original _ _ _ _ _ source); tauto).
Qed.

Lemma replacement_fixes_surviving_name c y g B u x :
  x <> c -> x <> y -> contraction_update c y g B u x = var x.
Proof.
  intros not_cell not_endpoint. unfold contraction_update.
  now rewrite (Logic.proj2 (Nat.eqb_neq x c) not_cell),
    (Logic.proj2 (Nat.eqb_neq x y) not_endpoint).
Qed.

Lemma surviving_support_image D st c y g B u W :
  let f := contraction_update c y g B u in
  dependency_closed (current_dependencies D st) W ->
  now D st y = B ->
  ~ In y (endpoint_support D B u) ->
  ~ In c (endpoint_support D B u) ->
  In y W ->
  List.incl (endpoint_support D B u) (image_names (length D) f W).
Proof.
  intros f closed y_type no_y no_c has_y x relevant.
  apply in_flat_map. apply in_app_or in relevant as [in_base|in_term].
  - exists x. split.
    + apply (closed y has_y). unfold current_dependencies. now rewrite y_type.
    + assert (in_support : In x (endpoint_support D B u)) by (apply in_or_app; now left).
      unfold f. rewrite replacement_fixes_surviving_name.
      * apply endpoint_variable_name. apply support_within_context, in_seq in in_support. lia.
      * intros ->. exact (no_c in_support).
      * intros ->. exact (no_y in_support).
  - exists y. split; [exact has_y|].
    unfold f, contraction_update. now rewrite Nat.eqb_refl.
Qed.

Local Lemma closure_after_replacement D st c y g B u W :
  let f := contraction_update c y g B u in
  let next := State (compose_sub (kappa st) f) (without c y (rest st)) in
  scoped_ctx 0 D ->
  scoped_state D st ->
  dependency_closed (current_dependencies D st) W ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u) ->
  now D st y = B ->
  In y (current_dependencies D st c) ->
  ~ In y (endpoint_support D B u) ->
  ~ In c (endpoint_support D B u) ->
  dependency_closed (current_dependencies D next) (image_names (length D) f W).
Proof.
  intros f next scope images closed_W closed_V y_type c_uses_y no_y no_c x used d depends.
  unfold current_dependencies, now, next in depends. cbn [kappa] in depends.
  rewrite <- (sub_ty_comp _ _ _ (compose_sub (kappa st) f)) in depends by reflexivity.
  fold (now D st x) in depends.
  apply (names_after_type_substitution (length D)) in depends; [|now apply now_scoped].
  apply in_flat_map in depends as (z & dep_x & dep_image).
  assert (via_endpoint : In y W -> In x (endpoint_support D B u) ->
    In d (image_names (length D) f W)).
  { intros has_y x_in_V.
    apply (surviving_support_image D st c y g B u W closed_W y_type no_y no_c has_y).
    assert (z_in_V : In z (endpoint_support D B u)) by (exact (closed_V _ x_in_V _ dep_x)).
    unfold f in dep_image. rewrite replacement_fixes_surviving_name in dep_image.
    - apply variable_names in dep_image. destruct dep_image as [<-|[]]. exact z_in_V.
    - intros ->. exact (no_c z_in_V).
    - intros ->. exact (no_y z_in_V). }
  apply in_flat_map in used as (i & in_W & x_image).
  unfold f, contraction_update in x_image.
  destruct (i =? y) eqn:is_endpoint.
  - apply Nat.eqb_eq in is_endpoint as ->.
    apply via_endpoint; [exact in_W|apply in_or_app; now right].
  - destruct (i =? c) eqn:is_cell.
    + apply Nat.eqb_eq in is_cell as ->.
      apply via_endpoint; [exact (closed_W _ in_W _ c_uses_y)|now apply reflexivity_names in x_image].
    + apply variable_names in x_image. destruct x_image as [->|[]].
      apply in_flat_map. exists z. split; [exact (closed_W _ in_W _ dep_x)|exact dep_image].
Qed.

Local Lemma image_closure_step D st c y g B u :
  scoped_ctx 0 D ->
  scoped_state D st ->
  image_closure D st ->
  dependency_closed (current_dependencies D st) (endpoint_support D B u) ->
  now D st y = B ->
  In y (current_dependencies D st c) ->
  ~ In y (endpoint_support D B u) ->
  ~ In c (endpoint_support D B u) ->
  image_closure D
    (State (compose_sub (kappa st) (contraction_update c y g B u)) (without c y (rest st))).
Proof.
  intros scope states images closed_V y_type c_uses_y no_y no_c W bounds closed_W x used d depends.
  assert (images_scoped : forall i, In i W -> scoped_tm (length D) (kappa st i)).
  { intros i inside. apply states. apply bounds, in_seq in inside. lia. }
  apply (Logic.proj2 (image_names_compose _ (kappa st) _ W images_scoped d)).
  eapply closure_after_replacement; try eassumption.
  - exact (images _ bounds closed_W).
  - exact (Logic.proj1 (image_names_compose _ (kappa st) _ W images_scoped x) used).
Qed.

Local Lemma contraction_image_closure Σ D finish :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  original_endpoint_closure D ->
  steps D (State var (seq 0 (length D))) finish ->
  image_closure D finish.
Proof.
  intros registry typed original path.
  pose proof (checked_context_scope Σ registry D typed) as ctx.
  assert (image_closures : forall first last, steps D first last ->
    steps D (State var (seq 0 (length D))) first ->
    scoped_state D first ->
    (exists rank, dependency_rank (current_dependencies D first) (rest first) rank) ->
    image_closure D first ->
    image_closure D last).
  { intros first last run. induction run as [st|st middle out next tail IH]; [tauto|].
    intros prefix states [rank deps_rank] images.
    apply IH.
    - eapply append_steps; [exact prefix|exact (steps_one D _ _ _ next (steps_none D _))].
    - destruct next as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
      exact (scoped_state_step D st c y g B l r u ctx states declaration ends).
    - destruct next as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
      pose proof (transported_selected_endpoint D st c y g B l r u ctx original images
        declaration ends) as closed.
      exact (Logic.proj1 (ranked_step_preservation Σ D st c y g B l r u rank
        typed ctx prefix states c_here y_here declaration ends absent deps_rank closed)).
    - destruct next as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
      pose proof (transported_selected_endpoint D st c y g B l r u ctx original images
        declaration ends) as closed.
      destruct (ranked_endpoint_removal Σ D st c y g B l r u rank typed ctx prefix states
        y_here declaration ends absent deps_rank closed) as (y_type & uses_y & no_y & no_c).
      exact (image_closure_step D st c y g B u ctx states images closed y_type uses_y no_y no_c). }
  eapply image_closures; [exact path|apply steps_none|exact (fun _ within => within)| |apply image_closure_initial].
  exists (fun x => length D - x). apply dependency_base_rank.
Qed.

Lemma contraction_endpoint_support_closed Σ D st A t :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  original_endpoint_closure D ->
  steps D (State var (seq 0 (length D))) st ->
  scoped_ty (length D) A ->
  scoped_tm (length D) t ->
  dependency_closed (original_dependencies D) (endpoint_support D A t) ->
  dependency_closed (current_dependencies D st)
    (endpoint_support D (sub_ty (kappa st) A) (sub (kappa st) t)).
Proof.
  intros checked typed original path base term closed x used d depends.
  apply (Logic.proj2 (support_after_substitution D A t _ base term d)).
  eapply (contraction_image_closure Σ D st checked typed original path);
    [apply support_within_context|exact closed| |exact depends].
  now apply (Logic.proj1 (support_after_substitution D A t _ base term x)).
Qed.

Theorem ranked_closure_from_original_endpoints Σ D :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  original_endpoint_closure D ->
  ranked_endpoint_closure D.
Proof.
  intros checked typed original st c y g B l r u rank path states deps_rank c_here y_here declaration ends absent.
  eapply transported_selected_endpoint; try eassumption.
  - exact (checked_context_scope Σ checked D typed).
  - exact (contraction_image_closure Σ D st checked typed original path).
Qed.

Corollary well_formed_contractions_agree_from_original_endpoints Σ D s t :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  original_endpoint_closure D ->
  ct D s -> ct D t ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros registry typed original.
  apply (well_formed_contractions_agree_from_endpoint_closure Σ D s t registry typed).
  exact (ranked_closure_from_original_endpoints Σ D registry typed original).
Qed.
