(* Kernel chains after contraction, when the moved syntax is operation-free. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionCompactContext ContractionCompactTyping
  ContractionPastingOrder FiniteSubstitution Presupposition ReflexivityDirected ReflexivityTemplate StructuralStatementProofs
  Substitution TypedOperationFreeValues TypingScope.
Import ListNotations.

Local Lemma operation_free_term_substitution f t :
  (forall x, operation_free (f x)) -> operation_free t -> operation_free (sub f t).
Proof.
  intros images. revert t. fix traverse 2. intros t free.
  destruct free as [x|Θ A s context type arguments]; [apply images|].
  change (operation_free (coh Θ A (map (sub f) s))).
  apply free_coh; try assumption.
  clear context type. induction arguments; cbn [map]; constructor.
  - now apply traverse.
  - exact IHarguments.
Qed.

Local Lemma operation_free_type_substitution f A :
  (forall x, operation_free (f x)) -> operation_free_ty A -> operation_free_ty (sub_ty f A).
Proof.
  intros images. induction 1 as [|Xs Z sources target|k g A t u base IH left right].
  - constructor.
  - change (operation_free_ty (maps (map (sub f) Xs) (sub f Z))).
    constructor; [|now apply operation_free_term_substitution].
    apply Forall_map. eapply Forall_impl; [|exact sources].
    intros v free. now apply operation_free_term_substitution.
  - constructor; [exact IH|now apply operation_free_term_substitution|now apply operation_free_term_substitution].
Qed.

Local Lemma operation_free_shape_args A :
  operation_free_ty A -> Forall operation_free (shape_args (view A)).
Proof.
  induction 1 as [|Xs Z sources target|k g A t u base IH left right].
  - constructor.
  - change (Forall operation_free ((Xs ++ [Z]) ++ [])). rewrite app_nil_r.
    apply Forall_app. split; [exact sources|now constructor].
  - change (Forall operation_free (shape_args (with_face (set_gap g (view A)) k t u))).
    rewrite reflexivity_shape_args_add_face. apply Forall_app. split; [exact IH|now repeat constructor].
Qed.

Local Lemma operation_free_reflexivity g A t :
  operation_free_ty A -> operation_free t -> operation_free (refl_at g A t).
Proof.
  intros base free. pose proof (operation_free_shape_args A base) as arguments.
  unfold refl_at.
  set (H := match faces (view A) with [] => set_gap g (view A) | _ => view A end).
  assert (shape : shape_args H = shape_args (view A)).
  { unfold H. now destruct (view A) as [base' gap [|face faces]]. }
  rewrite reflexivity_template, shape. apply free_coh.
  - exact (Logic.proj1 (reflexivity_template_operation_free H)).
  - exact (Logic.proj2 (reflexivity_template_operation_free H)).
  - constructor; [exact free|now apply Forall_rev].
Qed.

Local Lemma operation_free_lookup D x :
  Forall operation_free_ty D -> operation_free_ty (tyat D x).
Proof.
  intros free. unfold tyat. destruct (nth_error D x) as [A|] eqn:declared; [|constructor].
  unfold wk_ty. rewrite ren_ty_as_sub. apply operation_free_type_substitution; [intros; constructor|].
  rewrite Forall_forall in free. apply free. eapply nth_error_In; exact declared.
Qed.

Theorem operation_free_contraction_image D st t :
  Forall operation_free_ty D -> ct D st -> operation_free t ->
  operation_free (sub (kappa st) t).
Proof.
  intros free_context [[run _] _] free.
  apply operation_free_term_substitution; [|exact free].
  assert (preserves : forall start finish, steps D start finish ->
    (forall x, operation_free (kappa start x)) -> forall x, operation_free (kappa finish x)).
  { intros start finish path. induction path as [s|s middle out next later IH]; [tauto|].
    intros before. apply IH.
    destruct next as [s c y u g B l r c_here y_here declaration ends absent highest earlier].
    assert (equality_free : operation_free_ty (cell Eq g B l r)).
    { rewrite <- declaration. unfold now. apply operation_free_type_substitution; [exact before|].
      now apply operation_free_lookup. }
    inversion equality_free as [| |? ? ? ? ? base left right]; subst.
    assert (end_free : operation_free u).
    { destruct ends as [[-> _]|[_ ->]]; assumption. }
    intros x. cbn [kappa]. apply operation_free_term_substitution; [|apply before].
    intros n. destruct (n =? y); [exact end_free|].
    destruct (n =? c); [now apply operation_free_reflexivity|constructor]. }
  exact (preserves _ _ run (fun x => free_var x)).
Qed.

Theorem typed_contracted_term_in_presentation Σ D st T t A :
  definitions_ok Σ -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  derivable Σ (j_tm D t A) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_tm (compact_context D st names)
    (sub (compact_name names) (sub (kappa st) t))
    (sub_ty (compact_name names) (sub_ty (kappa st) A))).
Proof.
  intros checked contracted tree used typed names.
  pose proof (term_context Σ D t A typed) as formed.
  pose proof (contraction_pasting_substitution_from_ambient_transport Σ D st T
    checked formed contracted tree used) as typed_sub.
  fold names in typed_sub.
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ typed_sub typed) as typed_image.
  destruct (checked_term_scope Σ checked D t A typed) as [_ [term_scope type_scope]].
  assert (agree : agree_below (length D) (at_ (compact_arguments D st names))
      (compose_sub (kappa st) (compact_name names))).
  { intros i inside. now apply ContractionCompactTyping.compact_arguments_at. }
  rewrite (sub_tm_comp t _ _ (compose_sub (kappa st) (compact_name names)))
    by reflexivity.
  rewrite (sub_ty_comp A _ _ (compose_sub (kappa st) (compact_name names)))
    by reflexivity.
  rewrite <- (sub_tm_agree t _ _ _ term_scope agree).
  rewrite <- (sub_ty_agree A _ _ _ type_scope agree).
  exact typed_image.
Qed.

Theorem typed_contracted_term_presentation Σ D st t A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_tm D t A) ->
  exists names B, Permutation (rest st) names /\
    derivable Σ (j_tm (compact_context D st names) (sub (compact_name names) (sub (kappa st) t)) B) /\
    sub (surviving_name names) (sub (compact_name names) (sub (kappa st) t)) = sub (kappa st) t.
Proof.
  intros checked contracted typed.
  pose proof (term_context Σ D t A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order D st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  exists names, (sub_ty (compact_name names) (sub_ty (kappa st) A)).
  split; [exact reorder|]. split.
  { exact (typed_contracted_term_in_presentation Σ D st T t A checked
      (Logic.proj1 contracted) tree used typed). }
  destruct (checked_term_scope Σ checked D t A typed) as [_ [scope _]].
  destruct (formed_contraction_compact_scope Σ D st names checked formed contracted reorder order)
    as [_ recovered_images].
  rewrite (sub_tm_comp t _ _ (fun x => sub (compact_name names) (kappa st x))) by reflexivity.
  rewrite (sub_tm_comp t _ _ (fun x => sub (surviving_name names) (sub (compact_name names) (kappa st x))))
    by reflexivity.
  eapply sub_tm_agree; [exact scope|].
  intros x within. exact (Logic.proj2 (recovered_images x within)).
Qed.

Theorem typed_contracted_operation_free_has_value Σ D st t A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_tm D t A) ->
  operation_free (sub (kappa st) t) ->
  exists z, value_of (now D st) (rest st) (sub (kappa st) t) z.
Proof.
  intros checked contracted typed free.
  destruct (typed_contracted_term_presentation Σ D st t A checked contracted typed)
    as (names & B & reorder & typed_image & recovered).
  assert (compact_free : operation_free (sub (compact_name names) (sub (kappa st) t))).
  { apply operation_free_term_substitution; [|exact free].
    intro x. unfold compact_name. destruct (surviving_name_index x names); constructor. }
  assert (each_value : forall x, x < length (compact_context D st names) ->
    exists z, value_of (now D st) (rest st) (surviving_name names x) z).
  { rewrite compact_context_length. intros x within.
    apply pasting_variable_has_value; [exact (Logic.proj2 contracted)|].
    eapply Permutation_in; [exact (Permutation_sym reorder)|now apply nth_In]. }
  rewrite <- recovered.
  eapply typed_operation_free_substitution_has_value; [exact typed_image|exact compact_free|exact each_value].
Qed.

Corollary typed_operation_free_contraction_has_value Σ D st t A :
  definitions_ok Σ -> Forall operation_free_ty D -> ct D st ->
  derivable Σ (j_tm D t A) -> operation_free t ->
  exists z, value_of (now D st) (rest st) (sub (kappa st) t) z.
Proof.
  intros checked free_context contracted typed free.
  eapply typed_contracted_operation_free_has_value; [exact checked|exact contracted|exact typed|].
  exact (operation_free_contraction_image D st t free_context contracted free).
Qed.
