(* Defs 23–24 at equality-removing contractions in the operation-free kernel. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDimensions ContractionValueExistence OperationFreeTyping
  PastingDuality PastingRenaming PastingVariableAnnotations RenamingSyntax SimultaneousWhiskDiskFree Substitution.
Import ListNotations.

Definition orient_exchanges sym A :=
  match A with star => false | _ => exchange_faces sym (levels A) end.

Fixpoint orient_free_tm sym t :=
  match t with
  | coh D A s => coh (map (orient_free_ty sym) D) (orient_free_ty sym A)
      (map (orient_free_tm sym) s)
  | _ => t
  end
with orient_free_ty sym A :=
  match A with
  | star => star
  | maps xs y => maps (orient_inputs sym (map (orient_free_tm sym) xs)) (orient_free_tm sym y)
  | cell k g B x y =>
      cell k (orient_gap sym (declaration_arity B) g) (orient_free_ty sym B)
        (if orient_exchanges sym B then orient_free_tm sym y else orient_free_tm sym x)
        (if orient_exchanges sym B then orient_free_tm sym x else orient_free_tm sym y)
  end.

Local Lemma sub_ty_arity f A : declaration_arity (sub_ty f A) = declaration_arity A.
Proof. exact (Logic.proj1 (PastingDuality.traversal_orient_declaration _ _ _ f TotalDual A)). Qed.

Local Lemma sub_ty_exchanges sym f A :
  orient_exchanges sym (sub_ty f A) = orient_exchanges sym A.
Proof.
  destruct A; try reflexivity. unfold orient_exchanges.
  now rewrite sub_levels.
Qed.

Local Lemma orient_inputs_map {A B} sym (f : A -> B) xs :
  map f (orient_inputs sym xs) = orient_inputs sym (map f xs).
Proof. destruct sym; cbn [orient_inputs]; [reflexivity|apply map_rev]. Qed.

Section Substitution.
Context (sym : pasting_symmetry) (f : nat -> tm).

Fixpoint orient_free_term_substitution t (free : operation_free t) {struct free} :
  orient_free_tm sym (sub f t) =
  sub (fun x => orient_free_tm sym (f x)) (orient_free_tm sym t)
with orient_free_type_substitution A (free : operation_free_ty A) {struct free} :
  orient_free_ty sym (sub_ty f A) =
  sub_ty (fun x => orient_free_tm sym (f x)) (orient_free_ty sym A).
Proof.
  - destruct free as [x|D A s _ _ args]; [reflexivity|].
    cbn [sub tr_tm orient_free_tm]. rewrite !map_map. f_equal.
    induction args as [|t s free _ tail]; [reflexivity|].
    cbn [map]. now rewrite (orient_free_term_substitution t free), tail.
  - destruct free as [|Xs Y args target|k g A x y base source target]; [reflexivity| |].
    + change (maps (orient_inputs sym (map (orient_free_tm sym) (map (sub f) Xs)))
        (orient_free_tm sym (sub f Y)) =
        maps (map (sub (fun x => orient_free_tm sym (f x)))
          (orient_inputs sym (map (orient_free_tm sym) Xs)))
          (sub (fun x => orient_free_tm sym (f x)) (orient_free_tm sym Y))).
      rewrite (orient_free_term_substitution Y target). f_equal.
      assert (mapped : map (orient_free_tm sym) (map (sub f) Xs) =
        map (sub (fun x => orient_free_tm sym (f x))) (map (orient_free_tm sym) Xs)).
      { induction args as [|t s free _ tail]; cbn [map]; [reflexivity|].
        now rewrite (orient_free_term_substitution t free), tail. }
      now rewrite orient_inputs_map, mapped.
    + change (orient_free_ty sym (cell k g (sub_ty f A) (sub f x) (sub f y)) =
        sub_ty (fun i => orient_free_tm sym (f i)) (orient_free_ty sym (cell k g A x y))).
      cbn [orient_free_ty]. rewrite sub_ty_arity, sub_ty_exchanges.
      rewrite (orient_free_type_substitution A base).
      destruct (orient_exchanges sym A);
        now rewrite (orient_free_term_substitution x source), (orient_free_term_substitution y target).
Qed.
End Substitution.

Local Lemma orient_free_term_renaming sym rho t :
  operation_free t -> orient_free_tm sym (ren rho t) = ren rho (orient_free_tm sym t).
Proof. intros free. rewrite !ren_tm_as_sub. now apply orient_free_term_substitution. Qed.

Local Lemma orient_free_type_renaming sym rho A :
  operation_free_ty A -> orient_free_ty sym (ren_ty rho A) = ren_ty rho (orient_free_ty sym A).
Proof. intros free. rewrite !ren_ty_as_sub. now apply orient_free_type_substitution. Qed.

Local Lemma orient_free_tyat sym D c :
  Forall operation_free_ty D ->
  tyat (map (orient_free_ty sym) D) c = orient_free_ty sym (tyat D c).
Proof.
  intros free. unfold tyat. rewrite nth_error_map.
  destruct (nth_error D c) as [A|] eqn:found; [|reflexivity].
  unfold wk_ty. symmetry. apply orient_free_type_renaming.
  exact (Logic.proj1 (Forall_forall _ _) free A (nth_error_In _ _ found)).
Qed.

Local Lemma orient_free_tyat_is_free D c :
  Forall operation_free_ty D -> operation_free_ty (tyat D c).
Proof.
  intros free. unfold tyat. destruct (nth_error D c) as [A|] eqn:found; [|constructor].
  apply operation_free_type_renaming.
  exact (Logic.proj1 (Forall_forall _ _) free A (nth_error_In _ _ found)).
Qed.

Definition orient_contraction_state sym st :=
  State (fun x => orient_free_tm sym (kappa st x)) (rest st).

Local Lemma orient_current_type sym D st c :
  Forall operation_free_ty D ->
  now (map (orient_free_ty sym) D) (orient_contraction_state sym st) c =
  orient_free_ty sym (now D st c).
Proof.
  intros free. unfold now. rewrite orient_free_tyat by exact free.
  symmetry. apply orient_free_type_substitution, orient_free_tyat_is_free, free.
Qed.

Local Lemma orient_free_dimension sym A :
  contraction_dimension (orient_free_ty sym A) = contraction_dimension A.
Proof. induction A; cbn [orient_free_ty contraction_dimension]; congruence. Qed.

Local Lemma orient_free_is_eq sym A :
  is_eq (orient_free_ty sym A) <-> is_eq A.
Proof. now destruct A. Qed.

Local Lemma orient_free_is_var sym t z :
  orient_free_tm sym t = var z -> t = var z.
Proof. destruct t; cbn [orient_free_tm]; try discriminate; now intros ->. Qed.

Local Lemma orient_free_misses sym y u :
  operation_free u -> misses y u -> misses y (orient_free_tm sym u).
Proof.
  intros free [preimage <-]. apply OperationFreeTyping.operation_free_renaming_reflect in free.
  exists (orient_free_tm sym preimage). now rewrite orient_free_term_renaming.
Qed.

Theorem orient_object_reflexivity sym g u :
  orient_free_tm sym (refl_at g star u) = refl_at (orient_gap sym 0 g) star (orient_free_tm sym u).
Proof. destruct sym; reflexivity. Qed.

Definition object_equality_declaration A :=
  match A with cell Eq _ B _ _ => B = star | _ => True end.

Definition oriented_contraction_state sym st st' :=
  rest st' = rest st /\ forall x, kappa st' x = orient_free_tm sym (kappa st x).

Local Lemma oriented_current_type sym D st st' c :
  Forall operation_free_ty D -> oriented_contraction_state sym st st' ->
  now (map (orient_free_ty sym) D) st' c = orient_free_ty sym (now D st c).
Proof.
  intros free [_ agrees]. rewrite <- orient_current_type by exact free.
  unfold now. apply sub_ty_ext. exact agrees.
Qed.

Local Lemma object_equality_now D st c g B l r :
  Forall object_equality_declaration D ->
  now D st c = cell Eq g B l r -> B = star.
Proof.
  intros declarations. unfold now, tyat.
  destruct (nth_error D c) as [A|] eqn:found; [|discriminate].
  pose proof (Logic.proj1 (Forall_forall _ _) declarations A (nth_error_In _ _ found)) as valid.
  destruct A as [|Xs Y|[|] h C x y]; try discriminate.
  cbn [object_equality_declaration] in valid. subst C.
  now injection 1 as _ <- _ _.
Qed.

Local Lemma object_replacement_free c y g u :
  operation_free u ->
  forall n, operation_free (if n =? y then u else if n =? c then refl_at g star u else var n).
Proof.
  intros free n. destruct (n =? y); [exact free|].
  destruct (n =? c); [|constructor].
  change (operation_free (coh [star] (cell Eq g star (var 0) (var 0)) [u])).
  constructor; repeat constructor; exact free.
Qed.

Local Lemma orient_object_replacement sym c y g u n :
  orient_free_tm sym (if n =? y then u else if n =? c then refl_at g star u else var n) =
  if n =? y then orient_free_tm sym u
    else if n =? c then refl_at (orient_gap sym 0 g) star (orient_free_tm sym u) else var n.
Proof. destruct (n =? y), (n =? c); try reflexivity; apply orient_object_reflexivity. Qed.

Local Lemma orient_object_step sym D st end_st st' :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  (forall x, operation_free (kappa st x)) ->
  oriented_contraction_state sym st st' ->
  step D st end_st ->
  (forall x, operation_free (kappa end_st x)) /\
  exists end_st', step (map (orient_free_ty sym) D) st' end_st' /\
    oriented_contraction_state sym end_st end_st'.
Proof.
  intros free_context equality_declarations free_state agrees ran.
  destruct ran as [st c y u g B l r inside_c inside_y type endpoints occurs max_rank var_order].
  pose proof (object_equality_now _ _ _ _ _ _ _ equality_declarations type) as ->.
  assert (free_u : operation_free u).
  { assert (free_type : operation_free_ty (now D st c)).
    { apply ContractionValueExistence.operation_free_type_substitution;
        [exact free_state|now apply orient_free_tyat_is_free]. }
    rewrite type in free_type. inversion free_type; subst.
    destruct endpoints as [[<- _]|[_ <-]]; assumption. }
  split.
  { intros x. cbn [kappa]. apply ContractionValueExistence.operation_free_term_substitution.
    - now apply object_replacement_free.
    - apply free_state. }
  set (g' := orient_gap sym 0 g).
  set (u' := orient_free_tm sym u).
  set (replace' := fun n => if n =? y then u' else if n =? c then refl_at g' star u' else var n).
  exists (State (fun x => sub replace' (kappa st' x)) (without c y (rest st'))).
  split.
  - eapply step_at with (l := orient_free_tm sym l) (r := orient_free_tm sym r); cbv delta [replace'].
    + now rewrite (Logic.proj1 agrees).
    + now rewrite (Logic.proj1 agrees).
    + rewrite (oriented_current_type sym D st st' c free_context agrees), type. reflexivity.
    + destruct endpoints as [[-> ->]|[-> ->]]; [now left|now right].
    + now apply orient_free_misses.
    + intros c' present eq_type.
      rewrite (Logic.proj1 agrees) in present.
      rewrite (oriented_current_type sym D st st' c' free_context agrees) in eq_type |- *.
      rewrite (oriented_current_type sym D st st' c free_context agrees), !orient_free_dimension.
      apply max_rank; [exact present|now apply (Logic.proj1 (orient_free_is_eq _ _)) in eq_type].
    + intros z same. apply var_order. exact (orient_free_is_var sym u z same).
  - split; cbn [rest kappa]; [now rewrite (Logic.proj1 agrees)|].
    intros x. rewrite (Logic.proj2 agrees x), orient_free_term_substitution by apply free_state.
    pose proof (sub_ty_ext (maps [] (orient_free_tm sym (kappa st x))) _ _
      (fun n => eq_sym (orient_object_replacement sym c y g u n))) as same.
    now injection same.
Qed.

Local Lemma orient_object_steps sym D st end_st :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  steps D st end_st ->
  forall st', (forall x, operation_free (kappa st x)) ->
  oriented_contraction_state sym st st' ->
  exists end_st', steps (map (orient_free_ty sym) D) st' end_st' /\
    oriented_contraction_state sym end_st end_st'.
Proof.
  intros free_context equality_declarations run.
  induction run as [st|st next end_st first _ IH]; intros st' free_state agrees.
  - exists st'. split; [constructor|exact agrees].
  - destruct (orient_object_step sym D st next st' free_context equality_declarations free_state agrees first)
      as (next_free & next' & turned & next_agrees).
    destruct (IH next' next_free next_agrees) as (end_st' & later & end_agrees).
    exists end_st'. split; [econstructor; eassumption|exact end_agrees].
Qed.

Theorem orient_object_contraction sym D st :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  contracts D st ->
  exists st', contracts (map (orient_free_ty sym) D) st' /\ oriented_contraction_state sym st st'.
Proof.
  intros free declarations [run finished].
  set (start := State var (seq 0 (length D))) in *.
  assert (reflected_start : oriented_contraction_state sym start start) by (split; reflexivity).
  destruct (orient_object_steps sym D start st free declarations run start ltac:(intros x; constructor) reflected_start)
    as (st' & reflected_run & agrees).
  exists st'. split; [|exact agrees]. split.
  - now rewrite length_map.
  - intros x present equality.
    rewrite (Logic.proj1 agrees) in present.
    rewrite (oriented_current_type sym D st st' x free agrees) in equality.
    apply (finished x present). now apply (Logic.proj1 (orient_free_is_eq _ _)) in equality.
Qed.

Local Lemma orient_variable_annotation sym A :
  variable_annotation A ->
  orient_free_ty sym A = orient_declaration sym A.
Proof.
  induction A as [|Xs Y|k g B IH x y]; [reflexivity| |].
  - intros (inputs & output & -> & ->).
    cbn [orient_free_ty orient_declaration]. f_equal.
    rewrite map_map. reflexivity.
  - destruct x, y; try contradiction. intros [_ annotated].
    cbn [orient_free_ty]. rewrite IH by exact annotated.
    destruct B as [|Xs Z|q h B t u]; cbn [orient_exchanges orient_declaration levels].
    + reflexivity.
    + destruct (exchange_faces sym 0); reflexivity.
    + destruct (exchange_faces sym (S (levels B))); reflexivity.
Qed.

Theorem orient_object_contraction_pasting sym D st :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  ct D st ->
  exists st', ct (map (orient_free_ty sym) D) st' /\ oriented_contraction_state sym st st'.
Proof.
  intros free declarations [contracted pasted].
  destruct (orient_object_contraction sym D st free declarations contracted)
    as (st' & reflected_run & agrees).
  exists st'. split; [|exact agrees]. split; [exact reflected_run|].
  rewrite (Logic.proj1 agrees).
  rewrite <- (map_id (rest st)).
  eapply pasting_rename_on; [exact (orient_pasting_judgment sym _ _ pasted)|].
  intros c present. cbn beta. rewrite ren_ty_id.
  rewrite (oriented_current_type sym D st st' c free agrees).
  apply orient_variable_annotation. exact (pasting_lookup_variable_annotations _ _ pasted c present).
Qed.
