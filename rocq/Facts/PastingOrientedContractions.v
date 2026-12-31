(* Defs 23–24 at equality-removing contractions in the operation-free kernel. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Kernel Require Export Orientation.
From CaTTExp.Facts Require Import CoherenceDimensions ContractionValueExistence OperationFreeTyping
  PastingDuality PastingRenaming PastingVariableAnnotations RenamingSyntax SimultaneousWhiskDiskResultShape
  Substitution.
Import ListNotations.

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

Section OperationFree.
Context (head : nat -> Prop).

Fixpoint operation_free_orientable t (free : operation_free t) {struct free} :
  orientable_tm head t
with operation_free_type_orientable A (free : operation_free_ty A) {struct free} :
  orientable_ty head A.
Proof.
  - destruct free as [x|D A s declarations annotation args]; constructor.
    + induction declarations; constructor; auto.
    + now apply operation_free_type_orientable.
    + induction args; constructor; auto.
  - destruct free as [|Xs Y args target|k g A x y base source target]; constructor; auto.
    induction args; constructor; auto.
Qed.
End OperationFree.

Section Substitution.
Context (sym : pasting_symmetry) (f : nat -> tm) (head : nat -> Prop).

Fixpoint orient_structural_term_substitution t (free : orientable_tm head t) {struct free} :
  orient_free_tm sym (sub f t) =
  sub (fun x => orient_free_tm sym (f x)) (orient_free_tm sym t)
with orient_structural_type_substitution A (free : orientable_ty head A) {struct free} :
  orient_free_ty sym (sub_ty f A) =
  sub_ty (fun x => orient_free_tm sym (f x)) (orient_free_ty sym A).
Proof.
  - destruct free as [x|D A s _ _ args|h s _ args]; [reflexivity| |].
    all: cbn [sub tr_tm orient_free_tm]; rewrite !map_map; f_equal;
      induction args as [|t s free _ tail]; cbn [map]; [reflexivity|];
      now rewrite (orient_structural_term_substitution t free), tail.
  - destruct free as [|Xs Y args target|k g A x y base source target]; [reflexivity| |].
    + change (maps (orient_inputs sym (map (orient_free_tm sym) (map (sub f) Xs)))
        (orient_free_tm sym (sub f Y)) =
        maps (map (sub (fun x => orient_free_tm sym (f x)))
          (orient_inputs sym (map (orient_free_tm sym) Xs)))
          (sub (fun x => orient_free_tm sym (f x)) (orient_free_tm sym Y))).
      rewrite (orient_structural_term_substitution Y target). f_equal.
      assert (mapped : map (orient_free_tm sym) (map (sub f) Xs) =
        map (sub (fun x => orient_free_tm sym (f x))) (map (orient_free_tm sym) Xs)).
      { induction args as [|t s free _ tail]; cbn [map]; [reflexivity|].
        now rewrite (orient_structural_term_substitution t free), tail. }
      now rewrite orient_inputs_map, mapped.
    + change (orient_free_ty sym (cell k g (sub_ty f A) (sub f x) (sub f y)) =
        sub_ty (fun i => orient_free_tm sym (f i)) (orient_free_ty sym (cell k g A x y))).
      cbn [orient_free_ty]. rewrite sub_ty_arity, sub_ty_exchanges.
      rewrite (orient_structural_type_substitution A base).
      destruct (orient_exchanges sym A);
        now rewrite (orient_structural_term_substitution x source), (orient_structural_term_substitution y target).
Qed.
End Substitution.

Lemma orient_free_term_substitution sym f t :
  operation_free t ->
  orient_free_tm sym (sub f t) =
    sub (fun x => orient_free_tm sym (f x)) (orient_free_tm sym t).
Proof.
  intros free. exact (orient_structural_term_substitution sym f (fun _ => False) t
    (operation_free_orientable _ t free)).
Qed.

Lemma orient_free_type_substitution sym f A :
  operation_free_ty A ->
  orient_free_ty sym (sub_ty f A) =
    sub_ty (fun x => orient_free_tm sym (f x)) (orient_free_ty sym A).
Proof.
  intros free. exact (orient_structural_type_substitution sym f (fun _ => False) A
    (operation_free_type_orientable _ A free)).
Qed.

Local Lemma orient_free_term_renaming sym rho t :
  operation_free t -> orient_free_tm sym (ren rho t) = ren rho (orient_free_tm sym t).
Proof. intros free. rewrite !ren_tm_as_sub. now apply orient_free_term_substitution. Qed.

Local Lemma orient_free_dimension sym A :
  contraction_dimension (orient_free_ty sym A) = contraction_dimension A.
Proof. induction A; cbn [orient_free_ty contraction_dimension]; congruence. Qed.

Local Lemma orient_free_is_eq sym A :
  is_eq (orient_free_ty sym A) <-> is_eq A.
Proof. now destruct A. Qed.

Local Lemma orient_free_is_var sym t z :
  orient_free_tm sym t = var z -> t = var z.
Proof. destruct t; cbn [orient_free_tm]; try discriminate; now intros ->. Qed.

Theorem orient_object_reflexivity sym g u :
  orient_free_tm sym (refl_at g star u) = refl_at (orient_gap sym 0 g) star (orient_free_tm sym u).
Proof. destruct sym; reflexivity. Qed.

Definition object_equality_declaration A :=
  match A with cell Eq _ B _ _ => B = star | _ => True end.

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

Local Lemma contraction_replacement_free c y g B u :
  operation_free_ty B -> operation_free u ->
  forall n, operation_free (if n =? y then u else if n =? c then refl_at g B u else var n).
Proof.
  intros free_B free_u n. destruct (n =? y); [exact free_u|].
  destruct (n =? c); [now apply ContractionValueExistence.operation_free_reflexivity|constructor].
Qed.

Local Lemma object_replacement_free c y g u :
  operation_free u ->
  forall n, operation_free (if n =? y then u else if n =? c then refl_at g star u else var n).
Proof.
  intros free. apply contraction_replacement_free; [constructor|exact free].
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

(* A contraction uses the raw action on declaration shapes and on
   substituted expressions. Its only constructed term is reflexivity,
   which must be preserved literally at each permitted base. *)
Record contraction_orientation (sym : pasting_symmetry) := {
  contraction_term : tm -> tm;
  contraction_type : ty -> ty;
  contraction_allows : nat -> ty -> Prop;
  contraction_variable : forall x, contraction_term (var x) = var x;
  contraction_variable_inversion : forall t x, contraction_term t = var x -> t = var x;
  contraction_star : contraction_type star = star;
  contraction_equality_type : forall g B x y,
    contraction_type (cell Eq g B x y) =
    cell Eq (orient_gap sym (declaration_arity B) g) (contraction_type B)
      (if orient_exchanges sym B then contraction_term y else contraction_term x)
      (if orient_exchanges sym B then contraction_term x else contraction_term y);
  contraction_dimension_preserved : forall A,
    contraction_dimension (contraction_type A) = contraction_dimension A;
  contraction_is_eq_preserved : forall A, is_eq (contraction_type A) <-> is_eq A;
  contraction_term_substitution : forall f t, operation_free t ->
    contraction_term (sub f t) = sub (fun i => contraction_term (f i)) (contraction_term t);
  contraction_type_substitution : forall f A, operation_free_ty A ->
    contraction_type (sub_ty f A) = sub_ty (fun i => contraction_term (f i)) (contraction_type A);
  contraction_variable_annotation : forall A, variable_annotation A ->
    contraction_type A = orient_declaration sym A;
  contraction_reflexivity : forall g B u, contraction_allows g B ->
    contraction_term (refl_at g B u) =
    refl_at (orient_gap sym (declaration_arity B) g) (contraction_type B) (contraction_term u)
}.

Arguments contraction_term {sym} _ _.
Arguments contraction_type {sym} _ _.
Arguments contraction_allows {sym} _ _ _.

Definition contraction_state_image {sym} (action : contraction_orientation sym) st st' :=
  rest st' = rest st /\ forall x, kappa st' x = contraction_term action (kappa st x).

Section Transport.
Context {sym : pasting_symmetry} (action : contraction_orientation sym).

Local Lemma contraction_substitution_variables (f : nat -> nat) :
  forall n, contraction_term action (var (f n)) = var (f n).
Proof. intros n. apply contraction_variable. Qed.

Local Lemma contraction_action_tyat D c :
  Forall operation_free_ty D ->
  tyat (map (contraction_type action) D) c = contraction_type action (tyat D c).
Proof.
  intros free. unfold tyat. rewrite nth_error_map.
  destruct (nth_error D c) as [A|] eqn:found; [|symmetry; apply contraction_star].
  cbn [option_map]. unfold wk_ty. rewrite !ren_ty_as_sub.
  rewrite contraction_type_substitution by
    exact (Logic.proj1 (Forall_forall _ _) free A (nth_error_In _ _ found)).
  apply sub_ty_ext. intros n. symmetry. apply contraction_substitution_variables.
Qed.

Lemma contraction_action_lookup D st st' c :
  Forall operation_free_ty D -> contraction_state_image action st st' ->
  now (map (contraction_type action) D) st' c = contraction_type action (now D st c).
Proof.
  intros free [_ agrees]. unfold now.
  rewrite contraction_action_tyat, contraction_type_substitution by
    (assumption || now apply ContractionValueExistence.operation_free_lookup).
  now apply sub_ty_ext.
Qed.

Local Lemma contraction_action_misses y u :
  operation_free u -> misses y u -> misses y (contraction_term action u).
Proof.
  intros free [preimage <-].
  apply OperationFreeTyping.operation_free_renaming_reflect in free.
  exists (contraction_term action preimage). rewrite !ren_tm_as_sub.
  rewrite contraction_term_substitution by exact free.
  pose proof (sub_ty_ext (maps [] (contraction_term action preimage)) _ _
    (fun n => eq_sym (contraction_substitution_variables (skip y) n))) as same.
  now injection same.
Qed.

Local Lemma contraction_action_replacement c y g B u n :
  contraction_allows action g B ->
  contraction_term action
    (if n =? y then u else if n =? c then refl_at g B u else var n) =
  if n =? y then contraction_term action u else
  if n =? c then refl_at (orient_gap sym (declaration_arity B) g)
    (contraction_type action B) (contraction_term action u) else var n.
Proof.
  intros allowed. destruct (n =? y); [reflexivity|].
  destruct (n =? c); [now apply contraction_reflexivity|apply contraction_variable].
Qed.

Local Definition allowed_context D :=
  forall st c g B l r, now D st c = cell Eq g B l r -> contraction_allows action g B.

Theorem contraction_action_step D st end_st st' :
  Forall operation_free_ty D -> allowed_context D ->
  (forall x, operation_free (kappa st x)) -> contraction_state_image action st st' ->
  step D st end_st ->
  (forall x, operation_free (kappa end_st x)) /\
  exists end_st', step (map (contraction_type action) D) st' end_st' /\
    contraction_state_image action end_st end_st'.
Proof.
  intros free_context allowed_context free_state agrees ran.
  destruct ran as [st c y u g B l r inside_c inside_y type endpoints occurs max_rank var_order].
  assert (allowed : contraction_allows action g B) by (eapply allowed_context; exact type).
  assert (free_type : operation_free_ty (now D st c)).
  { apply ContractionValueExistence.operation_free_type_substitution;
      [exact free_state|now apply ContractionValueExistence.operation_free_lookup]. }
  rewrite type in free_type.
  assert (free_B : operation_free_ty B) by now inversion free_type.
  assert (free_u : operation_free u).
  { inversion free_type; subst. destruct endpoints as [[<- _]|[_ <-]]; assumption. }
  split.
  { intros x. cbn [kappa]. apply ContractionValueExistence.operation_free_term_substitution.
    - now apply contraction_replacement_free.
    - apply free_state. }
  set (g' := orient_gap sym (declaration_arity B) g).
  set (u' := contraction_term action u).
  set (base' := contraction_type action B).
  set (replace' := fun n => if n =? y then u' else if n =? c then refl_at g' base' u' else var n).
  exists (State (fun x => sub replace' (kappa st' x)) (without c y (rest st'))).
  split.
  - eapply step_at with
      (l := if orient_exchanges sym B then contraction_term action r else contraction_term action l)
      (r := if orient_exchanges sym B then contraction_term action l else contraction_term action r);
      cbv delta [replace'].
    + now rewrite (Logic.proj1 agrees).
    + now rewrite (Logic.proj1 agrees).
    + now rewrite (contraction_action_lookup D st st' c free_context agrees), type, contraction_equality_type.
    + destruct endpoints as [[-> ->]|[-> ->]];
        rewrite contraction_variable; destruct (orient_exchanges sym B); tauto.
    + now apply contraction_action_misses.
    + intros c' present eq_type.
      rewrite (Logic.proj1 agrees) in present.
      rewrite (contraction_action_lookup D st st' c' free_context agrees) in eq_type |- *.
      rewrite (contraction_action_lookup D st st' c free_context agrees), !contraction_dimension_preserved.
      apply max_rank; [exact present|now apply (Logic.proj1 (contraction_is_eq_preserved _ _ _)) in eq_type].
    + intros z same. apply var_order. exact (contraction_variable_inversion _ action u z same).
  - split; cbn [rest kappa]; [now rewrite (Logic.proj1 agrees)|].
    intros x. rewrite (Logic.proj2 agrees x), contraction_term_substitution by apply free_state.
    pose proof (sub_ty_ext (maps [] (contraction_term action (kappa st x))) _ _
      (fun n => eq_sym (contraction_action_replacement c y g B u n allowed))) as same.
    now injection same.
Qed.

Theorem contraction_action_steps D st end_st :
  Forall operation_free_ty D -> allowed_context D -> steps D st end_st ->
  forall st', (forall x, operation_free (kappa st x)) -> contraction_state_image action st st' ->
  exists end_st', steps (map (contraction_type action) D) st' end_st' /\
    contraction_state_image action end_st end_st'.
Proof.
  intros free_context allowed run.
  induction run as [st|st next end_st first _ IH]; intros st' free_state agrees.
  - exists st'. split; [constructor|exact agrees].
  - destruct (contraction_action_step D st next st' free_context allowed free_state agrees first)
      as (next_free & next' & turned & next_agrees).
    destruct (IH next' next_free next_agrees) as (end_st' & later & end_agrees).
    exists end_st'. split; [econstructor; eassumption|exact end_agrees].
Qed.

Theorem contraction_action_contracts D st :
  Forall operation_free_ty D -> allowed_context D -> contracts D st ->
  exists st', contracts (map (contraction_type action) D) st' /\ contraction_state_image action st st'.
Proof.
  intros free allowed [run finished].
  set (start := State var (seq 0 (length D))) in *.
  assert (start_image : contraction_state_image action start start).
  { split; [reflexivity|]. intros x. apply eq_sym, contraction_variable. }
  destruct (contraction_action_steps D start st free allowed run start ltac:(intros x; constructor) start_image)
    as (st' & reflected_run & agrees).
  exists st'. split; [|exact agrees]. split.
  - now rewrite length_map.
  - intros x present equality.
    rewrite (Logic.proj1 agrees) in present.
    rewrite (contraction_action_lookup D st st' x free agrees) in equality.
    apply (finished x present). now apply (Logic.proj1 (contraction_is_eq_preserved _ _ _)) in equality.
Qed.

Theorem contraction_action_pasting D st :
  Forall operation_free_ty D -> allowed_context D -> ct D st ->
  exists st', ct (map (contraction_type action) D) st' /\ contraction_state_image action st st'.
Proof.
  intros free allowed [contracted pasted].
  destruct (contraction_action_contracts D st free allowed contracted)
    as (st' & reflected_run & agrees).
  exists st'. split; [|exact agrees]. split; [exact reflected_run|].
  rewrite (Logic.proj1 agrees).
  rewrite <- (map_id (rest st)).
  eapply pasting_rename_on; [exact (orient_pasting_judgment sym _ _ pasted)|].
  intros c present. cbn beta. rewrite ren_ty_id.
  rewrite (contraction_action_lookup D st st' c free agrees).
  apply contraction_variable_annotation. exact (pasting_lookup_variable_annotations _ _ pasted c present).
Qed.
End Transport.

Definition object_contraction_orientation sym : contraction_orientation sym.
Proof.
  refine {| contraction_term := orient_free_tm sym;
    contraction_type := orient_free_ty sym;
    contraction_allows := fun _ B => B = star |}.
  - reflexivity.
  - apply orient_free_is_var.
  - reflexivity.
  - reflexivity.
  - apply orient_free_dimension.
  - apply orient_free_is_eq.
  - apply orient_free_term_substitution.
  - apply orient_free_type_substitution.
  - apply orient_variable_annotation.
  - intros g B u ->. apply orient_object_reflexivity.
Defined.

Definition oriented_contraction_state sym :=
  contraction_state_image (object_contraction_orientation sym).

Theorem orient_object_contraction sym D st :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  contracts D st ->
  exists st', contracts (map (orient_free_ty sym) D) st' /\ oriented_contraction_state sym st st'.
Proof.
  intros free declarations. apply (contraction_action_contracts (object_contraction_orientation sym)); [exact free|].
  intros current c g B l r same. exact (object_equality_now _ _ _ _ _ _ _ declarations same).
Qed.

Theorem orient_object_contraction_pasting sym D st :
  Forall operation_free_ty D ->
  Forall object_equality_declaration D ->
  ct D st ->
  exists st', ct (map (orient_free_ty sym) D) st' /\ oriented_contraction_state sym st st'.
Proof.
  intros free declarations. apply (contraction_action_pasting (object_contraction_orientation sym)); [exact free|].
  intros current c g B l r same. exact (object_equality_now _ _ _ _ _ _ _ declarations same).
Qed.
