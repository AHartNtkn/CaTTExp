(* Argument values that identify the declared equalities are invariant
   under the replacements selected by a contraction trace. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivity
  ContractionReflexivityTyping ContractionTrace ContractionValueExistence ReflexivityTemplate ResultTypeFormation
  Substitution SubstitutionJudgment TypedOperationFreeValues TypedRenaming
  ValueSubstitutionCongruence.
Import ListNotations.

Definition equivalent_kernel_values E ys t u :=
  transfers_kernel_values E ys t u /\ transfers_kernel_values E ys u t.

Local Lemma equivalent_reflexive E ys t : equivalent_kernel_values E ys t t.
Proof. split; intros z value; now exists z. Qed.

Local Lemma equivalent_symmetric E ys t u :
  equivalent_kernel_values E ys t u -> equivalent_kernel_values E ys u t.
Proof. intros [forward backward]. now split. Qed.

Local Lemma transfers_transitive E ys t u w :
  transfers_kernel_values E ys t u -> transfers_kernel_values E ys u w ->
  transfers_kernel_values E ys t w.
Proof.
  intros first second z found.
  destruct (first z found) as (a & valued & first_same).
  destruct (second a valued) as (b & valid & second_same).
  exists b. split; [exact valid|now transitivity a].
Qed.

Local Lemma equivalent_transitive E ys t u w :
  equivalent_kernel_values E ys t u -> equivalent_kernel_values E ys u w ->
  equivalent_kernel_values E ys t w.
Proof.
  intros [first undo_first] [second undo_second].
  split; eapply transfers_transitive; eassumption.
Qed.

Local Lemma equivalent_substitution E ys t f h :
  (forall x, equivalent_kernel_values E ys (f x) (h x)) ->
  equivalent_kernel_values E ys (sub f t) (sub h t).
Proof.
  intros agree. split; apply kernel_value_substitution_congruence; intro x;
    [exact (Logic.proj1 (agree x))|exact (Logic.proj2 (agree x))].
Qed.

Definition argument_values_identify_equalities D E ys f :=
  forall c g B l r, tyat D c = cell Eq g B l r ->
  equivalent_kernel_values E ys (sub f l) (sub f r).

Local Definition argument_values_identify_reflexivity D E ys f :=
  forall c g B l r, tyat D c = cell Eq g B l r ->
  equivalent_kernel_values E ys (sub f (refl_at g B l)) (f c) /\
  equivalent_kernel_values E ys (sub f (refl_at g B r)) (f c).

Local Lemma equality_before_substitution f A g B l r :
  sub_ty f A = cell Eq g B l r ->
  exists A' l' r', A = cell Eq g A' l' r' /\ sub_ty f A' = B /\ sub f l' = l /\ sub f r' = r.
Proof.
  destruct A as [|Xs Z|[|] h A' l' r']; try discriminate.
  intros same. injection same as gap base left right. subst h B l r.
  now exists A', l', r'.
Qed.

Local Lemma contraction_step_factors_argument_values D E ys f st next :
  argument_values_identify_equalities D E ys f ->
  argument_values_identify_reflexivity D E ys f ->
  step D st next ->
  (forall x, equivalent_kernel_values E ys (sub f (kappa st x)) (f x)) ->
  forall x, equivalent_kernel_values E ys (sub f (kappa next x)) (f x).
Proof.
  intros identifies reflexivity_arguments step_at_terms previous.
  destruct step_at_terms as [st c y u g B l r c_here y_here declaration ends absent highest earlier].
  unfold now in declaration.
  destruct (equality_before_substitution _ _ _ _ _ _ declaration)
    as (base & left & right & original & <- & <- & <-).
  assert (prior_terms : forall t, equivalent_kernel_values E ys (sub f (sub (kappa st) t)) (sub f t)).
  { intro t. rewrite (sub_tm_comp _ _ _ (compose_sub (kappa st) f)) by reflexivity.
    exact (equivalent_substitution E ys t _ _ previous). }
  assert (current_ends : equivalent_kernel_values E ys
    (sub f (sub (kappa st) left)) (sub f (sub (kappa st) right))).
  { eapply equivalent_transitive; [apply prior_terms|].
    eapply equivalent_transitive; [exact (identifies c g base left right original)|].
    apply equivalent_symmetric, prior_terms. }
  assert (current_reflexivity : equivalent_kernel_values E ys
    (sub f (refl_at g (sub_ty (kappa st) base) u)) (f c)).
  { destruct (reflexivity_arguments c g base left right original) as [left_refl right_refl].
    destruct ends as [[<- _]|[_ <-]]; rewrite <- subst_refl_at.
    - eapply equivalent_transitive; [apply prior_terms|exact left_refl].
    - eapply equivalent_transitive; [apply prior_terms|exact right_refl]. }
  assert (update_values : forall n, equivalent_kernel_values E ys
    (sub f (contraction_update c y g (sub_ty (kappa st) base) u n)) (f n)).
  { intro n. unfold contraction_update.
    destruct (Nat.eqb_spec n y) as [->|not_y].
    - destruct ends as [[-> ->]|[-> ->]] in current_ends.
      + exact current_ends.
      + now apply equivalent_symmetric.
    - destruct (Nat.eqb_spec n c) as [->|not_c]; [exact current_reflexivity|apply equivalent_reflexive]. }
  intro x. change (equivalent_kernel_values E ys
    (sub f (sub (contraction_update c y g (sub_ty (kappa st) base) u) (kappa st x))) (f x)).
  eapply equivalent_transitive; [|exact (previous x)].
  rewrite (sub_tm_comp _ _ _ (compose_sub (contraction_update c y g (sub_ty (kappa st) base) u) f))
    by reflexivity.
  exact (equivalent_substitution E ys (kappa st x) _ _ update_values).
Qed.

Local Lemma contraction_factors_argument_values D E ys f st :
  argument_values_identify_equalities D E ys f ->
  argument_values_identify_reflexivity D E ys f ->
  steps D (State var (seq 0 (length D))) st ->
  forall x, equivalent_kernel_values E ys (sub f (kappa st x)) (f x).
Proof.
  intros identifies reflexivity_arguments run.
  assert (propagates : forall start finish, steps D start finish ->
    (forall x, equivalent_kernel_values E ys (sub f (kappa start x)) (f x)) ->
    forall x, equivalent_kernel_values E ys (sub f (kappa finish x)) (f x)).
  { intros start finish path. induction path as [st'|st' mid finish next tail IH]; [tauto|].
    intros previous. apply IH.
    exact (contraction_step_factors_argument_values D E ys f st' mid identifies reflexivity_arguments next previous). }
  apply (propagates _ _ run). intros. apply equivalent_reflexive.
Qed.

Local Lemma operation_free_declared_arguments s :
  Forall operation_free s ->
  forall x, operation_free (at_ s x).
Proof.
  intros free x. unfold at_.
  destruct (Nat.lt_ge_cases x (length s)) as [inside|outside].
  - rewrite Forall_forall in free. apply free, nth_In, inside.
  - rewrite nth_overflow by exact outside. constructor.
Qed.

Local Lemma equality_argument_empty_values Σ Γ t g B l r :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (cell Eq g B l r)) -> operation_free t ->
  value_of (tyat Γ) (seq 0 (length Γ)) t [] /\
  (forall z, value_of (tyat Γ) (seq 0 (length Γ)) t z -> z = []).
Proof.
  intros diagram typed free.
  assert (empty : forall z, value_of (tyat Γ) (seq 0 (length Γ)) t z -> z = []).
  { intro z. exact (typed_operation_free_equality_value_empty Σ Γ t g B l r _ _ z diagram typed free). }
  split; [|exact empty].
  destruct (typed_operation_free_pasting_has_value Σ Γ t _ diagram typed free) as (z & value).
  now rewrite (empty z value) in value.
Qed.

Local Lemma typed_arguments_identify_reflexivity Σ Γ D s :
  definitions_ok Σ -> Forall operation_free_ty D ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s D) -> Forall operation_free s ->
  argument_values_identify_reflexivity D (tyat Γ) (seq 0 (length Γ)) (at_ s).
Proof.
  intros checked free_context diagram substitution free.
  pose proof (substitution_target Σ Γ s D substitution) as formed.
  pose proof (operation_free_declared_arguments s free) as free_terms.
  intros c g B l r lookup.
  assert (variable : derivable Σ (j_tm D (var c) (cell Eq g B l r))).
  { rewrite <- lookup. unfold tyat in lookup |- *.
    destruct (nth_error D c) as [A|] eqn:found; [|discriminate].
    exact (variable_derivable Σ D c A formed found). }
  pose proof (Logic.proj2 (term_presupposition Σ D _ _ checked variable)) as typed_type.
  pose proof (substitute_complete_term Σ checked D Γ s (var c) _ substitution variable) as typed_argument.
  change (derivable Σ (j_tm Γ (at_ s c)
    (cell Eq g (sub_ty (at_ s) B) (sub (at_ s) l) (sub (at_ s) r)))) in typed_argument.
  destruct (equality_argument_empty_values Σ Γ _ _ _ _ _ diagram typed_argument (free_terms c))
    as [argument_value argument_empty].
  destruct (reflexivity_cell_premises Σ D Eq g B l r typed_type) as (base_type & left_type & right_type & gap).
  pose proof (ContractionValueExistence.operation_free_lookup D c free_context) as equal_free.
  rewrite lookup in equal_free.
  inversion equal_free as [| |? ? ? ? ? free_base free_left free_right]; subst.
  assert (at_reflexivity : forall t, derivable Σ (j_tm D t B) -> operation_free t ->
    equivalent_kernel_values (tyat Γ) (seq 0 (length Γ)) (sub (at_ s) (refl_at g B t)) (at_ s c)).
  { intros t typed_t free_t.
    assert (equality : derivable Σ (j_ty D (cell Eq g B t t))).
    { now apply reflexivity_cell_formation. }
    pose proof (substitute_complete_term Σ checked D Γ s (refl_at g B t) _ substitution
      (refl_at_typed Σ D g B t t equality)) as typed_refl.
    change (derivable Σ (j_tm Γ (sub (at_ s) (refl_at g B t))
      (cell Eq g (sub_ty (at_ s) B) (sub (at_ s) t) (sub (at_ s) t)))) in typed_refl.
    assert (reevaluated_free : operation_free (sub (at_ s) (refl_at g B t))).
    { apply ContractionValueExistence.operation_free_term_substitution; [exact free_terms|].
      now apply ContractionValueExistence.operation_free_reflexivity. }
    destruct (equality_argument_empty_values Σ Γ _ _ _ _ _ diagram typed_refl reevaluated_free)
      as [refl_value refl_empty].
    split; intros z value; [rewrite (refl_empty z value)|rewrite (argument_empty z value)];
      now exists []. }
  split; now apply at_reflexivity.
Qed.

Theorem typed_contraction_factors_argument_values Σ Γ D s st :
  definitions_ok Σ -> Forall operation_free_ty D ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s D) -> Forall operation_free s ->
  argument_values_identify_equalities D (tyat Γ) (seq 0 (length Γ)) (at_ s) ->
  steps D (State var (seq 0 (length D))) st ->
  forall x, equivalent_kernel_values (tyat Γ) (seq 0 (length Γ))
    (sub (at_ s) (kappa st x)) (at_ s x).
Proof.
  intros checked free_context diagram substitution free identifies run.
  apply (contraction_factors_argument_values D (tyat Γ) (seq 0 (length Γ)) (at_ s) st); [exact identifies| |exact run].
  exact (typed_arguments_identify_reflexivity Σ Γ D s checked free_context diagram substitution free).
Qed.

Corollary typed_contraction_factors_endpoint_values Σ Γ D s st t :
  definitions_ok Σ -> Forall operation_free_ty D ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_sub Γ s D) -> Forall operation_free s ->
  argument_values_identify_equalities D (tyat Γ) (seq 0 (length Γ)) (at_ s) ->
  steps D (State var (seq 0 (length D))) st ->
  equivalent_kernel_values (tyat Γ) (seq 0 (length Γ))
    (sub (at_ s) (sub (kappa st) t)) (sub (at_ s) t).
Proof.
  intros checked free_context diagram substitution free identifies run.
  rewrite (sub_tm_comp _ _ _ (compose_sub (kappa st) (at_ s))) by reflexivity.
  apply equivalent_substitution.
  exact (typed_contraction_factors_argument_values Σ Γ D s st
    checked free_context diagram substitution free identifies run).
Qed.
