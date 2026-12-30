(* An operation-free equality between objects of a pasting identifies their
   names. Contraction preserves the object images of typed arguments. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompositeEvaluation ContractionChecks ContractionJoining ContractionNames
  ContractionRank ContractionTrace KernelPieces OperationFreeTyping Presupposition
  RenamingInduction Substitution SubstitutionInduction.
Import ListNotations.

Section OperationFreeInduction.
Context (Σ : list opaque) (P : list ty -> tm -> ty -> Prop).
Hypothesis on_variable : forall Γ x, x < length Γ -> P Γ (var x) (tyat Γ x).
Hypothesis on_coherence : forall Γ Θ B s,
  derivable Σ (j_ty Θ B) -> coherent Θ B -> derivable Σ (j_sub Γ s Θ) ->
  Forall operation_free s ->
  (forall i D, nth_error Θ i = Some D ->
    P Γ (at_ s i) (sub_ty (at_ s) (wk_ty (S i) D))) ->
  P Γ (coh Θ B s) (B[^ s]).

Local Definition operation_free_induction_claim J :=
  match J with
  | j_tm Γ t A => operation_free t -> P Γ t A
  | j_args Γ s Θ | j_sub Γ s Θ => Forall operation_free s ->
    forall i D, nth_error Θ i = Some D ->
      P Γ (at_ s i) (sub_ty (at_ s) (wk_ty (S i) D))
  | _ => True
  end.

Theorem typed_operation_free_induction Γ t A :
  derivable Σ (j_tm Γ t A) -> operation_free t -> P Γ t A.
Proof.
  change (derivable Σ (j_tm Γ t A) -> operation_free_induction_claim (j_tm Γ t A)).
  apply (derivable_induction Σ operation_free_induction_claim).
  intros J ps row premises IH. destruct row as [| | | | | | | |Δ u C qs row| |];
    cbn [operation_free_induction_claim] in *; try exact I.
  - intros _ i D. now destruct i.
  - intros free [|i] D lookup.
    + injection lookup as <-. cbn [at_ nth].
      rewrite SubstitutionInduction.sub_ty_shift.
      exact (Forall_inv (Forall_inv_tail IH) (Forall_inv free)).
    + pose proof (Forall_inv IH (Forall_inv_tail free) i D lookup) as child.
      rewrite SubstitutionInduction.sub_ty_shift in child |- *. exact child.
  - exact (Forall_inv (Forall_inv_tail IH)).
  - intros free. apply rule_tm_iff in row.
    inversion free as [x|Θ B s _ _ free_args]; subst u.
    + cbn [rule_tm] in row. unfold tyat.
      destruct (nth_error Δ x) as [D|] eqn:declared; [|discriminate].
      injection row as <- <-.
      specialize (on_variable Δ x ltac:(apply nth_error_Some; rewrite declared; discriminate)).
      unfold tyat in on_variable. now rewrite declared in on_variable.
    + cbn [rule_tm] in row. injection row as <- <-.
      apply on_coherence; [exact (Forall_inv premises)| | |exact free_args|].
      * exact (derivable_side_holds Σ _ (Forall_inv (Forall_inv_tail premises))).
      * exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))).
      * exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) free_args).
Qed.
End OperationFreeInduction.

Local Lemma object_equality_before_substitution f A g l r :
  sub_ty f A = cell Eq g star l r ->
  exists a b, A = cell Eq g star a b /\ sub f a = l /\ sub f b = r.
Proof.
  destruct A as [|Xs Z|[|] h B a b]; try discriminate.
  destruct B; try discriminate.
  intros equality. injection equality as gap left right. subst h l r.
  now exists a, b.
Qed.

Local Lemma object_equality_declaration_variables Σ D c g l r :
  derivable Σ (j_ctx D) -> Forall operation_free_ty D ->
  tyat D c = cell Eq g star l r ->
  exists a b, l = var a /\ r = var b /\ tyat D a = star /\ tyat D b = star.
Proof.
  intros formed free declaration.
  assert (ends : exists a b, l = var a /\ r = var b).
  { unfold tyat in declaration.
    destruct (nth_error D c) as [A|] eqn:found; [|discriminate].
    unfold wk_ty in declaration. rewrite ren_ty_as_sub in declaration.
    destruct (object_equality_before_substitution _ _ _ _ _ declaration) as (t & u & -> & <- & <-).
    pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed) as [left right].
    assert (boundary_free : operation_free_ty (cell Eq g star t u)).
    { rewrite Forall_forall in free. apply free. eapply nth_error_In; exact found. }
    inversion boundary_free as [| |? ? ? ? ? _ t_free u_free]; subst.
    destruct (operation_free_object_variable Σ _ t left t_free) as [a ->].
    destruct (operation_free_object_variable Σ _ u right u_free) as [b ->].
    now exists (S c + a), (S c + b). }
  destruct ends as (a & b & -> & ->).
  destruct (original_equality_variable_endpoints Σ D c g star _ _ formed declaration) as [left right].
  exists a, b. repeat split.
  - exact (Logic.proj2 (left a eq_refl)).
  - exact (Logic.proj2 (right b eq_refl)).
Qed.

Definition solves_object_equalities D (f : nat -> tm) :=
  forall c g a b, tyat D c = cell Eq g star (var a) (var b) -> f a = f b.

Theorem contraction_preserves_object_images Σ D st f :
  derivable Σ (j_ctx D) -> Forall operation_free_ty D ->
  steps D (State var (seq 0 (length D))) st -> solves_object_equalities D f ->
  forall x, tyat D x = star ->
  exists y, kappa st x = var y /\ tyat D y = star /\ f x = f y.
Proof.
  intros formed free run solves.
  set (initial := State var (seq 0 (length D))) in run.
  assert (preserved : forall start finish, steps D start finish ->
    steps D initial start ->
    (forall x, tyat D x = star -> exists y, kappa start x = var y /\ tyat D y = star /\ f x = f y) ->
    forall x, tyat D x = star ->
    exists y, kappa finish x = var y /\ tyat D y = star /\ f x = f y).
  { intros start finish path. induction path as [s|s middle finish next later IH]; [tauto|].
    intros prefix before. apply IH.
    - eapply append_steps; [exact prefix|]. exact (steps_one D s middle middle next (steps_none D middle)).
    - destruct next as [s c y u g B l r c_here y_here declaration ends absent highest earlier].
      intros x object. destruct (before x object) as (q & image & q_type & same).
      cbn [kappa]. rewrite image. change (exists z,
        (if q =? y then u else if q =? c then refl_at g B u else var q) = var z /\
        tyat D z = star /\ f x = f z).
      destruct (Nat.eqb_spec q y) as [->|not_y].
      + assert (endpoint : l = var y \/ r = var y).
        { destruct ends as [[_ ->]|[-> _]]; auto. }
        pose proof (surviving_endpoint_original_type Σ D s c y g B l r formed prefix declaration endpoint) as base.
        assert (object_base : B = star) by (unfold now in base; now rewrite q_type in base).
        rewrite object_base in declaration. unfold now in declaration.
        destruct (object_equality_before_substitution _ _ _ _ _ declaration) as (a & b & original & left & right).
        destruct (object_equality_declaration_variables Σ D c g a b formed free original)
          as (i & j & -> & -> & i_type & j_type).
        destruct (before i i_type) as (p & p_image & p_type & f_i).
        destruct (before j j_type) as (q & q_image & q_type' & f_j).
        specialize (solves c g i j original).
        change (kappa s i = l) in left. change (kappa s j = r) in right.
        rewrite p_image in left. rewrite q_image in right.
        destruct ends as [[-> ->]|[-> ->]].
        * injection right as ->. exists p. split; [symmetry; exact left|]. now split; [|congruence].
        * injection left as ->. exists q. split; [symmetry; exact right|]. now split; [|congruence].
      + assert (not_c : q <> c).
        { intros ->. unfold now in declaration. now rewrite q_type in declaration. }
        rewrite (Logic.proj2 (Nat.eqb_neq _ _) not_c). now exists q. }
  apply (preserved _ _ run (steps_none _ _)).
  intros x object. now exists x.
Qed.

Local Lemma object_SC_names_equal D xs g p q :
  D p = star -> D q = star -> SC D xs (cell Eq g star (var p) (var q)) -> p = q.
Proof.
  intros left_object right_object [z witness]. inversion witness; subst.
  match goal with
  | left : value_of D xs (var p) ?a, right : value_of D xs (var q) ?b,
    same : Permutation ?a ?b |- _ =>
      rewrite (value_at_object D xs p a left_object left),
        (value_at_object D xs q b right_object right) in same;
      apply Permutation_length_1_inv in same; now injection same
  end.
Qed.

Definition object_equality_endpoints_identified (A : ty) :=
  match A with cell Eq _ star l r => l = r | _ => True end.

Lemma argument_object_equalities Θ s :
  (forall i B, nth_error Θ i = Some B ->
    object_equality_endpoints_identified (sub_ty (at_ s) (wk_ty (S i) B))) ->
  solves_object_equalities Θ (at_ s).
Proof.
  intros equations c g a b declaration.
  unfold tyat in declaration. destruct (nth_error Θ c) as [B|] eqn:found; [|discriminate].
  pose proof (equations c B found) as identifies. now rewrite declaration in identifies.
Qed.

Local Lemma object_equality_coherence_identified Σ Θ B s :
  derivable Σ (j_ty Θ B) -> coherent Θ B ->
  solves_object_equalities Θ (at_ s) ->
  object_equality_endpoints_identified (B[^ s]).
Proof.
  destruct B as [|Xs Z|[|] g B l r]; try exact (fun _ _ _ => I).
  destruct B; try exact (fun _ _ _ => I).
  intros formed (_ & free_context & free_type & st & contracted & SC_holds) solves.
  inversion free_type as [| |? ? ? ? ? _ l_free r_free]; subst.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [left right].
  destruct (operation_free_object_variable Σ Θ l left l_free) as [a ->].
  destruct (operation_free_object_variable Σ Θ r right r_free) as [b ->].
  destruct (typed_variable_lookup Σ Θ a star left) as [_ left_type].
  destruct (typed_variable_lookup Σ Θ b star right) as [_ right_type].
  pose proof (type_context Σ Θ _ formed) as formed_context.
  pose proof (contraction_preserves_object_images Σ Θ st (at_ s)
    formed_context free_context (Logic.proj1 (Logic.proj1 contracted)) solves) as images.
  destruct (images a left_type) as (p & p_image & p_type & left_image).
  destruct (images b right_type) as (q & q_image & q_type & right_image).
  change (SC (now Θ st) (rest st) (cell Eq g star (kappa st a) (kappa st b))) in SC_holds.
  rewrite p_image, q_image in SC_holds.
  assert (p_is_object : now Θ st p = star) by (unfold now; now rewrite p_type).
  assert (q_is_object : now Θ st q = star) by (unfold now; now rewrite q_type).
  pose proof (object_SC_names_equal _ _ _ _ _ p_is_object q_is_object SC_holds) as same.
  cbn [object_equality_endpoints_identified sub_ty tr_ty tr_tm]. congruence.
Qed.

Theorem typed_operation_free_object_equality_identifies_endpoints Σ Γ t g l r :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (cell Eq g star l r)) -> operation_free t -> l = r.
Proof.
  change (pasting (tyat Γ) (seq 0 (length Γ)) ->
    derivable Σ (j_tm Γ t (cell Eq g star l r)) -> operation_free t ->
    object_equality_endpoints_identified (cell Eq g star l r)).
  intros diagram typed free.
  refine (typed_operation_free_induction Σ
    (fun Γ _ A => pasting (tyat Γ) (seq 0 (length Γ)) -> object_equality_endpoints_identified A)
    _ _ Γ t _ typed free diagram).
  - intros Δ x bound pasting_domain.
    assert (declared : In x (seq 0 (length Δ))) by (apply in_seq; lia).
    destruct (pasting_lookup_classification (tyat Δ) _ pasting_domain x declared)
      as [->|(_ & _ & _ & directed)]; [exact I|].
    destruct (tyat Δ x) as [| |[|] h C a b]; try exact I.
    destruct directed as [bad _]. discriminate bad.
  - intros Δ Θ B s formed coherent_term substitution _ IH pasting_domain.
    apply (object_equality_coherence_identified Σ Θ B s formed coherent_term).
    apply argument_object_equalities.
    intros i D declared. now apply IH.
Qed.
