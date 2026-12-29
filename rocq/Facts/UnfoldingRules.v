(* Opaque unfolding on the structural rules, coherences and operation applications. *)
From CaTTExp.Kernel Require Import Judgments Unfolding.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition Substitution
  SubstitutionJudgment TypingScope UnfoldingSubstitution.

Section Rules.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation J' := (unfold_judgment h b).

Lemma unfold_nonvariable t : not_var b -> not_var t -> not_var (U t).
Proof.
  intros body_nonvariable nonvariable. destruct t; try exact nonvariable.
  cbn [unfold_tm]. destruct (h0 =? h); [|exact I].
  destruct b; try contradiction; exact I.
Qed.

Lemma unfold_var_iff t i : not_var b -> U t = var i <-> t = var i.
Proof.
  intros body_nonvariable. split; [|intros ->; reflexivity].
  intros same. destruct t; try exact same.
  all: exfalso; match type of same with
       | U ?subject = _ => pose proof (unfold_nonvariable subject body_nonvariable I) as impossible
       end.
  all: now rewrite same in impossible.
Qed.

Local Lemma map_fixed {X : Type} (F : X -> X) P xs :
  list_all X (fun t => P t -> F t = t) xs ->
  Forall P xs -> map F xs = xs.
Proof.
  intros IH. induction IH as [|x same xs _ tail]; [reflexivity|].
  intros given. cbn [map]. now rewrite same, tail by (inversion given; assumption).
Qed.

Local Lemma operation_free_unfolding :
  (forall A, operation_free_ty A -> T A = A) /\
  (forall t, operation_free t -> U t = t).
Proof.
  assert (stable :
    (forall A, operation_free_ty A -> T A = A) /\
    (forall t, operation_free t -> U t = t) /\
    (forall _ : tel, True) /\ (forall _ : sg, True) /\ (forall _ : entry, True) /\
    (forall _ : value, True) /\ (forall _ : family, True) /\
    (forall _ : contraction_motive, True) /\ (forall _ : motive_value, True)).
  { apply syntax_ind; intros; try exact I; try reflexivity;
      match goal with
      | free : operation_free _ |- _ => inversion free; subst; clear free
      | free : operation_free_ty _ |- _ => inversion free; subst; clear free
      end.
    - cbn [unfold_ty]. f_equal; [eapply map_fixed | apply H0]; eassumption.
    - cbn [unfold_ty]. f_equal; auto.
    - cbn [unfold_tm]. f_equal; [eapply map_fixed | apply H0 | eapply map_fixed]; eassumption. }
  tauto.
Qed.

Lemma unfold_free_type A : operation_free_ty A -> T A = A.
Proof. exact (Logic.proj1 operation_free_unfolding A). Qed.

Lemma unfold_free_term t : operation_free t -> U t = t.
Proof. exact (Logic.proj2 operation_free_unfolding t). Qed.

Lemma unfold_free_context Γ : Forall operation_free_ty Γ -> Ctx Γ = Γ.
Proof.
  intros free. induction free as [|A Γ freeA _ IH]; [reflexivity|].
  change (T A :: Ctx Γ = A :: Γ). now rewrite unfold_free_type, IH.
Qed.

Lemma unfold_coherent D A : coherent D A -> coherent (Ctx D) (T A).
Proof.
  intros valid. pose proof valid as [_ [freeD [freeA _]]].
  rewrite unfold_free_context, unfold_free_type by assumption. exact valid.
Qed.

Lemma unfold_gap k n A : side_holds (s_gap k n A) -> side_holds (s_gap k n (T A)).
Proof.
  assert (keep_directed : forall A0, directed A0 -> directed (T A0)).
  { induction A0; cbn [directed unfold_ty]; auto. intros [-> inner]. auto. }
  intros [directed_if gap]. constructor.
  - intros ->. apply keep_directed. now apply directed_if.
  - destruct A; simpl in gap |- *; try assumption. now rewrite length_map.
Qed.

Lemma unfold_cells A : side_holds (s_cells A) -> side_holds (s_cells (T A)).
Proof. destruct A; cbn [side_holds unfold_ty]; congruence. Qed.

Lemma unfold_maps A : of_maps A -> of_maps (T A).
Proof. induction A; cbn [of_maps unfold_ty]; auto. Qed.

Definition unfolded_rule_premises Σ ps :=
  Forall (fun J => derivable Σ (J' J)) ps.

Local Lemma ordinary_rule_unfolding Σ Σ' J ps :
  rule Σ J ps ->
  (match J with j_tm _ _ _ | j_side _ | j_natural _ _ _ _ => False | _ => True end) ->
  rule Σ' (J' J) (map J' ps).
Proof.
  intros row ordinary. destruct row; try contradiction.
  - apply r_empty.
  - apply r_ext.
  - apply r_star.
  - change (rule Σ' (j_ty (Ctx Γ) (maps (Args Xs) (U Z)))
      (j_ctx (Ctx Γ) :: map J' (map (fun X => j_tm Γ X star) (Z :: Xs)))).
    rewrite map_map.
    change (rule Σ' (j_ty (Ctx Γ) (maps (Args Xs) (U Z)))
      (j_ctx (Ctx Γ) :: j_tm (Ctx Γ) (U Z) star ::
        map (fun X => j_tm (Ctx Γ) (U X) star) Xs)).
    pose proof (r_maps Σ' (Ctx Γ) (Args Xs) (U Z)) as formed.
    change (rule Σ' (j_ty (Ctx Γ) (maps (Args Xs) (U Z)))
      (j_ctx (Ctx Γ) :: j_tm (Ctx Γ) (U Z) star ::
        map (fun X => j_tm (Ctx Γ) X star) (map U Xs))) in formed.
    now rewrite map_map in formed.
  - apply r_cell.
  - apply r_args_empty.
  - cbn [unfold_judgment unfold_ctx unfold_args map]. rewrite unfold_instantiate_ty. apply r_args_ext.
  - apply r_sub.
Qed.

Lemma unfold_ordinary_rule Σ Σ' J ps :
  rule Σ J ps ->
  (match J with j_tm _ _ _ | j_side _ | j_natural _ _ _ _ => False | _ => True end) ->
  unfolded_rule_premises Σ' ps -> derivable Σ' (J' J).
Proof.
  intros row ordinary premises. eapply derive.
  - exact (ordinary_rule_unfolding Σ Σ' J ps row ordinary).
  - now apply Forall_map.
Qed.

Lemma unfold_variable_rule Σ Σ' Γ i A ps :
  rule_tm Σ Γ (var i) = Some (ps, A) ->
  unfolded_rule_premises Σ' ps -> derivable Σ' (J' (j_tm Γ (var i) A)).
Proof.
  cbn [rule_tm]. destruct (nth_error Γ i) as [B|] eqn:lookup; [|discriminate].
  intros [= <- <-] premises. apply term_derivation_iff. exists [j_ctx (Ctx Γ)].
  split; [|now apply Forall_map with (f := J') in premises].
  cbn [unfold_judgment unfold_tm rule_tm]. unfold unfold_ctx.
  now rewrite nth_error_map, lookup, unfold_wk_ty.
Qed.

Lemma unfold_coherence_rule Σ Σ' Γ D A s B ps :
  rule_tm Σ Γ (coh D A s) = Some (ps, B) ->
  unfolded_rule_premises Σ' ps -> derivable Σ' (J' (j_tm Γ (coh D A s) B)).
Proof.
  cbn [rule_tm]. intros [= <- <-] premises. apply term_derivation_iff.
  exists (map J' [j_ty D A; j_side (s_coherent D A); j_sub Γ s D]).
  split; [|now apply Forall_map].
  cbn [unfold_judgment unfold_tm rule_tm unfold_side map]. now rewrite unfold_instantiate_ty.
Qed.

(* A symbol either keeps its head at the translated interface or is replaced
   by a body derivable at that interface in the target registry. *)
Definition unfolding_symbol_action Σ Σ' : Prop :=
  forall i D A, symbol Σ i = Some (D, A) ->
    if i =? h then derivable Σ' (j_tm (Ctx D) b (T A))
    else symbol Σ' i = Some (Ctx D, T A).

Lemma unfold_operation_rule Σ Σ' Γ i s B ps :
  definitions_ok Σ' ->
  unfolding_symbol_action Σ Σ' ->
  rule_tm Σ Γ (op i s) = Some (ps, B) ->
  unfolded_rule_premises Σ' ps -> derivable Σ' (J' (j_tm Γ (op i s) B)).
Proof.
  intros checked symbols. cbn [rule_tm].
  destruct (symbol Σ i) as [[D A]|] eqn:source; [|discriminate].
  intros [= <- <-] premises.
  pose proof (Forall_inv premises) as args.
  change (derivable Σ' (j_sub (Ctx Γ) (Args s) (Ctx D))) in args.
  specialize (symbols i D A source).
  cbn [unfold_judgment unfold_tm]. rewrite unfold_instantiate_ty.
  destruct (i =? h) eqn:expand.
  - change (derivable Σ'
      (j_tm (Ctx Γ) (sub (opaque_argument (Args s)) b) ((T A)[^ Args s]))).
    destruct (checked_term_scope Σ' checked _ _ _ symbols) as (_ & scoped & _).
    rewrite <- (substitution_length Σ' _ _ _ args) in scoped.
    rewrite opaque_application_substitution by exact scoped.
    exact (substitute_complete_term Σ' checked _ _ _ _ _ args symbols).
  - apply term_derivation_iff. exists [j_sub (Ctx Γ) (Args s) (Ctx D)].
    split; [cbn [rule_tm]; now rewrite symbols|now constructor].
Qed.
End Rules.
