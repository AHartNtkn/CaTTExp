(* Scope of a rule's raw typing inputs, using scope of its premises. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope Presupposition RuleWidths ScopePremises ScopeTraversal
  SignatureScope SubstitutionJudgment.
Import ListNotations.

Local Lemma scoped_faces_components n bs :
  scoped_all (fun b : tm * tm => scoped_tm n (fst b) /\ scoped_tm n (snd b)) bs <->
  scoped_faces scoped_tm n bs.
Proof. induction bs as [|[t u] bs IH]; cbn [scoped_all scoped_faces fst snd]; [reflexivity|tauto]. Qed.

Local Lemma scoped_arrow_display n Xs Ys Z bs p q r :
  scoped_ty n (ty_of (arr_hom Xs Ys Z bs)) ->
  scoped_tm n p -> scoped_tm n q -> scoped_tm n r ->
  scoped_tel n (eArr Xs Ys Z bs p q r).
Proof.
  unfold ty_of, arr_hom. cbn [faces gap_of base_of base_ty].
  rewrite scoped_ty_of_faces, scoped_all_map.
  cbn [fst snd scoped_ty scoped_tel].
  rewrite scoped_faces_components, scoped_all_app. cbn [scoped_all].
  tauto.
Qed.

Local Lemma scoped_residual_display n (lf : bool) X Z Ws t :
  scoped_ty n (maps (if lf then X :: Ws else Ws ++ [X]) Z) ->
  scoped_tm n t -> scoped_tel n (eRes lf X Z Ws t).
Proof.
  destruct lf; cbn [scoped_ty scoped_tel scoped_all]; [tauto|].
  rewrite scoped_all_app. cbn [scoped_all]. tauto.
Qed.

Local Lemma scope_term_head Γ t A ps :
  Forall full_premise_scope (j_tm Γ t A :: ps) -> scoped_tm (length Γ) t.
Proof. intro scoped. exact (Logic.proj1 (Forall_inv scoped)). Qed.

Local Lemma scope_type_head Γ A ps :
  Forall full_premise_scope (j_ty Γ A :: ps) -> scoped_ty (length Γ) A.
Proof. intro scoped. exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))). Qed.

Lemma side_derivation Σ s :
  derivable Σ (j_side s) -> side_holds s.
Proof. inversion 1 as [J ps row _]; subst. now inversion row. Qed.

Local Lemma subst_ok_args_scoped Γ s Δ ps :
  subst_ok Γ s Δ = Some ps -> Forall full_premise_scope ps ->
  scoped_args (length Γ) s.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps; cbn [subst_ok]; try discriminate.
  - exact (fun _ _ => I).
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:computed; [|discriminate].
    intros [= <-] scoped. split.
    + exact (scope_term_head _ _ _ _ scoped).
    + apply (IH Δ tail computed). now apply (Forall_inv_tail scoped).
Qed.

Local Lemma contraction_premises_eq K K' :
  Some K = Some K' -> premises K' = premises K.
Proof. now intros [= <-]. Qed.

Lemma contraction_input_scope Σ Γ E K :
  contracts_to Γ E = Some K ->
  Forall (derivable Σ) (premises K) -> Forall full_premise_scope (premises K) ->
  scoped_tel (length Γ) E.
Proof.
  destruct E as [lf g A u|P s|P s|Xs Ys A bs p q r|lf A C Ws t];
    cbn [contracts_to].
  - intros [= <-] _ scoped. split.
    + exact (scope_type_head _ _ _ scoped).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
  - destruct (dir_of P);
      destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; try discriminate.
    all: intros [= <-] derived scoped;
      pose proof (side_derivation Σ (s_signature P) (Forall_inv derived)) as shape;
      apply Forall_inv_tail in scoped;
      change (Forall full_premise_scope (sg_ok Γ P ++ ps)) in scoped;
      apply Forall_app in scoped as [signature arguments].
    all: split; [now apply first_or_last_scoped|exact (subst_ok_args_scoped Γ s _ _ args arguments)].
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; [|discriminate].
    intros [= <-] derived scoped.
    pose proof (side_derivation Σ (s_any P) (Forall_inv derived)) as shape.
    apply Forall_inv_tail in scoped.
    change (Forall full_premise_scope (sg_ok Γ P ++ ps)) in scoped.
    apply Forall_app in scoped as [signature arguments].
    split; [now apply any_signature_scoped|exact (subst_ok_args_scoped Γ s _ _ args arguments)].
  - intros row _ scoped. rewrite (contraction_premises_eq _ _ row) in scoped.
    cbn [premises] in scoped. eapply scoped_arrow_display.
    + exact (scope_type_head _ _ _ scoped).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail (Forall_inv_tail scoped))).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail scoped)))).
  - intros [= <-] _ scoped. eapply scoped_residual_display.
    + exact (scope_type_head _ _ _ scoped).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
Qed.

Local Lemma scoped_motive_type Γ E K C ps :
  contracts_to Γ E = Some K ->
  Forall full_premise_scope (j_ty (telescope K ++ Γ) C :: ps) ->
  scoped_ty (tel_size E + length Γ) C.
Proof.
  intros row scoped. rewrite <- (contraction_telescope_length Γ E K row), <- length_app.
  exact (scope_type_head _ _ _ scoped).
Qed.

Local Lemma scoped_contraction_display Σ Γ M K C ps :
  contracts_to Γ (motive_tel M) = Some K ->
  Forall (derivable Σ) (premises K) -> Forall full_premise_scope (premises K) ->
  Forall full_premise_scope (j_ty (telescope K ++ Γ) C :: motive_condition Γ K M C :: ps) ->
  scoped_motive (length Γ) M.
Proof.
  intros row derived scoped body.
  pose proof (contraction_input_scope Σ Γ (motive_tel M) K row derived scoped) as telescope_scope.
  destruct M as [E|P s sources d F G]; [exact telescope_scope|].
  destruct telescope_scope as [signature args].
  pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail body))) as data_scope.
  change (natural_data_scope (length (telescope K ++ Γ)) (displayed_families sources d F G)) in data_scope.
  rewrite length_app, (contraction_telescope_length _ _ _ row) in data_scope.
  exact (conj signature (conj args data_scope)).
Qed.

Local Lemma scoped_inverse_terms Γ t s s' l r A B B' L R :
  Forall full_premise_scope [j_tm Γ t A; j_tm Γ s B; j_tm Γ s' B'; j_tm Γ l L; j_tm Γ r R] ->
  scoped_tm (length Γ) t /\ scoped_tm (length Γ) s /\ scoped_tm (length Γ) s' /\
  scoped_tm (length Γ) l /\ scoped_tm (length Γ) r.
Proof.
  intro scoped. repeat
    (first [apply (scope_term_head _ _ _ _ scoped) |
      split; [exact (scope_term_head _ _ _ _ scoped)|apply Forall_inv_tail in scoped]]).
Qed.

Theorem rule_term_input_scope Σ Γ t A ps :
  rule_tm Σ Γ t = Some (ps,A) ->
  Forall (derivable Σ) ps -> Forall full_premise_scope ps -> scoped_tm (length Γ) t.
Proof.
  destruct t as [x|Θ B s|h s|E C p e|E C p|b g B x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i];
    cbn [rule_tm].
  - destruct (nth_error Γ x) as [B|] eqn:lookup; [|discriminate].
    intros _ _ _. cbn [scoped_tm]. apply nth_error_Some. now rewrite lookup.
  - intros [= <- <-] _ scoped. cbn [scoped_tm].
    destruct (Forall_inv scoped) as [[context annotation] _].
    destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail scoped))) as [[_ arguments] _].
    now repeat split.
  - destruct (symbol Σ h) as [[Δ B]|]; [|discriminate].
    intros [= <- <-] _ scoped. exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))).
  - destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:row; [|discriminate].
    intros [= <- <-] derived scoped. apply Forall_app in derived as [tel_derived _].
    apply Forall_app in scoped as [tel_scoped body_scoped].
    cbn [scoped_tm]. split; [exact (scoped_contraction_display Σ Γ E K C _ row tel_derived tel_scoped body_scoped)|].
    split; [exact (scoped_motive_type Γ (motive_tel E) K C _ row body_scoped)|].
    pose proof (Forall_inv_tail (Forall_inv_tail body_scoped)) as point_and_args.
    split; [exact (scope_term_head _ _ _ _ point_and_args)|].
    exact (Logic.proj1 (Forall_inv (Forall_inv_tail point_and_args))).
  - destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:row; [|discriminate].
    intros [= <- <-] derived scoped. apply Forall_app in derived as [tel_derived _].
    apply Forall_app in scoped as [tel_scoped body_scoped].
    cbn [scoped_tm]. split; [exact (scoped_contraction_display Σ Γ E K C _ row tel_derived tel_scoped body_scoped)|].
    split; [exact (scoped_motive_type Γ (motive_tel E) K C _ row body_scoped)|].
    exact (scope_term_head _ _ _ _ (Forall_inv_tail (Forall_inv_tail body_scoped))).
  - destruct B; intros [= <- <-] _ scoped; cbn [scoped_tm].
    + destruct (scope_type_head _ _ _ scoped) as [[left _] right].
      split; [exact I|]. split; [exact left|]. split; [exact right|].
      exact (scoped_inverse_terms _ _ _ _ _ _ _ _ _ _ _ (Forall_inv_tail (Forall_inv_tail scoped))).
    + destruct (scope_type_head _ _ _ scoped) as [base [left right]].
      split; [exact base|]. split; [exact left|]. split; [exact right|].
      exact (scoped_inverse_terms _ _ _ _ _ _ _ _ _ _ _ (Forall_inv_tail scoped)).
    + destruct (scope_type_head _ _ _ scoped) as [base [left right]].
      split; [exact base|]. split; [exact left|]. split; [exact right|].
      exact (scoped_inverse_terms _ _ _ _ _ _ _ _ _ _ _ (Forall_inv_tail scoped)).
  - destruct (i <? sg_size P); [|discriminate].
    intros [= <- <-] derived scoped. cbn [scoped_tm].
    apply first_or_last_scoped.
    + exact (side_derivation Σ (s_signature P) (Forall_inv derived)).
    + exact (Forall_inv_tail scoped).
  - destruct (i <? sg_mor P); [|discriminate].
    destruct (dir_of P); intros [= <- <-] derived scoped;
      pose proof (side_derivation Σ (s_signature P) (Forall_inv derived)) as shape;
      apply Forall_inv_tail in scoped;
      change (Forall full_premise_scope (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in scoped;
      apply Forall_app in scoped as [signature arguments].
    all: split; [now apply first_or_last_scoped| exact (Logic.proj1 (Forall_inv arguments))].
  - destruct (i <? 4); [|discriminate].
    intros [= <- <-] _ scoped. apply scoped_arrow_display.
    + exact (scope_type_head _ _ _ scoped).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail (Forall_inv_tail scoped))).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail scoped)))).
  - destruct (i <? 2); [|discriminate].
    intros [= <- <-] _ scoped. apply (scoped_residual_display (length Γ) lf X Z Ws t).
    + exact (scope_type_head _ _ _ scoped).
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
Qed.

Theorem rule_inputs_scope Σ J ps :
  rule Σ J ps -> Forall (derivable Σ) ps ->
  Forall full_premise_scope ps -> premise_scope J.
Proof.
  intros row derived scoped.
  destruct row as [|Γ A|Γ|Γ Xs Z|Γ k g A t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps computed|s side|Γ P C D condition].
  - exact I.
  - cbn [premise_scope scoped_ctx scoped_bindings]. rewrite Nat.add_0_r.
    destruct (Forall_inv scoped) as [[ctx ty] _]. now split.
  - exact (conj (Logic.proj1 (Forall_inv scoped)) I).
  - split; [exact (Logic.proj1 (Forall_inv scoped))|].
    pose proof (Forall_inv_tail scoped) as term_scopes.
    rewrite Forall_map in term_scopes.
    apply Forall_cons_iff in term_scopes as [output inputs].
    split; [|exact (Logic.proj1 output)].
    apply scoped_all_iff_Forall. eapply Forall_impl; [|exact inputs].
    intros t scoped_t. exact (Logic.proj1 scoped_t).
  - destruct (Forall_inv scoped) as [[ctx ty] _]. split; [exact ctx|].
    split; [exact ty|].
    pose proof (Forall_inv_tail scoped) as term_scopes.
    split; [exact (scope_term_head _ _ _ _ term_scopes)|].
    exact (scope_term_head _ _ _ _ (Forall_inv_tail term_scopes)).
  - exact I.
  - split.
    + exact (scope_term_head _ _ _ _ (Forall_inv_tail scoped)).
    + exact (Logic.proj1 (Forall_inv scoped)).
  - split; [exact (Logic.proj1 (Forall_inv scoped))|].
    exact (Logic.proj1 (Forall_inv (Forall_inv_tail scoped))).
  - apply rule_tm_iff in computed. exact (rule_term_input_scope Σ Γ t A ps computed derived scoped).
  - exact I.
  - exact (displayed_natural_scope Γ P C D condition scoped).
Qed.

(* Only scope of the type computed by the term row remains to be supplied. *)
Definition term_result_scope Σ :=
  forall Γ t A ps, rule_tm Σ Γ t = Some (ps,A) ->
    Forall (derivable Σ) ps -> Forall full_premise_scope ps ->
    scoped_tm (length Γ) t -> scoped_ty (length Γ) A.

Local Lemma derivable_full_scope Σ :
  term_result_scope Σ -> forall J, derivable Σ J -> full_premise_scope J.
Proof.
  intro result_scope. apply derivable_induction.
  intros J ps row derived scoped.
  pose proof (rule_inputs_scope Σ J ps row derived scoped) as input.
  split; [exact input|].
  destruct row; try exact I.
  eapply result_scope; [apply rule_tm_iff; eassumption|exact derived|exact scoped|exact input].
Qed.

Section Derivable.
Context (Σ : list opaque) (results : term_result_scope Σ).

Theorem derivable_context_scope Γ :
  derivable Σ (j_ctx Γ) -> scoped_ctx 0 Γ.
Proof. intros typed. exact (Logic.proj1 (derivable_full_scope Σ results _ typed)). Qed.

Theorem derivable_type_scope Γ A :
  derivable Σ (j_ty Γ A) -> scoped_ctx 0 Γ /\ scoped_ty (length Γ) A.
Proof. intros typed. exact (Logic.proj1 (derivable_full_scope Σ results _ typed)). Qed.

Theorem derivable_term_scope Γ t A :
  derivable Σ (j_tm Γ t A) ->
  scoped_ctx 0 Γ /\ scoped_tm (length Γ) t /\ scoped_ty (length Γ) A.
Proof.
  intros typed. split; [apply derivable_context_scope, (term_context Σ Γ t A typed)|].
  exact (derivable_full_scope Σ results _ typed).
Qed.

Local Lemma derivable_arguments_target_scope Γ s Δ :
  derivable Σ (j_args Γ s Δ) -> scoped_ctx (length Γ) Δ.
Proof.
  revert Δ. induction s as [|t s IH]; intros [|A Δ] typed; try exact I.
  - pose proof (arguments_length Σ Γ [] (A :: Δ) typed). discriminate.
  - apply arguments_ext_iff in typed as [tail term]. split; [|now apply IH].
    pose proof (derivable_full_scope Σ results _ tail) as [args _].
    pose proof (derivable_full_scope Σ results _ term) as [_ target].
    rewrite <- (arguments_length Σ Γ s Δ tail).
    exact (Logic.proj1 (partial_substitution_ty_scope (length Γ) s A args) target).
Qed.

Theorem derivable_arguments_scope Γ s Δ :
  derivable Σ (j_args Γ s Δ) -> scoped_ctx 0 Γ /\
  scoped_args (length Γ) s /\ scoped_ctx (length Γ) Δ /\ length s = length Δ.
Proof.
  intros typed. split; [apply derivable_context_scope, (arguments_context Σ Γ s Δ typed)|].
  split; [exact (Logic.proj1 (derivable_full_scope Σ results _ typed))|].
  split; [exact (derivable_arguments_target_scope Γ s Δ typed)|exact (arguments_length Σ Γ s Δ typed)].
Qed.

Theorem derivable_substitution_scope Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> scoped_ctx 0 Γ /\ scoped_ctx 0 Δ /\
  scoped_args (length Γ) s /\ length s = length Δ.
Proof.
  intros typed. apply substitution_iff in typed as [target args].
  destruct (derivable_arguments_scope Γ s Δ args) as (source & scoped & _ & length_eq).
  split; [exact source|]. split; [now apply derivable_context_scope|]. now split.
Qed.
End Derivable.
