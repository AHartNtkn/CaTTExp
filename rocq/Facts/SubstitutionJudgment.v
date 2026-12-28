(* Def 4. The structural substitution rules and their generated premises. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import Substitution FiniteSubstitution.

Lemma arguments_empty_iff Σ Γ :
  derivable Σ (j_args Γ [] []) <-> derivable Σ (j_ctx Γ).
Proof.
  split.
  - intros H. inversion H as [? ps R premises]; subst.
    inversion R; subst. now inversion premises.
  - intros ctx. eapply derive; [apply r_args_empty | now constructor].
Qed.

Lemma arguments_ext_iff Σ Γ s Δ t A :
  derivable Σ (j_args Γ (t :: s) (A :: Δ)) <->
  derivable Σ (j_args Γ s Δ) /\ derivable Σ (j_tm Γ t (A[^ s])).
Proof.
  split.
  - intros H. inversion H as [? ps R premises]; subst.
    inversion R; subst. now rewrite !Forall_cons_iff in premises.
  - intros [tail arg]. eapply derive; [apply r_args_ext | now repeat constructor].
Qed.

Lemma arguments_premises_iff Σ Γ s Δ :
  derivable Σ (j_args Γ s Δ) <->
  exists ps, subst_ok Γ s Δ = Some ps /\ Forall (derivable Σ) ps.
Proof.
  revert Δ. induction s as [|t s IH]; intros [|A Δ]; cbn [subst_ok].
  - rewrite arguments_empty_iff. split.
    + intros ctx. exists [j_ctx Γ]. now repeat constructor.
    + intros [ps [eq premises]]. inversion eq; subst. now inversion premises.
  - split; [|now intros [? [impossible _]]].
    intros H. inversion H as [? ? R]; inversion R.
  - split; [|now intros [? [impossible _]]].
    intros H. inversion H as [? ? R]; inversion R.
  - rewrite arguments_ext_iff, IH. split.
    + intros [[ps [args tail]] arg]. rewrite args. exists (j_tm Γ t (A[^ s]) :: ps).
      split; [reflexivity | now constructor].
    + destruct (subst_ok Γ s Δ) as [ps|] eqn:args; [|now intros [? [impossible _]]].
      intros [ps' [eq premises]]. inversion eq; subst. inversion premises; subst.
      split; [now exists ps | assumption].
Qed.

Lemma arguments_length Σ Γ s Δ : derivable Σ (j_args Γ s Δ) -> length s = length Δ.
Proof.
  revert Δ. induction s as [|t s IH]; intros [|A Δ] H.
  - reflexivity.
  - inversion H as [? ? R]; inversion R.
  - inversion H as [? ? R]; inversion R.
  - apply arguments_ext_iff in H as [tail _]. cbn. now rewrite (IH Δ tail).
Qed.

Lemma arguments_source Σ Γ s Δ : derivable Σ (j_args Γ s Δ) -> derivable Σ (j_ctx Γ).
Proof.
  revert Δ. induction s as [|t s IH]; intros [|A Δ] H.
  - now apply arguments_empty_iff in H.
  - inversion H as [? ? R]; inversion R.
  - inversion H as [? ? R]; inversion R.
  - apply arguments_ext_iff in H as [tail _]. now apply (IH Δ).
Qed.

Lemma substitution_iff Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) <->
  derivable Σ (j_ctx Δ) /\ derivable Σ (j_args Γ s Δ).
Proof.
  split.
  - intros H. inversion H as [? ps R premises]; subst.
    inversion R; subst. now rewrite !Forall_cons_iff in premises.
  - intros [target args]. eapply derive; [apply r_sub | now repeat constructor].
Qed.

Lemma substitution_empty_iff Σ Γ :
  derivable Σ (j_sub Γ [] []) <-> derivable Σ (j_ctx Γ).
Proof.
  rewrite substitution_iff, arguments_empty_iff. split; [tauto |].
  intros source. split; [|exact source]. eapply derive; [apply r_empty | constructor].
Qed.

Local Lemma context_type Σ Γ A :
  derivable Σ (j_ctx (A :: Γ)) -> derivable Σ (j_ty Γ A).
Proof.
  intros H. inversion H as [? ps R premises]; subst.
  inversion R; subst. now inversion premises.
Qed.

Local Lemma type_context Σ Γ A : derivable Σ (j_ty Γ A) -> derivable Σ (j_ctx Γ).
Proof.
  induction A as [|Xs Z|k g B IH t u]; intros H;
    inversion H as [? ps R premises]; subst; inversion R; subst; inversion premises; subst; auto.
Qed.

Lemma substitution_ext_iff Σ Γ s Δ t A :
  derivable Σ (j_ctx (A :: Δ)) ->
  (derivable Σ (j_sub Γ (t :: s) (A :: Δ)) <->
   derivable Σ (j_sub Γ s Δ) /\ derivable Σ (j_tm Γ t (A[^ s]))).
Proof.
  intros target. rewrite !substitution_iff, arguments_ext_iff.
  pose proof (type_context Σ Δ A (context_type Σ Δ A target)). tauto.
Qed.

Lemma substitution_premises_iff Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) <->
  derivable Σ (j_ctx Δ) /\
  exists ps, subst_ok Γ s Δ = Some ps /\ Forall (derivable Σ) ps.
Proof. now rewrite substitution_iff, arguments_premises_iff. Qed.

Lemma substitution_source Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> derivable Σ (j_ctx Γ).
Proof. intros H. apply substitution_iff in H as [_ args]. now apply arguments_source in args. Qed.

Lemma substitution_target Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> derivable Σ (j_ctx Δ).
Proof. intros H. now apply substitution_iff in H as [target _]. Qed.

Lemma substitution_length Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> length s = length Δ.
Proof. intros H. apply substitution_iff in H as [_ args]. now apply arguments_length in args. Qed.

Lemma substitution_append_identity_type n s A : scoped_ty (length s + n) A ->
  A[^ s ++ ids n] = A[^ s].
Proof.
  intros scope. apply (sub_ty_agree _ _ _ _ scope).
  intros i bound. unfold at_. destruct (Nat.lt_ge_cases i (length s)) as [in_args | in_base].
  - rewrite app_nth1 by assumption. now apply nth_indep.
  - rewrite app_nth2 by lia. rewrite (nth_overflow s) by lia.
    transitivity (at_ (ids n) (i - length s)).
    + apply nth_indep. unfold ids. rewrite length_map, length_seq. lia.
    + apply at_ids. lia.
Qed.

Local Lemma variable_list_at n len i : i < len -> at_ (map var (seq n len)) i = var (n + i).
Proof.
  revert n i. induction len as [|len IH]; intros n [|i] bound; try lia.
  - cbn [at_ seq map nth]. now rewrite Nat.add_0_r.
  - change (at_ (map var (seq (S n) len)) i = var (n + S i)).
    rewrite IH by lia. f_equal. lia.
Qed.

Local Lemma substitution_variable_suffix Σ Δ prefix :
  derivable Σ (j_ctx (prefix ++ Δ)) -> scoped_ctx 0 Δ ->
  derivable Σ (j_args (prefix ++ Δ) (map var (seq (length prefix) (length Δ))) Δ).
Proof.
  revert prefix. induction Δ as [|A Δ IH]; intros prefix ctx scope.
  - cbn [length seq map]. now apply arguments_empty_iff.
  - change (scoped_ty (length Δ + 0) A /\ scoped_ctx 0 Δ) in scope.
    destruct scope as [head tail]. rewrite Nat.add_0_r in head.
    cbn [length seq map]. apply arguments_ext_iff. split.
    + specialize (IH (prefix ++ [A])).
      rewrite <- app_assoc, length_app in IH. cbn [app length] in IH.
      rewrite Nat.add_1_r in IH. now apply IH.
    + replace (A[^ map var (seq (S (length prefix)) (length Δ))]) with (wk_ty (S (length prefix)) A).
      * eapply (derive Σ _ [j_ctx (prefix ++ A :: Δ)]); [apply r_tm| now constructor]. cbn [rule_tm].
        rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      * unfold wk_ty. rewrite ren_ty_as_sub. eapply sub_ty_agree; [exact head |].
        intros i bound. symmetry. now apply variable_list_at.
Qed.

(* Relating arguments for an open telescope to a substitution for the entire
   context. Length and scope ensure that the identity list starts at its base. *)
Lemma arguments_append_identity_iff Σ Γ s Δ :
  length s = length Δ -> scoped_ctx (length Γ) Δ ->
  (derivable Σ (j_args Γ (s ++ ids (length Γ)) (Δ ++ Γ)) <->
   derivable Σ (j_args Γ s Δ) /\ derivable Σ (j_args Γ (ids (length Γ)) Γ)).
Proof.
  revert Δ. induction s as [|t s IH]; intros [|A Δ] size scope;
    cbn [app length] in *; try discriminate.
  - rewrite arguments_empty_iff. split.
    + intros id. split; [now apply (arguments_source _ _ _ _ id) | exact id].
    + now intros [_ id].
  - change (scoped_ty (length Δ + length Γ) A /\ scoped_ctx (length Γ) Δ) in scope.
    destruct scope as [head tail]. injection size as len. rewrite <- len in head.
    rewrite !arguments_ext_iff, (IH _ len tail), substitution_append_identity_type by assumption.
    tauto.
Qed.


Lemma substitution_identity Σ Γ :
  derivable Σ (j_ctx Γ) -> scoped_ctx 0 Γ -> derivable Σ (j_sub Γ (ids (length Γ)) Γ).
Proof.
  intros ctx scope. apply substitution_iff. split; [exact ctx |].
  exact (substitution_variable_suffix Σ Γ [] ctx scope).
Qed.

Lemma substitution_telescope_iff Σ Γ s Δ :
  scoped_ctx 0 Γ -> scoped_ctx (length Γ) Δ ->
  derivable Σ (j_ctx (Δ ++ Γ)) ->
  (derivable Σ (j_args Γ s Δ) <-> derivable Σ (j_sub Γ (s ++ ids (length Γ)) (Δ ++ Γ))).
Proof.
  intros base telescope target. rewrite substitution_iff. split.
  - intros args. split; [exact target |].
    rewrite arguments_append_identity_iff by (assumption || now apply arguments_length in args).
    split; [exact args |].
    apply (substitution_variable_suffix Σ Γ []); [eapply arguments_source; exact args | exact base].
  - intros [_ full].
    pose proof (arguments_length _ _ _ _ full) as len. rewrite !length_app in len.
    unfold ids in len. rewrite length_map, length_seq in len.
    apply arguments_append_identity_iff in full; [tauto | lia | exact telescope].
Qed.
