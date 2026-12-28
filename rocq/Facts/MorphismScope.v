(* Scope of morphism lists and result rows, given scope of the individual components. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleResultScope RuleScope RuleWidths
  ScopePremises ScopeTraversal SubstitutionJudgment.

(* The local obligations include the checked signature and the exact lengths of
   the substitutions and preceding components. *)
Definition identity_component_scope :=
  forall n m d es e j σ ones,
    j < mor_size e ->
    all_entries m [] [] None (e :: es) ->
    scoped_sg n (Sg d (e :: es)) -> scoped_ctx n (sg_ctx (e :: es)) ->
    length σ = total entry_size (e :: es) -> scoped_args n σ ->
    length ones = total mor_size es + j -> scoped_args n ones ->
    scoped_tm n (one_comp d es e j σ ones).

Definition morphism_component_scope :=
  forall n m d es e j σ τ h ones,
    j < mor_size e ->
    all_entries m [] [] None (e :: es) ->
    scoped_sg n (Sg d (e :: es)) -> scoped_ctx n (sg_ctx (e :: es)) ->
    length σ = total entry_size (e :: es) -> scoped_args n σ ->
    length τ = total entry_size (e :: es) -> scoped_args n τ ->
    length h = total mor_size es + j -> scoped_args n h ->
    length ones = total mor_size es + j -> scoped_args n ones ->
    scoped_ty n (comp_ty d es e j σ τ h ones).

Local Lemma signature_tail_context n e es :
  scoped_ctx n (sg_ctx (e :: es)) -> scoped_ctx n (sg_ctx es).
Proof.
  cbn [sg_ctx]. rewrite scoped_ctx_app. tauto.
Qed.

Local Lemma add_identity_components_scope
    (component : identity_component_scope) n m d e es σ :
  all_entries m [] [] None (e :: es) ->
  scoped_sg n (Sg d (e :: es)) -> scoped_ctx n (sg_ctx (e :: es)) ->
  length σ = total entry_size (e :: es) -> scoped_args n σ ->
  forall count j ones, j + count <= mor_size e ->
    length ones = total mor_size es + j -> scoped_args n ones ->
    scoped_args n
      (fold_left (fun ones k => one_comp d es e k σ ones :: ones) (seq j count) ones).
Proof.
  intros entries_ok signature context width args count.
  induction count as [|count IH]; intros j ones bound size scoped; [exact scoped|].
  cbn [seq fold_left].
  apply IH.
  - lia.
  - cbn [length]. lia.
  - split; [|exact scoped].
    eapply component; try eassumption. lia.
Qed.

Lemma one_mor_scope (component : identity_component_scope) n m d es σ :
  all_entries m [] [] None es ->
  scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  scoped_args n (one_mor d es σ).
Proof.
  revert σ. induction es as [|e es IH]; [intros; exact I|].
  intros σ entries_ok signature context width args.
  assert (tail_ok : all_entries m [] [] None es) by now inversion entries_ok.
  assert (tail_width : length (skipn (entry_size e) σ) = total entry_size es).
  { rewrite length_skipn, width. cbn [total]. lia. }
  pose proof (IH _ tail_ok (Logic.proj2 signature) (signature_tail_context _ _ _ context)
    tail_width (scoped_args_skipn _ _ _ args)) as tail_scope.
  cbn [one_mor].
  apply (add_identity_components_scope component n m d e es σ);
    try assumption; try lia.
  rewrite one_mor_length. lia.
Qed.

Lemma mor_ty_scope (component : morphism_component_scope) n m d es i σ τ h ones :
  i < total mor_size es ->
  all_entries m [] [] None es ->
  scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> scoped_args n σ ->
  length τ = total entry_size es -> scoped_args n τ ->
  length h = i -> scoped_args n h ->
  length ones = total mor_size es -> scoped_args n ones ->
  scoped_ty n (mor_ty d es i σ τ h ones).
Proof.
  revert i σ τ h ones.
  induction es as [|e es IH]; [intros; exact I|].
  intros i σ τ h ones bound entries_ok signature context σ_width σ_scope τ_width τ_scope
    h_width h_scope ones_width ones_scope.
  cbn [mor_ty].
  destruct (total mor_size es <=? i) eqn:in_last.
  - apply Nat.leb_le in in_last.
    eapply component; try eassumption.
    + cbn [total] in bound. lia.
    + lia.
    + rewrite length_skipn, ones_width. cbn [total] in *. lia.
    + now apply scoped_args_skipn.
  - apply Nat.leb_gt in in_last.
    eapply IH; try eassumption.
    + now inversion entries_ok.
    + exact (Logic.proj2 signature).
    + now apply signature_tail_context with (e := e).
    + rewrite length_skipn, σ_width. cbn [total]. lia.
    + now apply scoped_args_skipn.
    + rewrite length_skipn, τ_width. cbn [total]. lia.
    + now apply scoped_args_skipn.
    + rewrite length_skipn, ones_width. cbn [total]. lia.
    + now apply scoped_args_skipn.
Qed.

Local Lemma scope_signature_context Γ P :
  full_premise_scope (j_ctx (sg_ctx (entries P) ++ Γ)) ->
  scoped_ctx (length Γ) (sg_ctx (entries P)).
Proof.
  intros [context _].
  apply scoped_ctx_app in context as [scope _]. now rewrite Nat.add_0_r in scope.
Qed.

Lemma morphism_point_scope (component : identity_component_scope) Σ Γ P s K :
  contracts_to Γ (eMor P s) = Some K ->
  Forall (derivable Σ) (premises K) -> Forall full_premise_scope (premises K) ->
  scoped_tel (length Γ) (eMor P s) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to].
  destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:checked; [|discriminate].
  intros [= <-] derived scope [signature args].
  cbn [premises point_] in *.
  pose proof (side_derivation Σ _ (Forall_inv derived)) as [entries_ok _].
  pose proof (scope_signature_context Γ P (Forall_inv (Forall_inv_tail scope))) as context.
  apply scoped_all_app. split; [|exact args].
  eapply one_mor_scope; try eassumption.
  - now destruct P.
  - rewrite <- sg_ctx_length. now apply (subst_ok_length Γ s _ ps).
Qed.

Lemma morphism_beta_result_scope (component : identity_component_scope) Σ Γ P s C p :
  term_row_result_scope Σ Γ (conb (eMor P s) C p).
Proof.
  apply contraction_beta_result_scope.
  exact (morphism_point_scope component Σ Γ P s).
Qed.

Local Lemma signature_generated_scope n P :
  scoped_sg n P -> scoped_args n (gens P).
Proof.
  intro signature. unfold gens, scoped_args.
  rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
  intros i _. exact signature.
Qed.

Local Lemma signature_lifted_scope n P s i :
  scoped_sg n P -> scoped_args n s -> scoped_args n (lifts P s i).
Proof.
  intros signature args. unfold lifts, scoped_args.
  rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
  intros j _. now split.
Qed.

Lemma lift_result_scope (identity : identity_component_scope)
    (component : morphism_component_scope) Σ Γ P s i :
  term_row_result_scope Σ Γ (lft P s i).
Proof.
  intros A ps row derived scope [signature args].
  cbn [rule_tm] in row.
  destruct (i <? sg_mor P) eqn:bound; [|discriminate].
  apply Nat.ltb_lt in bound.
  assert (premises_eq : ps = j_side (s_signature P) :: sg_ok Γ P ++
    [j_args Γ s (sg_ctx (entries P))]).
  { destruct (dir_of P); now injection row. }
  subst ps.
  pose proof (side_derivation Σ _ (Forall_inv derived)) as placed.
  assert (exists m, all_entries m [] [] None (entries P)) as [m entries_ok]
    by (inversion placed; subst; eauto).
  pose proof (Forall_inv_tail derived) as tail_derived.
  apply Forall_app in tail_derived as [_ tail_derived].
  pose proof (arguments_length Σ Γ _ _ (Forall_inv tail_derived)) as width.
  rewrite sg_ctx_length in width.
  pose proof (scope_signature_context Γ P (Forall_inv (Forall_inv_tail scope))) as context.
  assert (gen_width : length (gens P) = total entry_size (entries P)).
  { unfold gens, sg_size. now rewrite length_map, length_rev, length_seq. }
  assert (lift_width : length (lifts P s i) = i).
  { unfold lifts. now rewrite length_map, length_rev, length_seq. }
  pose proof (signature_generated_scope _ _ signature) as generated.
  pose proof (signature_lifted_scope _ _ _ i signature args) as lifted.
  assert (signature_shape : scoped_sg (length Γ) (Sg (dir_of P) (entries P)))
    by now destruct P.
  destruct (dir_of P); injection row as <-.
  all: eapply mor_ty_scope; try eassumption.
  all: try apply one_mor_length.
  all: eapply one_mor_scope; eassumption.
Qed.
