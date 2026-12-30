(* Scope of the components and results of derivable typing judgments. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowMoveScope ArrowTensorScope CompositeScope
  MorphismComponentScope MorphismScope NamedScope PartSourceScope RuleResultScope RuleScope
  ScopePremises ScopeTraversal SelfPullSubstitution SymbolScope WhiskScope.
Import ListNotations.

(* Scope of the generated contraction points outside morphism telescopes. *)

Local Lemma contraction_point_eq K K' :
  Some K = Some K' -> point_ K' = point_ K.
Proof. now intros [= <-]. Qed.

Lemma equality_point_scope Γ lf g A u K :
  contracts_to Γ (ePt lf g A u) = Some K ->
  scoped_tel (length Γ) (ePt lf g A u) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row [base point].
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  split; [|now split]. apply refl_scope; [|exact point].
  pose proof (view_scope _ _ base) as scoped.
  destruct (faces (view A)); [now apply scoped_view_unchanged_gap|exact scoped].
Qed.

Lemma lift_point_scope Γ P s K :
  contracts_to Γ (eLift P s) = Some K ->
  scoped_tel (length Γ) (eLift P s) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate.
  all: intros row [signature args]; rewrite (contraction_point_eq _ _ row); cbn [point_].
  all: unfold lifts, scoped_args; rewrite scoped_all_map; apply scoped_all_iff_Forall, Forall_forall;
    intros i _; now split.
Qed.

Lemma arrow_point_scope Γ Xs Ys A bs p q r K :
  contracts_to Γ (eArr Xs Ys A bs p q r) = Some K ->
  scoped_tel (length Γ) (eArr Xs Ys A bs p q r) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row display.
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  unfold scoped_args. rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
  intros i _. exact display.
Qed.

Lemma residual_point_scope Γ lf A C Ws t K :
  contracts_to Γ (eRes lf A C Ws t) = Some K ->
  scoped_tel (length Γ) (eRes lf A C Ws t) -> scoped_args (length Γ) (point_ K).
Proof.
  cbn [contracts_to]. intros row display.
  rewrite (contraction_point_eq _ _ row). cbn [point_].
  exact (conj display (conj display I)).
Qed.

(* Scope of the displayed arrow result types and their computed terms. *)

Local Lemma arrow_row_scope_inputs Σ Γ Xs Ys Z bs p q r i ps A :
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps,A) ->
  let H := arr_hom Xs Ys Z bs in let n := length Xs in
  let a := arr Xs Ys Z bs p q r in
  ps = [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
        j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] /\
  A = arr_part Xs Ys Z bs p q r i (a 0) (a 1) (a 2).
Proof.
  cbn [rule_tm]. destruct (i <? 4); [|discriminate].
  intros row. split.
  - exact (f_equal (fun slot => match slot with Some (premises,_) => premises | None => [] end) (eq_sym row)).
  - exact (f_equal (fun slot => match slot with Some (_,result) => result | None => star end) (eq_sym row)).
Qed.

Local Lemma arrow_display_scope Σ Γ Xs Ys Z bs p q r i ps A :
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps,A) ->
  Forall full_premise_scope ps ->
  scoped_hom (length Γ) (arr_hom Xs Ys Z bs).
Proof.
  intros row scopes. destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> _].
  apply ty_of_scope. exact (Logic.proj2 (Logic.proj1 (Forall_inv scopes))).
Qed.

Lemma arrow_cell_result_scope Σ Γ Xs Ys Z bs p q r :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r 0).
Proof.
  unfold term_row_result_scope. intros A ps row _ scoped _.
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  exact (Logic.proj2 (Logic.proj1 (Forall_inv scoped))).
Qed.

Lemma arrow_end_result_scope Σ Γ Xs Ys Z bs p q r b :
  let H := arr_hom Xs Ys Z bs in
  let c := arr Xs Ys Z bs p q r 0 in
  scoped_tm (length Γ) (term (at_end (the_I (length Xs)) b (Cel H c))) ->
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r (if b then 2 else 1)).
Proof.
  cbn zeta. intros endpoint. unfold term_row_result_scope.
  intros A ps row _ scoped _.
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  destruct b; cbn [arr_part].
  - apply eqT_scope; [|exact endpoint|].
    all: destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail scoped))) as [q_scope type_scope]; assumption.
  - apply eqT_scope; [|exact endpoint|].
    all: destruct (Forall_inv (Forall_inv_tail scoped)) as [p_scope type_scope]; assumption.
Qed.

Theorem arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r (b : bool) :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r (if b then 2 else 1)).
Proof.
  intros A ps row derived scoped display.
  assert (shape : scoped_hom (length Γ) (arr_hom Xs Ys Z bs)).
  { exact (arrow_display_scope _ _ _ _ _ _ _ _ _ _ _ _ row scoped). }
  assert (endpoint : scoped_tm (length Γ)
    (term (at_end (the_I (length Xs)) b (Cel (arr_hom Xs Ys Z bs) (arr Xs Ys Z bs p q r 0))))).
  { apply (arrow_endpoint_scope (length Γ) Xs Ys Z); [reflexivity|exact shape|exact display]. }
  exact (arrow_end_result_scope Σ Γ Xs Ys Z bs p q r b endpoint A ps row derived scoped display).
Qed.

Lemma arrow_comparison_result_scope Σ Γ Xs Ys Z bs p q r :
  let H := arr_hom Xs Ys Z bs in
  let n := length Xs in let I := the_I n in
  let a := arr Xs Ys Z bs p q r in let c := Cel H (a 0) in
  scoped_tm (length Γ)
    (arrow_move I c p (a 1) q (a 2)) ->
  term_row_result_scope Σ Γ (a 3).
Proof.
  cbn zeta. intros move. unfold term_row_result_scope. intros A ps row _ scoped _.
  destruct (arrow_row_scope_inputs _ _ _ _ _ _ _ _ _ _ _ _ row) as [-> ->].
  destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail scoped)))) as [r_scope type_scope].
  cbn [eq_ scoped_ty]. exact (conj type_scope (conj move r_scope)).
Qed.

Lemma arrow_last_result_scope Σ Γ Xs Ys Z bs p q r :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r 3).
Proof.
  intros A ps row derived scoped display.
  set (H := arr_hom Xs Ys Z bs).
  set (n := length Xs). set (I := the_I n).
  set (a := arr Xs Ys Z bs p q r).
  set (c := Cel H (a 0)).
  assert (H_scope : scoped_hom (length Γ) H).
  { exact (arrow_display_scope _ _ _ _ _ _ _ _ _ _ _ _ row scoped). }
  assert (located : valid_slot I H).
  { unfold valid_slot, I, H, arr_hom, the_I. cbn [base_of I_at].
    split; [discriminate|]. cbn [inputs base_of]. unfold n. rewrite length_app. cbn [length]. lia. }
  pose proof display as payload. destruct payload as (_ & _ & _ & _ & p_scope & q_scope & _).
  assert (comparison : scoped_tm (length Γ) (arrow_move I c p (a 1) q (a 2))).
  { apply arrow_move_scope.
    - reflexivity.
    - exact located.
    - apply the_I_scope.
    - exact (conj H_scope display).
    - exact p_scope.
    - exact display.
    - exact q_scope.
    - exact display. }
  exact (arrow_comparison_result_scope Σ Γ Xs Ys Z bs p q r comparison A ps row derived scoped display).
Qed.

Theorem arrow_result_scope Σ Γ Xs Ys Z bs p q r i :
  term_row_result_scope Σ Γ (arr Xs Ys Z bs p q r i).
Proof.
  destruct i as [|[|[|[|i]]]].
  - apply arrow_cell_result_scope.
  - exact (arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r false).
  - exact (arrow_endpoint_result_scope Σ Γ Xs Ys Z bs p q r true).
  - apply arrow_last_result_scope.
  - intros A ps row. discriminate.
Qed.

(* The generated residual and evaluation terms stay within their ambient scope. *)

Lemma res_sg_scope n lf A C :
  scoped_tm n A -> scoped_tm n C -> scoped_sg n (res_sg lf A C).
Proof.
  intros domain codomain.
  pose proof (Logic.proj2 (wk_tm_scope_iff A n 1) domain) as under_domain.
  pose proof (Logic.proj2 (wk_tm_scope_iff C n 1) codomain) as under_codomain.
  destruct lf.
  - change (scoped_ty (1+n) (maps [wk 1 A; var 0] (wk 1 C)) /\ True /\ True).
    cbn [scoped_ty scoped_all]. repeat split; try assumption; cbn [scoped_tm]; lia.
  - change (scoped_ty (1+n) (maps [var 0; wk 1 A] (wk 1 C)) /\ True /\ True).
    cbn [scoped_ty scoped_all]. repeat split; try assumption; cbn [scoped_tm]; lia.
Qed.

Lemma eval_at_scope n lf A C Ws f :
  scoped_tm n A -> scoped_tm n C -> scoped_args n Ws -> scoped_tm n f ->
  scoped_tm n (eval_at lf A C Ws f).
Proof.
  intros domain codomain inputs arrow.
  pose proof (res_sg_scope n lf A C domain codomain) as signature.
  assert (object_scope : scoped_tm n (resid lf A C)) by exact signature.
  assert (eval_scope : scoped_tm n (gen (res_sg lf A C) 1)) by exact signature.
  unfold eval_at.
  destruct lf.
  - pose proof (map_cel_hom_scope n [A;resid true A C] C (gen (res_sg true A C) 1) (conj domain (conj object_scope I)) codomain) as shape.
    exact (Logic.proj2 (whisk_insert_scope n (hom_of (map_cel [A;resid true A C] C (gen (res_sg true A C) 1)))
      (gen (res_sg true A C) 1) [A] (resid true A C) [] C Ws f 0 eq_refl shape eval_scope inputs arrow)).
  - pose proof (map_cel_hom_scope n [resid false A C;A] C (gen (res_sg false A C) 1) (conj object_scope (conj domain I)) codomain) as shape.
    exact (Logic.proj2 (whisk_insert_scope n (hom_of (map_cel [resid false A C;A] C (gen (res_sg false A C) 1)))
      (gen (res_sg false A C) 1) [] (resid false A C) [A] C Ws f 1 eq_refl shape eval_scope inputs arrow)).
Qed.

Lemma residual_result_scope Σ Γ lf X Z Ws t i :
  term_row_result_scope Σ Γ (res lf X Z Ws t i).
Proof.
  unfold term_row_result_scope. intros A ps row _ _ [domain [codomain [inputs arrow]]].
  cbn [rule_tm] in row. destruct (i <? 2); [|discriminate].
  injection row as _ <-. unfold res_part. destruct i.
  - split; [exact inputs|]. exact (res_sg_scope (length Γ) lf X Z domain codomain).
  - apply eqT_scope.
    + split; [|exact codomain]. destruct lf; [now split|].
      apply scoped_all_app. now split.
    + apply eval_at_scope; try assumption. exact (conj domain (conj codomain (conj inputs arrow))).
    + exact arrow.
Qed.

(* Scope of derivable context, type, term, argument-list, and substitution judgments. *)

Local Lemma checked_identity_components : identity_component_scope.
Proof. exact (identity_component_scope_from_sources ordinary_component_sources_scoped self_pull_scope). Qed.

Local Lemma checked_morphism_components : morphism_component_scope.
Proof.
  apply morphism_component_scope_from_sources; [exact ordinary_component_sources_scoped|].
  intros n E X p E_scope X_scope p_scope.
  exact (Logic.proj1 (self_pull_scope n E X p E_scope X_scope p_scope)).
Qed.

Theorem scoped_registry_term_results Σ : scoped_opaque_registry Σ -> term_result_scope Σ.
Proof.
  intros registry Γ t.
  destruct t as [x|Θ A s|h s|E C p e|E C p|b g A x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i].
  - apply variable_result_scope.
  - apply coherence_result_scope.
  - apply operation_result_scope; [exact kernel_symbols_scoped|exact registry].
  - apply contraction_result_scope.
  - apply contraction_beta_result_scope.
    destruct (motive_tel E) as [lf g A u|P s|P s|Xs Ys A bs p' q r|lf A B Ws t].
    + intros K row _ _. exact (equality_point_scope Γ lf g A u K row).
    + intros K row _ _. exact (lift_point_scope Γ P s K row).
    + exact (morphism_point_scope checked_identity_components Σ Γ P s).
    + intros K row _ _. exact (arrow_point_scope Γ Xs Ys A bs p' q r K row).
    + intros K row _ _. exact (residual_point_scope Γ lf A B Ws t K row).
  - apply inverse_result_scope.
  - apply generator_result_scope.
  - apply (lift_result_scope checked_identity_components checked_morphism_components).
  - apply arrow_result_scope.
  - apply residual_result_scope.
Qed.

Theorem checked_registry_term_results Σ : definitions_ok Σ -> term_result_scope Σ.
Proof.
  intros defined. apply scoped_registry_term_results.
  exact (definitions_ok_scoped_registry scoped_registry_term_results Σ defined).
Qed.

Theorem checked_symbol_scope Σ h Δ A :
  definitions_ok Σ -> symbol Σ h = Some (Δ, A) -> scoped_ty (length Δ) A.
Proof.
  intros checked found.
  apply (symbol_result_scope Σ h Δ A kernel_symbols_scoped); [|exact found].
  exact (definitions_ok_scoped_registry scoped_registry_term_results Σ checked).
Qed.

Section CheckedRegistry.
Context (Σ : list opaque) (defined : definitions_ok Σ).

Theorem checked_context_scope Γ :
  derivable Σ (j_ctx Γ) -> scoped_ctx 0 Γ.
Proof. exact (derivable_context_scope Σ (checked_registry_term_results Σ defined) Γ). Qed.

Theorem checked_type_scope Γ A :
  derivable Σ (j_ty Γ A) -> scoped_ctx 0 Γ /\ scoped_ty (length Γ) A.
Proof. exact (derivable_type_scope Σ (checked_registry_term_results Σ defined) Γ A). Qed.

Theorem checked_term_scope Γ t A :
  derivable Σ (j_tm Γ t A) -> scoped_ctx 0 Γ /\ scoped_tm (length Γ) t /\ scoped_ty (length Γ) A.
Proof. exact (derivable_term_scope Σ (checked_registry_term_results Σ defined) Γ t A). Qed.

Theorem checked_arguments_scope Γ s Δ :
  derivable Σ (j_args Γ s Δ) -> scoped_ctx 0 Γ /\
  scoped_args (length Γ) s /\ scoped_ctx (length Γ) Δ /\ length s = length Δ.
Proof. exact (derivable_arguments_scope Σ (checked_registry_term_results Σ defined) Γ s Δ). Qed.

Theorem checked_substitution_scope Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> scoped_ctx 0 Γ /\ scoped_ctx 0 Δ /\
  scoped_args (length Γ) s /\ length s = length Δ.
Proof. exact (derivable_substitution_scope Σ (checked_registry_term_results Σ defined) Γ s Δ). Qed.
End CheckedRegistry.
