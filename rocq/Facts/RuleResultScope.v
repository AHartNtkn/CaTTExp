(* Scope of several computed result types, independent of signature recovery. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleWidths ScopePremises ScopeTraversal SubstitutionJudgment.
Import ListNotations.

Definition term_row_result_scope Σ Γ t :=
  forall A ps, rule_tm Σ Γ t = Some (ps,A) ->
    Forall (derivable Σ) ps -> Forall full_premise_scope ps ->
    scoped_tm (length Γ) t -> scoped_ty (length Γ) A.

Lemma variable_result_scope Σ Γ x : term_row_result_scope Σ Γ (var x).
Proof.
  unfold term_row_result_scope. intros A ps row derived scoped _.
  cbn [rule_tm] in row. destruct (nth_error Γ x) as [B|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  pose proof (Logic.proj1 (Forall_inv scoped)) as context.
  pose proof (scoped_ctx_lookup 0 Γ x B context lookup) as body.
  assert (x < length Γ) by (apply nth_error_Some; now rewrite lookup).
  rewrite Nat.add_0_r in body.
  replace (length Γ) with (S x + (length Γ - S x)) by lia.
  now apply wk_ty_scope_iff.
Qed.

Lemma coherence_result_scope Σ Γ Θ B s : term_row_result_scope Σ Γ (coh Θ B s).
Proof.
  unfold term_row_result_scope. intros A ps [= <- <-] derived _ [_ [annotation args]].
  assert (arity : length s = length Θ).
  { apply (substitution_length Σ Γ s Θ). exact (Forall_inv (Forall_inv_tail (Forall_inv_tail derived))). }
  apply (substitute_ty_scope B (length Θ) (length Γ) (at_ s)); [|exact annotation].
  intros i bound. apply scoped_args_nth; [exact args|lia].
Qed.

Definition scoped_opaque_registry (Σ : list opaque) :=
  Forall (fun o => scoped_ty (length (arity o)) (result o)) Σ.

Definition scoped_kernel_symbols :=
  forall h, h < symbol_count ->
    scoped_ty (length (fst (kernel_symbol h))) (snd (kernel_symbol h)).

Lemma symbol_check_equation Σ h :
  symbol Σ h =
    if h <? symbol_count then Some (kernel_symbol h)
    else option_map (fun o => (arity o, result o)) (nth_error Σ (h - symbol_count)).
Proof.
  unfold symbol, kernel_symbol_ids. rewrite nth_error_seq.
  now destruct (h <? symbol_count).
Qed.

Lemma symbol_result_scope Σ h Δ A :
  scoped_kernel_symbols -> scoped_opaque_registry Σ ->
  symbol Σ h = Some (Δ, A) -> scoped_ty (length Δ) A.
Proof.
  intros kernel registry found. rewrite symbol_check_equation in found.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection found as stored.
    pose proof (kernel h primitive) as scope. now rewrite stored in scope.
  - destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
    injection found as <- <-.
    unfold scoped_opaque_registry in registry. rewrite Forall_forall in registry.
    apply registry. now apply nth_error_In in lookup.
Qed.

Lemma operation_result_scope Σ Γ h s :
  scoped_kernel_symbols -> scoped_opaque_registry Σ -> term_row_result_scope Σ Γ (op h s).
Proof.
  intros kernel registry A ps row derived _ args.
  cbn [rule_tm] in row. destruct (symbol Σ h) as [[Δ B]|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  assert (shape : length s = length Δ).
  { apply (substitution_length Σ Γ s Δ). exact (Forall_inv derived). }
  apply (substitute_ty_scope B (length Δ) (length Γ) (at_ s)).
  - intros i bound. apply scoped_args_nth; [exact args|lia].
  - exact (symbol_result_scope Σ h Δ B kernel registry lookup).
Qed.

Local Lemma scoped_generator_arguments n P i :
  scoped_sg n P -> scoped_args n (map (gen P) (rev (seq 0 i))).
Proof.
  intro signature. induction (rev (seq 0 i)) as [|j rest IH]; [exact I|].
  split; [exact signature|exact IH].
Qed.

Lemma generator_result_scope Σ Γ P i :
  term_row_result_scope Σ Γ (gen P i).
Proof.
  unfold term_row_result_scope. intros A ps row _ scoped signature.
  cbn [rule_tm] in row. destruct (i <? sg_size P) eqn:valid; [|discriminate].
  apply Nat.ltb_lt in valid. injection row as <- <-.
  pose proof (Logic.proj1 (Forall_inv (Forall_inv_tail scoped))) as context.
  set (D := sg_ctx (entries P)) in *.
  set (x := sg_size P - 1 - i).
  assert (width : length D = sg_size P) by apply sg_ctx_length.
  assert (within : x < length D) by (unfold x; lia).
  destruct (nth_error D x) as [B|] eqn:lookup.
  2: apply nth_error_None in lookup; lia.
  rewrite (@nth_error_nth ty D x B star lookup).
  apply (Logic.proj2 (partial_substitution_ty_scope _ _ _ (scoped_generator_arguments (length Γ) P i signature))).
  assert (declared : nth_error (D ++ Γ) x = Some B).
  { now rewrite nth_error_app1. }
  pose proof (scoped_ctx_lookup 0 _ _ _ context declared) as body.
  rewrite length_app, Nat.add_0_r in body. rewrite length_map, length_rev, length_seq.
  replace (i + length Γ) with (length D + length Γ - S x) by (unfold x; lia).
  exact body.
Qed.

Lemma contraction_result_scope Σ Γ E C p e :
  term_row_result_scope Σ Γ (con E C p e).
Proof.
  unfold term_row_result_scope. intros A ps row derived _ [_ [motive [_ args]]].
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection row as <- <-. apply (Logic.proj2 (partial_substitution_ty_scope _ _ _ args)).
  apply Forall_app in derived as [_ tail].
  assert (width : length e = tel_size (motive_tel E)).
  { rewrite <- (contraction_telescope_length Γ (motive_tel E) K contracted).
    apply (arguments_length Σ Γ e).
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail tail)))). }
  now rewrite width.
Qed.

Local Lemma scoped_inverse_hom n g A :
  scoped_ty n A -> scoped_hom n (inverse_hom g A).
Proof.
  intro scoped. pose proof (view_scope n A scoped) as shape.
  unfold inverse_hom. destruct (faces (view A));
    [now apply scoped_view_unchanged_gap|exact shape].
Qed.

Lemma inverse_result_scope Σ Γ b g B x y t s s' l r :
  term_row_result_scope Σ Γ (inv b g B x y t s s' l r).
Proof.
  unfold term_row_result_scope. intros A ps row _ _ raw.
  assert (arg : scoped_tm (length Γ) (inv false g B x y t s s' l r)) by exact raw.
  destruct raw as (base & left & right & term & _).
  destruct B, b; cbn [rule_tm] in row; injection row as _ <-;
    try solve [exact (conj base (conj left right))].
  { apply eqT_scope.
    - exact (conj (conj left I) right).
    - change (scoped_tm (length Γ) (arrow_of (view star) x y (inv false g star x y t s s' l r))).
      apply arrow_of_scope; [now apply view_scope|exact left|exact right|exact arg].
    - exact term. }
  all: split; [exact (conj base (conj left right))|]; split; [|exact term].
  all: apply arrow_of_scope; [now apply scoped_inverse_hom|exact left|exact right|exact arg].
Qed.

Lemma contraction_beta_result_scope Σ Γ E C p :
  (forall K, contracts_to Γ (motive_tel E) = Some K ->
    Forall (derivable Σ) (premises K) -> Forall full_premise_scope (premises K) ->
    scoped_tel (length Γ) (motive_tel E) -> scoped_args (length Γ) (point_ K)) ->
  term_row_result_scope Σ Γ (conb E C p).
Proof.
  intros point A ps row derived scoped [display [motive body]].
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection row as <- <-.
  apply Forall_app in derived as [premises_derived _].
  apply Forall_app in scoped as [premises_scoped _].
  assert (telescope_scope : scoped_tel (length Γ) (motive_tel E)).
  { destruct E; [exact display|]. exact (conj (Logic.proj1 display) (Logic.proj1 (Logic.proj2 display))). }
  pose proof (point K eq_refl premises_derived premises_scoped telescope_scope) as args.
  apply eqT_scope.
  - apply (Logic.proj2 (partial_substitution_ty_scope _ _ _ args)).
    now rewrite (contraction_point_length Γ (motive_tel E) K contracted).
  - exact (conj display (conj motive (conj body args))).
  - exact body.
Qed.
