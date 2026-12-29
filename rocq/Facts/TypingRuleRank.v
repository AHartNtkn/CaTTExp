(* Descent for structural rows and rows with displayed typing premises.
   The requested type of a term is compared syntactically. A substitution
   checks its target context separately from its arguments. *)
From CaTTExp.Kernel Require Import OperationHeads Rules.
From CaTTExp.Facts Require Export TypingSyntaxRank.
From CaTTExp.Facts Require Import RuleResultScope RuleHeadBounds TypingRankSymbolAgreement
  CheckedRegistryHeadBounds PrimitiveInterfaceHeadBounds TermFormation.

Local Lemma term_rank_positive cost t : 0 < term_rank cost t.
Proof. destruct t; cbn [term_rank]; lia. Qed.

Lemma structural_typing_rules_decrease Σ cost J ps :
  rule Σ J ps ->
  (match J with j_tm _ _ _ | j_natural _ _ _ _ => False | _ => True end) ->
  typing_rule_decreases cost J ps.
Proof.
  intros row structural. destruct row; try contradiction.
  all: unfold typing_rule_decreases.
  - constructor.
  - apply Forall_cons; [|constructor].
    change (context_rank cost Γ + type_rank cost A <
      S (type_rank cost A) + context_rank cost Γ). lia.
  - apply Forall_cons; [|constructor]. cbn [judgment_rank type_rank]; lia.
  - apply Forall_cons. { cbn [judgment_rank type_rank]; lia. }
    apply Forall_forall. intros K [X [<- listed]]%in_map_iff.
    pose proof (member_size_le_sum (term_rank cost) X (Z :: Xs) listed) as below.
    change (term_rank cost X <= term_rank cost Z + arguments_rank cost Xs) in below.
    change (context_rank cost Γ + term_rank cost X <
      context_rank cost Γ + (1 + arguments_rank cost Xs + term_rank cost Z)). lia.
  - repeat apply Forall_cons; try apply Forall_nil. all: cbn [judgment_rank type_rank]; lia.
  - apply Forall_cons; [|constructor]. cbn [judgment_rank arguments_rank sum_sizes fold_right]; lia.
  - apply Forall_cons; [|apply Forall_cons; [|constructor]].
    + change (context_rank cost Γ + arguments_rank cost s + 1 <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      pose proof (term_rank_positive cost t); lia.
    + change (context_rank cost Γ + term_rank cost t <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      lia.
  - repeat apply Forall_cons; try apply Forall_nil. all: cbn [judgment_rank]; lia.
  - constructor.
Qed.

Lemma variable_typing_rule_decreases Σ cost i :
  term_typing_rule_decreases Σ cost (var i).
Proof.
  intros Γ A ps computed. cbn [rule_tm] in computed.
  destruct (nth_error Γ i); [|discriminate]. injection computed as <- _.
  repeat apply Forall_cons; try apply Forall_nil. cbn [judgment_rank term_rank]; lia.
Qed.

Lemma coherence_typing_rule_decreases Σ cost D A s :
  term_typing_rule_decreases Σ cost (coh D A s).
Proof.
  intros Γ B ps [= <- _]. apply Forall_cons.
  { cbn [judgment_rank term_rank]. unfold context_rank. lia. }
  apply Forall_cons.
  { cbn [judgment_rank term_rank]. lia. }
  apply Forall_cons; [|constructor].
  cbn [judgment_rank term_rank]. unfold context_rank, arguments_rank.
  lia.
Qed.

Lemma operation_typing_rule_decreases Σ cost h s :
  (forall D A, symbol Σ h = Some (D, A) -> context_rank cost D <= cost h) ->
  term_typing_rule_decreases Σ cost (op h s).
Proof.
  intros arity Γ B ps computed. cbn [rule_tm] in computed.
  destruct (symbol Σ h) as [[D A]|] eqn:found; [|discriminate].
  injection computed as <- _. pose proof (arity _ _ eq_refl) as budget.
  repeat apply Forall_cons; try apply Forall_nil. cbn [judgment_rank term_rank]. unfold arguments_rank; lia.
Qed.

Lemma inverse_typing_rule_decreases Σ cost b g A x y t s s' l r :
  term_typing_rule_decreases Σ cost (inv b g A x y t s s' l r).
Proof.
  intros Γ B ps computed. destruct A;
    cbn [rule_tm] in computed; injection computed as <- _.
  all: unfold typing_rule_decreases; repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank type_rank term_rank sum_sizes fold_right]; lia.
Qed.

Lemma residual_typing_rule_decreases Σ cost left A C Ws t i :
  term_typing_rule_decreases Σ cost (res left A C Ws t i).
Proof.
  intros Γ B ps computed. cbn [rule_tm] in computed.
  destruct (i <? 2); [|discriminate]. injection computed as <- _.
  destruct left; unfold typing_rule_decreases; repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank type_rank term_rank];
    rewrite ?sum_sizes_app; unfold sum_sizes; cbn [fold_right]; lia.
Qed.

Local Lemma fold_arrow_boundary_rank cost bs g A :
  type_rank cost (fold_left (fun B '(k, s, t) => cell k g B s t)
     (map (fun b : tm * tm => (To, fst b, snd b)) bs) A) =
    type_rank cost A + length bs +
    sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs.
Proof.
  revert A. induction bs as [|[s t] bs IH]; intros A.
  - cbn [fold_left map length sum_sizes fold_right]. lia.
  - cbn [fold_left map fst snd].
    rewrite IH. cbn [type_rank length sum_sizes fold_right fst snd].
    unfold sum_sizes. lia.
Qed.

Lemma arrow_typing_rule_decreases Σ cost Xs Ys A bs p q r i :
  term_typing_rule_decreases Σ cost (arr Xs Ys A bs p q r i).
Proof.
  intros Γ B ps computed. cbn [rule_tm] in computed.
  destruct (i <? 4); [|discriminate]. injection computed as <- _.
  unfold typing_rule_decreases. repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank term_rank].
  - unfold ty_of, arr_hom. cbn [faces gap_of base_of base_ty].
    rewrite fold_arrow_boundary_rank. cbn [type_rank]. rewrite sum_sizes_app.
    cbn [sum_sizes fold_right].
    replace (term_rank cost I_) with 16 by reflexivity.
    unfold sum_sizes. lia.
  - cbn [sum_sizes fold_right]. lia.
  - cbn [sum_sizes fold_right]. lia.
  - cbn [sum_sizes fold_right]. lia.
Qed.

(* Costs use a prefix of the operation identifiers, including the eight
   primitives. When an arity only uses earlier identifiers, extending the
   cost function preserves the rank already assigned to that arity. *)
Fixpoint prefix_symbol_costs (Σ : list opaque) (count : nat) : nat -> nat :=
  match count with
  | 0 => fun _ => 0
  | S count =>
      let earlier := prefix_symbol_costs Σ count in
      fun h => if h =? count then
        match symbol Σ count with
        | Some (D, _) => context_rank earlier D
        | None => 0
        end
      else earlier h
  end.

Lemma prefix_symbol_costs_agree Σ first last h :
  first <= last -> h < first -> prefix_symbol_costs Σ first h = prefix_symbol_costs Σ last h.
Proof.
  revert first. induction last as [|last IH]; intros first smaller inside; [lia|].
  destruct (Nat.eq_dec first (S last)) as [->|short]. { reflexivity. }
  assert (different : (h =? last) = false) by (apply Nat.eqb_neq; lia).
  cbn [prefix_symbol_costs]. rewrite different. apply IH; lia.
Qed.

Lemma checked_arity_heads_earlier Σ h D A :
  definitions_ok Σ -> symbol Σ h = Some (D, A) -> context_head_bound D <= h.
Proof.
  intros checked found. rewrite symbol_check_equation in found.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive.
    pose proof (primitive_arity_heads_earlier h primitive) as below.
    injection found as found. rewrite found in below. exact below.
  - apply Nat.ltb_ge in primitive.
    destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
    injection found as <- <-.
    destruct (opaque_declaration_at_prefix Σ _ o checked lookup) as
      (prefix & _ & formed & _).
    pose proof (checked_ordinary_head_bounds _ prefix _ formed) as [ctx _].
    assert (inside : h - symbol_count < length Σ) by (apply nth_error_Some; now rewrite lookup).
    rewrite length_firstn in ctx. lia.
Qed.

Definition typing_symbol_cost Σ := prefix_symbol_costs Σ (symbol_count + length Σ).
Definition raw_typing_rank Σ := judgment_rank (typing_symbol_cost Σ).

Lemma checked_arity_at_symbol_cost Σ h D A :
  definitions_ok Σ -> symbol Σ h = Some (D, A) ->
  context_rank (typing_symbol_cost Σ) D = typing_symbol_cost Σ h.
Proof.
  intros checked found.
  pose proof (symbol_index_in_bound _ _ _ _ found) as inside.
  pose proof (checked_arity_heads_earlier _ _ _ _ checked found) as below.
  unfold typing_symbol_cost.
  transitivity (context_rank (prefix_symbol_costs Σ h) D).
  - symmetry. apply context_ranks_agree_below with (cutoff := h); [|exact below].
    intros i earlier. now apply prefix_symbol_costs_agree; [lia|].
  - transitivity (prefix_symbol_costs Σ (S h) h).
    + cbn [prefix_symbol_costs]. now rewrite Nat.eqb_refl, found.
    + apply prefix_symbol_costs_agree; lia.
Qed.

Theorem checked_operation_typing_rule_decreases Σ h s :
  definitions_ok Σ -> term_typing_rule_decreases Σ (typing_symbol_cost Σ) (op h s).
Proof.
  intros checked. apply operation_typing_rule_decreases.
  intros D A found. rewrite (checked_arity_at_symbol_cost _ _ _ _ checked found). lia.
Qed.

(* The evaluator flattens the argument spine. All those calls still decrease
   the same rank as the declarative argument rows. *)
Lemma flattened_arguments_decrease cost Γ s Δ ps :
  subst_ok Γ s Δ = Some ps -> typing_rule_decreases cost (j_args Γ s Δ) ps.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps built;
    cbn [subst_ok] in built; try discriminate.
  - injection built as <-. apply Forall_cons; [|constructor].
    cbn [judgment_rank arguments_rank sum_sizes fold_right]; lia.
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:earlier; [|discriminate].
    injection built as <-. apply Forall_cons.
    + change (context_rank cost Γ + term_rank cost t <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1). lia.
    + eapply Forall_impl; [|exact (IH Δ tail earlier)].
      intros P lower. cbn [judgment_rank] in lower.
      change (judgment_rank cost P <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      lia.
Qed.

(* The remaining cases generate declaration or naturality premises. Their
   rank inequalities involve, in particular, the constructed local context
   and the derived syntax in its types. *)
Definition displayed_typing_premise Σ P J : Prop :=
  exists ps, rule Σ J ps /\ In P ps /\
    match J with
    | j_natural _ _ _ _ => False
    | j_tm _ t _ => match t with
        | var _ | coh _ _ _ | op _ _ | inv _ _ _ _ _ _ _ _ _ _
        | arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _ => True
        | _ => False
        end
    | _ => True
    end.

Lemma displayed_typing_premise_decreases Σ P J :
  definitions_ok Σ -> displayed_typing_premise Σ P J ->
  raw_typing_rank Σ P < raw_typing_rank Σ J.
Proof.
  intros checked (ps & row & listed & displayed).
  assert (decreases : typing_rule_decreases (typing_symbol_cost Σ) J ps).
  { destruct J; try solve [eapply structural_typing_rules_decrease; [exact row|exact I]].
    - apply term_rule_iff in row. destruct t; try contradiction.
      + eapply variable_typing_rule_decreases; exact row.
      + eapply coherence_typing_rule_decreases; exact row.
      + eapply checked_operation_typing_rule_decreases; eassumption.
      + eapply inverse_typing_rule_decreases; exact row.
      + eapply arrow_typing_rule_decreases; exact row.
      + eapply residual_typing_rule_decreases; exact row.
    - contradiction. }
  unfold typing_rule_decreases in decreases.
  rewrite Forall_forall in decreases. now apply decreases.
Qed.

From Stdlib Require Import Arith.Wf_nat.

Theorem displayed_typing_premises_well_founded Σ :
  definitions_ok Σ -> well_founded (displayed_typing_premise Σ).
Proof.
  intros checked. apply (well_founded_lt_compat _ (raw_typing_rank Σ)).
  intros P J. now apply displayed_typing_premise_decreases.
Qed.
