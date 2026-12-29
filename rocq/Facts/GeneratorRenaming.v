(* Generator result computation and the rule with its signature obligations. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import RenamingInduction TypedRenaming
  SignaturePremiseRenaming SignatureContextSubstitution ConeSubstitution RuleWidths SourceSubstitution Substitution.

Definition generator_result_type P i : ty :=
  (nth (sg_size P - 1 - i) (sg_ctx (entries P)) star)[^ map (gen P) (rev (seq 0 i))].

Local Lemma sub_ctx_nth f T i : i < length T ->
  nth i (sub_ctx f T) star =
  sub_ty (up_sub (length T - 1 - i) f) (nth i T star).
Proof.
  revert i. induction T as [|A T IH]; intros [|i] bound; cbn [length] in bound; try lia.
  - cbn [sub_ctx nth length]. now replace (S (length T) - 1 - 0) with (length T) by lia.
  - cbn [sub_ctx nth length]. rewrite IH by lia.
    now replace (S (length T) - 1 - S i) with (length T - 1 - i) by lia.
Qed.

Theorem generator_result_substitution f P i : i < sg_size P ->
  sg_ctx (entries (sub_sg f P)) = sub_ctx f (sg_ctx (entries P)) ->
  sub_ty f (generator_result_type P i) = generator_result_type (sub_sg f P) i.
Proof.
  intros index context. unfold generator_result_type.
  rewrite subst_instantiated_type, context, substituted_signature_entry_size.
  rewrite sub_ctx_nth by (rewrite sg_ctx_length; unfold sg_size in *; lia).
  rewrite sg_ctx_length. change (total entry_size (entries P)) with (sg_size P).
  rewrite length_map, length_rev, length_seq.
  replace (sg_size P - 1 - (sg_size P - 1 - i)) with i by lia.
  f_equal. f_equal. unfold sub_args. rewrite map_map. apply map_ext.
  intros j. reflexivity.
Qed.

Lemma signature_context_action_from_parts f d es :
  (forall before e tail, es = before ++ e :: tail -> entry_parts_substitution f d e tail) ->
  signature_context_action f d es.
Proof.
  intros parts before suffix shape.
  apply signature_context_substitution_from_parts.
  intros inner e tail suffix_shape. apply (parts (before ++ inner) e tail).
  now rewrite <- app_assoc, <- suffix_shape.
Qed.

Theorem rename_generator_at Σ Ω d es i A ps :
  rule_tm Σ Ω (gen (Sg d es) i) = Some (ps, A) ->
  Forall (renaming_preserves_at Σ) ps ->
  (forall ρ, signature_context_action (fun j => var (ρ j)) d es) ->
  (forall ρ, signature_entry_action (fun j => var (ρ j)) d es) ->
  (forall ρ, first_or_last (Sg d es) -> first_or_last (sub_sg (fun j => var (ρ j)) (Sg d es))) ->
  renaming_preserves_at Σ (j_tm Ω (gen (Sg d es) i) A).
Proof.
  intros table IH contexts entries_commute placed Γ Δ F ρ shape typed.
  set (P := Sg d es) in *.
  cbn [rule_tm] in table. destruct (i <? sg_size P) eqn:bound; [|discriminate].
  injection table as <- <-.
  set (target := ren_prefix ρ F ++ Δ).
  set (lifted := up_ren (length F) ρ).
  set (f := fun j => var (lifted j)).
  change (derivable Σ (j_tm target (ren lifted (gen P i))
    (ren_ty lifted (generator_result_type P i)))).
  rewrite ren_tm_as_sub, ren_ty_as_sub.
  rewrite generator_result_substitution.
  - change (derivable Σ (j_tm target (gen (sub_sg f P) i) (generator_result_type (sub_sg f P) i))).
    eapply derive.
    + apply r_tm. unfold generator_result_type. cbn [rule_tm]. rewrite !substituted_signature_entry_size, bound. reflexivity.
    + constructor.
      * eapply derive; [apply r_side | constructor].
        change (first_or_last (sub_sg f P)). apply (placed lifted).
        exact (derivable_side_holds Σ (s_signature P) (Forall_inv IH)).
      * exact (rename_signature_ok Σ Ω Γ Δ F ρ d es shape typed
          (contexts lifted) (entries_commute lifted) (Forall_inv_tail IH)).
  - now apply Nat.ltb_lt.
  - exact (contexts lifted [] es eq_refl).
Qed.
