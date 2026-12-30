(* Recover typing of a raw field after removing an unused declaration prefix. *)
From CaTTExp.Kernel Require Import Syntax Judgments Displays.
From CaTTExp.Facts Require Import RenamingSound RenamingInduction Presupposition
  TypedRenaming UniqueTypes WeakeningReflection SignatureProjectionTyping
  ConeSubstitution Substitution SourceSubstitution.

(* Two copies of the removed prefix give different names to its declarations
   while agreeing on every name in the earlier context. *)
Local Lemma weakened_subject_type Σ prefix Γ t A :
  definitions_ok Σ ->
  derivable Σ (j_tm (prefix ++ Γ) (wk (length prefix) t) A) ->
  A = wk_ty (length prefix) (ren_ty (fun i => i - length prefix) A).
Proof.
  intros registry typed.
  set (n := length prefix).
  pose proof (term_context _ _ _ _ typed) as formed.
  pose proof (typed_renaming_weaken Σ Γ prefix formed) as lift.
  pose proof (derivable_renaming_aligned Σ registry _ formed Γ (prefix ++ Γ)
    prefix (Nat.add n) eq_refl lift) as doubled.
  set (copied := ren_prefix (Nat.add n) prefix).
  change (derivable Σ (j_ctx (copied ++ (prefix ++ Γ)))) in doubled.
  pose proof (derivable_renaming_aligned Σ registry _ typed Γ (prefix ++ Γ)
    prefix (Nat.add n) eq_refl lift) as first.
  pose proof (weaken_typed_term_aligned Σ (prefix ++ Γ) copied _ _
    registry doubled typed) as second.
  unfold copied in second. rewrite ren_prefix_length in second.
  assert (same : ren (up_ren n (Nat.add n)) (wk n t) = wk n (wk n t)).
  {
    unfold wk. rewrite (ren_ren (Nat.add n) (up_ren n (Nat.add n)) (fun i => n + (n + i))) by apply shift_lookup.
    symmetry. now apply ren_ren.
  }
  change (derivable Σ (j_tm (copied ++ (prefix ++ Γ))
    (ren (up_ren n (Nat.add n)) (wk n t)) (ren_ty (up_ren n (Nat.add n)) A))) in first.
  rewrite same in first.
  pose proof (unique_types _ _ _ _ _ first second) as image.
  set (forget := fun i => if i <? n then i else if i <? n + n then n else i - n).
  apply (f_equal (ren_ty forget)) in image.
  assert (first_images : forall i, forget (up_ren n (Nat.add n) i) = i).
  {
    intro i. unfold forget, up_ren.
    destruct (i <? n) eqn:below; [now rewrite below|].
    apply Nat.ltb_ge in below.
    rewrite (Logic.proj2 (Nat.ltb_ge (n + (n + (i - n))) n) ltac:(lia)).
    rewrite (Logic.proj2 (Nat.ltb_ge (n + (n + (i - n))) (n + n)) ltac:(lia)). lia.
  }
  assert (second_images : forall i, forget (n + i) = n + (i - n)).
  {
    intro i. unfold forget.
    rewrite (Logic.proj2 (Nat.ltb_ge (n + i) n) ltac:(lia)).
    destruct (n + i <? n + n) eqn:below.
    - apply Nat.ltb_lt in below. lia.
    - apply Nat.ltb_ge in below. lia.
  }
  unfold wk_ty in image |- *.
  rewrite (ren_ty_ren _ _ _ first_images), ren_ty_id,
    (ren_ty_ren _ _ _ second_images) in image.
  now rewrite (ren_ty_ren (fun i => i - n) (Nat.add n) _ (fun _ => eq_refl)).
Qed.

Lemma strengthen_displayed_term Σ prefix Γ t :
  definitions_ok Σ ->
  display_derivable Σ (show_tm (prefix ++ Γ) (wk (length prefix) t)) ->
  display_derivable Σ (show_tm Γ t).
Proof.
  intros registry [A typed].
  pose proof (weakened_subject_type Σ prefix Γ t A registry typed) as only_tail.
  rewrite only_tail in typed.
  exists (ren_ty (fun i => i - length prefix) A).
  exact (strengthen_weakened_term Σ prefix Γ _ _ registry typed).
Qed.

Local Lemma strengthen_displayed_signature Σ prefix Γ P :
  definitions_ok Σ ->
  display_derivable Σ (show_sg (prefix ++ Γ) (wk_sg (length prefix) P) false) ->
  display_derivable Σ (show_sg Γ P false).
Proof.
  intros registry [placed premises].
  destruct P as [d [|e es]].
  - split; [apply ordinary_signature; constructor; [constructor|constructor|exact I]|].
    constructor; [exact (context_suffix Σ prefix _ (Forall_inv premises))|constructor].
  - set (P := Sg d (e :: es)).
    set (P' := wk_sg (length prefix) P).
    assert (bound : (0 <? sg_size P') = true).
    {
      unfold P'. rewrite ConeSubstitution.wk_sg_as_sub, substituted_signature_entry_size.
      apply Nat.ltb_lt. unfold P, sg_size. cbn [entries total].
      destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia.
    }
    assert (generated : display_derivable Σ (show_tm (prefix ++ Γ) (wk (length prefix) (gen P 0)))).
    {
      change (exists A, derivable Σ (j_tm (prefix ++ Γ) (gen P' 0) A)).
      eexists. eapply derive with (ps := j_side (s_signature P') :: sg_ok (prefix ++ Γ) P').
      - apply r_tm. cbn [rule_tm]. now rewrite bound.
      - constructor; [eapply derive; [apply r_side; exact placed|constructor]|exact premises].
    }
    destruct (strengthen_displayed_term _ _ _ _ registry generated) as [A typed].
    exact (generated_object_signature_premises _ _ _ _ _ typed).
Qed.

Local Lemma strengthen_family_parts Σ prefix Γ args :
  definitions_ok Σ ->
  Forall (display_derivable Σ) (map (show_tm (prefix ++ Γ)) (map (wk (length prefix)) args)) ->
  Forall (display_derivable Σ) (map (show_tm Γ) args).
Proof.
  intros registry. induction args as [|t args IH]; intros checked; [constructor|].
  constructor.
  - exact (strengthen_displayed_term _ _ _ _ registry (Forall_inv checked)).
  - apply IH. exact (Forall_inv_tail checked).
Qed.

Lemma strengthen_displayed_value Σ prefix Γ w :
  definitions_ok Σ ->
  Forall (display_derivable Σ) (value_displays (prefix ++ Γ) (wk_value (length prefix) w)) ->
  Forall (display_derivable Σ) (value_displays Γ w).
Proof.
  intro registry. revert w. fix IH 1. intros [S_ t N F|N F|Z P] checked.
  - cbn [wk_value tr_value value_displays] in checked |- *.
    do 3 (constructor; [exact (strengthen_displayed_term _ _ _ _ registry (Forall_inv checked))|
      apply Forall_inv_tail in checked]).
    destruct F as [v s fields|w]; [now apply strengthen_family_parts in checked|exact (IH w checked)].
  - cbn [wk_value tr_value value_displays] in checked |- *.
    constructor; [exact (strengthen_displayed_term _ _ _ _ registry (Forall_inv checked))|].
    apply Forall_inv_tail in checked.
    destruct F as [v s fields|w]; [now apply strengthen_family_parts in checked|exact (IH w checked)].
  - cbn [wk_value tr_value value_displays] in checked |- *.
    constructor; [exact (strengthen_displayed_term _ _ _ _ registry (Forall_inv checked))|].
    constructor; [|constructor].
    exact (strengthen_displayed_signature _ _ _ _ registry (Forall_inv (Forall_inv_tail checked))).
Qed.
