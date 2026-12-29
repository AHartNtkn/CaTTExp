(* Well-typed renamings and extension under binders (Thm 1). *)
From CaTTExp.Facts Require Export RenamingSyntax.
From CaTTExp.Facts Require Import Presupposition.

Lemma typed_renaming_target Σ Γ Δ ρ :
  typed_renaming Σ Γ Δ ρ -> derivable Σ (j_ctx Δ).
Proof. now intros [_ [formed _]]. Qed.

Lemma typed_renaming_ext Σ Γ Δ ρ σ : (forall i, ρ i = σ i) ->
  typed_renaming Σ Γ Δ ρ -> typed_renaming Σ Γ Δ σ.
Proof.
  intros agree [source [target lookup]]. split; [exact source|]. split; [exact target|].
  intros i A found. destruct (lookup i A found) as (B & image & type).
  exists B. rewrite <- (agree i). split; [exact image|].
  now rewrite <- (ren_ty_ext ρ σ agree).
Qed.

Lemma typed_renaming_id Σ Γ :
  derivable Σ (j_ctx Γ) -> typed_renaming Σ Γ Γ (fun i => i).
Proof.
  intros formed. split; [exact formed|]. split; [exact formed|].
  intros i A found. exists A. now rewrite ren_ty_id.
Qed.

Lemma typed_renaming_comp Σ Γ Δ Θ ρ σ :
  typed_renaming Σ Γ Δ ρ -> typed_renaming Σ Δ Θ σ ->
  typed_renaming Σ Γ Θ (fun i => σ (ρ i)).
Proof.
  intros [source [_ first]] [_ [target second]].
  split; [exact source|]. split; [exact target|].
  intros i A found.
  destruct (first i A found) as (B & image & first_type).
  destruct (second (ρ i) B image) as (C & destination & second_type).
  exists C. split; [exact destination|].
  rewrite <- second_type, <- first_type. symmetry. now apply ren_ty_ren.
Qed.

Lemma typed_renaming_weaken Σ Γ E :
  derivable Σ (j_ctx (E ++ Γ)) ->
  typed_renaming Σ Γ (E ++ Γ) (Nat.add (length E)).
Proof.
  intros formed. split; [exact (context_suffix Σ E Γ formed)|]. split; [exact formed|].
  intros i A found. exists A. split.
  - rewrite nth_error_app2 by lia. replace (length E + i - length E) with i by lia.
    exact found.
  - change (wk_ty (length E) (wk_ty (S i) A) = wk_ty (S (length E + i)) A).
    rewrite wk_ty_plus. f_equal. lia.
Qed.

Lemma typed_renaming_extend Σ Γ Δ ρ A :
  typed_renaming Σ Γ Δ ρ -> derivable Σ (j_ty Γ A) ->
  derivable Σ (j_ty Δ (ren_ty ρ A)) ->
  typed_renaming Σ (A :: Γ) (ren_ty ρ A :: Δ) (up_ren 1 ρ).
Proof.
  intros [_ [_ lookup]] source target. split.
  - eapply derive; [apply r_ext | now repeat constructor].
  - split.
    + eapply derive; [apply r_ext | now repeat constructor].
    + intros [|i] B found.
      * injection found as <-. exists (ren_ty ρ A).
        split; [reflexivity | apply ren_ty_wk].
      * change (nth_error Γ i = Some B) in found.
        destruct (lookup i B found) as (C & image & type).
        exists C. change (nth_error (ren_ty ρ A :: Δ) (up_ren 1 ρ (1 + i)) = Some C /\
          ren_ty (up_ren 1 ρ) (wk_ty (1 + S i) B) = wk_ty (S (up_ren 1 ρ (1 + i))) C).
        rewrite shift_lookup. split; [exact image|].
        change (ren_ty (up_ren 1 ρ) (wk_ty (1 + S i) B) = wk_ty (1 + S (ρ i)) C).
        now rewrite <- (wk_ty_plus 1 (S i)), <- (wk_ty_plus 1 (S (ρ i))), ren_ty_wk, type.
Qed.

Local Lemma context_head Σ Γ A :
  derivable Σ (j_ctx (A :: Γ)) -> derivable Σ (j_ty Γ A).
Proof.
  intros formed. inversion formed as [? ps row premises]; subst.
  inversion row; subst. now inversion premises.
Qed.

Lemma typed_renaming_prefix Σ Γ Δ ρ E :
  typed_renaming Σ Γ Δ ρ ->
  derivable Σ (j_ctx (E ++ Γ)) -> derivable Σ (j_ctx (ren_prefix ρ E ++ Δ)) ->
  typed_renaming Σ (E ++ Γ) (ren_prefix ρ E ++ Δ) (up_ren (length E) ρ).
Proof.
  intros base. induction E as [|A E IH]; intros source target.
  - eapply typed_renaming_ext; [|exact base].
    intros i. symmetry. change (up_ren 0 ρ (0 + i) = 0 + ρ i). apply shift_lookup.
  - rewrite ren_prefix_cons in target |- *. cbn [length app] in source, target |- *.
    eapply (typed_renaming_ext Σ _ _ (up_ren 1 (up_ren (length E) ρ))).
    + intros i. apply (up_ren_plus 1).
    + apply typed_renaming_extend.
      * apply IH.
        -- exact (context_suffix Σ [_] _ source).
        -- exact (context_suffix Σ [_] _ target).
      * now apply context_head in source.
      * now apply context_head in target.
Qed.

Lemma variable_derivable Σ Γ i A :
  derivable Σ (j_ctx Γ) -> nth_error Γ i = Some A ->
  derivable Σ (j_tm Γ (var i) (wk_ty (S i) A)).
Proof.
  intros formed found. eapply (derive Σ _ [j_ctx Γ]); [|now repeat constructor].
  apply r_tm. cbn [rule_tm]. now rewrite found.
Qed.

Lemma rename_variable_row Σ Γ Δ ρ i A ps :
  typed_renaming Σ Γ Δ ρ -> rule_tm Σ Γ (var i) = Some (ps, A) ->
  derivable Σ (j_tm Δ (ren ρ (var i)) (ren_ty ρ A)).
Proof.
  intros [_ [formed lookup]] row. cbn [rule_tm] in row.
  destruct (nth_error Γ i) as [B|] eqn:found; [|discriminate].
  injection row as _ <-. destruct (lookup i B found) as (C & image & type).
  change (derivable Σ (j_tm Δ (var (ρ i)) (ren_ty ρ (wk_ty (S i) B)))).
  rewrite type. now apply variable_derivable.
Qed.

Lemma rename_variable Σ Γ Δ ρ i A :
  typed_renaming Σ Γ Δ ρ -> derivable Σ (j_tm Γ (var i) A) ->
  derivable Σ (j_tm Δ (ren ρ (var i)) (ren_ty ρ A)).
Proof.
  intros typed derived. inversion derived as [? ps row _]; subst.
  inversion row; subst. now eapply (rename_variable_row Σ Γ Δ ρ i A ps).
Qed.
