(* Thm 6. The residual signature and the (res) component types. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryWhiskFormation InverseResidualSubstitution JudgmentPresentations
  Presupposition RenamingSound RenamingSyntax Substitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma maps_formation_iff Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) <->
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_tm Γ Z star) /\
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs.
Proof.
  split.
  - intros formed. inversion formed as [J ps row premises]; subst.
    inversion row; subst. cbn [map] in premises.
    rewrite !Forall_cons_iff, Forall_map in premises. exact premises.
  - intros (ctx & target & sources). eapply derive; [apply r_maps|].
    cbn [map]. rewrite !Forall_cons_iff, Forall_map. now repeat split.
Qed.

Local Lemma fresh_carrier Σ Γ :
  derivable Σ (j_ctx Γ) -> derivable Σ (j_ctx (star :: Γ)).
Proof.
  intros ctx. eapply derive; [apply r_ext|].
  constructor; [eapply derive; [apply r_star|now constructor]|constructor].
Qed.

Local Definition res_entries (lf : bool) (A C : tm) :=
  [field (maps (if lf then [wk 1 A; var 0] else [var 0; wk 1 A]) (wk 1 C))
    (if lf then [None; Some 1] else [Some 1; None]); carrier].

Local Lemma res_signature_explicit lf A C : res_sg lf A C = Sg Last (res_entries lf A C).
Proof. apply InverseResidualSubstitution.residual_signature_shape. Qed.

Local Lemma res_target_over_context C : fixed [carrier] [] None (wk 1 C).
Proof. apply fixed_over. now exists C. Qed.

Local Lemma res_target_not_total C : not_total [carrier] (wk 1 C).
Proof. destruct C; try exact I. change (is_place [carrier] (S n) -> carrier_at [carrier] (S n)). unfold is_place. now cbn. Qed.

Local Lemma res_carrier_recorded : recorded [carrier] (var 0) (Some 1).
Proof. split; [reflexivity|now exists (var 0)]. Qed.

Local Lemma res_carrier_unbased i :
  proj_of [carrier] i = None /\ el_of [carrier] i = None.
Proof. destruct i; now split. Qed.

Local Lemma res_placed lf A C : first_or_last (res_sg lf A C).
Proof.
  rewrite res_signature_explicit. apply placed_sg.
  - change (all_entries LastOnly [] [] None (res_entries lf A C)).
    unfold res_entries. constructor.
    + repeat constructor.
    + apply ok_field; try exact I.
      * destruct lf; constructor.
        -- now exists A.
        -- constructor; [exact res_carrier_recorded|constructor].
        -- exact res_carrier_recorded.
        -- constructor; [now exists A|constructor].
      * destruct lf.
        -- apply (between_last LastOnly [] [] None [carrier] [wk 1 A] (var 0) []).
           ++ reflexivity.
           ++ now constructor; [apply res_target_over_context|constructor].
           ++ apply from_X. exact (carrier_at_prefix [] []).
           ++ constructor.
           ++ apply cov_fixed, res_target_over_context.
           ++ apply res_target_not_total.
        -- apply (between_last LastOnly [] [] None [carrier] [] (var 0) [wk 1 A]).
           ++ reflexivity.
           ++ constructor.
           ++ apply from_X. exact (carrier_at_prefix [] []).
           ++ now constructor; [apply res_target_over_context|constructor].
           ++ apply cov_fixed, res_target_over_context.
           ++ apply res_target_not_total.
      * intros impossible. exfalso. apply impossible, res_carrier_unbased.
  - repeat constructor.
  - change (closed (res_entries lf A C)). cbn [res_entries closed]. apply res_carrier_unbased.
Qed.

Local Lemma weakened_object Σ Γ X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm (star :: Γ) (wk 1 X) star).
Proof.
  intros checked typed.
  apply (weaken_typed_term_aligned Σ Γ [star] X star checked); [|exact typed].
  apply fresh_carrier. exact (term_context Σ Γ X star typed).
Qed.

Local Lemma res_signature_typed Σ Γ lf A C :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) ->
  signature_over Σ Γ Last (entries (res_sg lf A C)).
Proof.
  intros checked domain codomain.
  constructor.
  - pose proof (res_placed lf A C) as placed.
    now rewrite res_signature_explicit in placed |- *.
  - rewrite res_signature_explicit. constructor; [|constructor].
    change (derivable Σ (j_ctx
      (maps (if lf then [wk 1 A; var 0] else [var 0; wk 1 A]) (wk 1 C) :: star :: Γ))).
    eapply derive; [apply r_ext|]. constructor; [|constructor].
    apply maps_formation_iff. split; [apply fresh_carrier; exact (term_context Σ Γ A star domain)|].
    split; [now apply weakened_object|].
    assert (carrier_typed : derivable Σ (j_tm (star :: Γ) (var 0) star)).
    { apply (variable_derivable Σ (star :: Γ) 0 star); [apply fresh_carrier; exact (term_context Σ Γ A star domain)|reflexivity]. }
    pose proof (weakened_object Σ Γ A checked domain) as parameter.
    destruct lf; now repeat constructor.
Qed.

Local Lemma residual_object_typed Σ Γ lf A C :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ (resid lf A C) star).
Proof.
  intros checked domain codomain.
  pose proof (res_signature_typed Σ Γ lf A C checked domain codomain) as signature.
  apply signature_over_iff in signature.
  replace (Sg Last (entries (res_sg lf A C))) with (res_sg lf A C) in signature
    by (rewrite res_signature_explicit; reflexivity).
  eapply derive; [apply r_tm|exact signature].
  destruct lf; reflexivity.
Qed.

Local Lemma residual_premise_objects Σ Γ (lf : bool) A C Ws :
  derivable Σ (j_ty Γ (maps (if lf then A :: Ws else Ws ++ [A]) C)) ->
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_tm Γ A star) /\
  derivable Σ (j_tm Γ C star) /\ Forall (fun W => derivable Σ (j_tm Γ W star)) Ws.
Proof.
  intros formed. apply maps_formation_iff in formed as (ctx & codomain & sources).
  destruct lf.
  - apply Forall_cons_iff in sources. tauto.
  - apply Forall_app in sources as [inputs domain]. pose proof (Forall_inv domain). tauto.
Qed.

Theorem residual_object_rule_formation Σ Γ lf A C Ws t B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (res lf A C Ws t 0) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked row premises. cbn [rule_tm] in row. injection row as <- <-.
  pose proof (residual_premise_objects Σ Γ lf A C Ws (Forall_inv premises))
    as (ctx & domain & codomain & sources).
  apply maps_formation_iff. repeat split; try assumption.
  now apply residual_object_typed.
Qed.

Local Lemma drop_object_weaken X V : (wk 1 X)[! [V]] = X.
Proof.
  unfold wk. rewrite ren_tm_as_sub.
  transitivity (sub var X).
  - apply sub_tm_comp. intro i. change (at_ [V] (S i) = var i).
    unfold at_. cbn [nth length Nat.sub]. rewrite Nat.sub_0_r. destruct i; reflexivity.
  - exact (sub_tm_identity X var (fun _ => eq_refl)).
Qed.

Local Lemma residual_generator_typed Σ Γ lf A C :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ (gen (res_sg lf A C) 1)
    (maps (if lf then [A;resid lf A C] else [resid lf A C;A]) C)).
Proof.
  intros checked domain codomain.
  pose proof (res_signature_typed Σ Γ lf A C checked domain codomain) as signature.
  pose proof (generated_structure_typed Σ Γ Last (entries (res_sg lf A C)) signature) as typed.
  replace (Sg Last (entries (res_sg lf A C))) with (res_sg lf A C) in typed
    by (rewrite res_signature_explicit; reflexivity).
  replace (gens (res_sg lf A C)) with [gen (res_sg lf A C) 1; resid lf A C] in typed
    by (destruct lf; reflexivity).
  replace (sg_ctx (entries (res_sg lf A C))) with
    [maps (if lf then [wk 1 A; var 0] else [var 0; wk 1 A]) (wk 1 C); star] in typed
    by (destruct lf; reflexivity).
  apply arguments_ext_iff in typed as [_ eval].
  destruct lf.
  - change (derivable Σ (j_tm Γ (gen (res_sg true A C) 1)
      (maps [(wk 1 A)[! [resid true A C]]; resid true A C] ((wk 1 C)[! [resid true A C]])))) in eval.
    now rewrite !drop_object_weaken in eval.
  - change (derivable Σ (j_tm Γ (gen (res_sg false A C) 1)
      (maps [resid false A C; (wk 1 A)[! [resid false A C]]] ((wk 1 C)[! [resid false A C]])))) in eval.
    now rewrite !drop_object_weaken in eval.
Qed.

Theorem residual_part_formation Σ Γ (lf : bool) A C Ws t f :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (maps (if lf then A :: Ws else Ws ++ [A]) C)) ->
  derivable Σ (j_tm Γ t (maps (if lf then A :: Ws else Ws ++ [A]) C)) ->
  derivable Σ (j_tm Γ f (maps Ws (resid lf A C))) ->
  derivable Σ (j_ty Γ (res_part lf A C Ws t 1 f)).
Proof.
  intros checked formed typed inner.
  pose proof (residual_premise_objects Σ Γ lf A C Ws formed) as (ctx & domain & codomain & sources).
  set (Xs := if lf then A :: Ws else Ws ++ [A]) in *.
  change (derivable Σ (j_ty Γ (cell Eq (length Xs) (maps Xs C) (eval_at lf A C Ws f) t))).
  eapply derive; [apply r_cell|]. constructor; [exact formed|].
  constructor.
  - unfold eval_at. apply binary_whisk_typed;
      try assumption; [now apply residual_object_typed|now apply residual_generator_typed].
  - constructor; [exact typed|]. constructor; [|constructor].
    eapply derive; [apply r_side|constructor].
    cbn [side_holds]. split; [discriminate|lia].
Qed.

Theorem residual_comparison_rule_formation Σ Γ (lf : bool) A C Ws t B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (res lf A C Ws t 1) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked row premises. cbn [rule_tm] in row. injection row as <- <-.
  eapply residual_part_formation; [exact checked|exact (Forall_inv premises)|
    exact (Forall_inv (Forall_inv_tail premises))|].
  eapply derive; [apply r_tm; reflexivity|exact premises].
Qed.

Theorem residual_rule_formation Σ Γ lf A C Ws t i B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (res lf A C Ws t i) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  destruct i as [|[|i]].
  - apply residual_object_rule_formation.
  - apply residual_comparison_rule_formation.
  - intros _ impossible. discriminate impossible.
Qed.
