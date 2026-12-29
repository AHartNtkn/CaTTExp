(* Unfolding contraction row data, including its guard at a translated motive. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingHom UnfoldingResidual UnfoldingSubstitution UnfoldingTraversal.

Section Contract.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation E' := (unfold_tel h b).
Local Abbreviation M' := (unfold_motive h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation J' := (unfold_judgment h b).

Definition contraction_unfolds (K K' : contraction) : Prop :=
  premises K' = map J' (premises K) /\
  telescope K' = Ctx (telescope K) /\
  point_ K' = Args (point_ K) /\
  forall C, condition K' (T C) = J' (condition K C).

Definition contraction_computation_unfolds Γ E : Prop :=
  forall K, contracts_to Γ E = Some K ->
    exists K', contracts_to (Ctx Γ) (E' E) = Some K' /\ contraction_unfolds K K'.

Lemma contraction_computation_from_data Γ E K K' :
  contracts_to Γ E = Some K -> contracts_to (Ctx Γ) (E' E) = Some K' ->
  contraction_unfolds K K' -> contraction_computation_unfolds Γ E.
Proof.
  intros source target fields Q computed. rewrite source in computed. injection computed as <-.
  now exists K'.
Qed.

Local Lemma unfold_motive_condition Γ K K' M C :
  contraction_unfolds K K' ->
  motive_condition (Ctx Γ) K' (M' M) (T C) = J' (motive_condition Γ K M C).
Proof.
  intros (_ & telescope_agrees & _ & guard).
  destruct M; cbn [motive_condition unfold_motive unfold_judgment unfold_natural_data]; [apply guard|].
  rewrite telescope_agrees. unfold unfold_ctx. now rewrite map_app.
Qed.

Lemma unfold_point_contraction Γ d g A u :
  contraction_computation_unfolds Γ (ePt d g A u).
Proof.
  eapply contraction_computation_from_data; [reflexivity|reflexivity|].
  unfold contraction_unfolds. cbn [premises telescope point_ map unfold_judgment].
  split; [reflexivity|]. split.
  - destruct d.
    + change ([cell Eq g (wk_ty 1 (T A)) (wk 1 (U u)) (var 0); T A] =
        [cell Eq g (T (wk_ty 1 A)) (U (wk 1 u)) (var 0); T A]).
      now rewrite unfold_wk_ty, unfold_wk.
    + change ([cell Eq g (wk_ty 1 (T A)) (var 0) (wk 1 (U u)); T A] =
        [cell Eq g (T (wk_ty 1 A)) (var 0) (U (wk 1 u)); T A]).
      now rewrite unfold_wk_ty, unfold_wk.
  - split; [|reflexivity].
    change ([refl_at g (T A) (U u); U u] = [U (refl_at g A u); U u]). now rewrite unfold_refl_at.
Qed.

Local Lemma unfold_weakened_args n ts : Args (wks n ts) = wks n (Args ts).
Proof. unfold unfold_args, wks. rewrite !map_map. apply map_ext, unfold_wk. Qed.

Local Lemma unfold_residual_telescope lf A C Ws t :
  [res_part lf (wk 1 (U A)) (wk 1 (U C)) (wks 1 (Args Ws)) (wk 1 (U t)) 1 (var 0);
    maps (Args Ws) (resid lf (U A) (U C))] =
  Ctx [res_part lf (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0); maps Ws (resid lf A C)].
Proof.
  cbn [unfold_ctx map].
  change (T (maps Ws (resid lf A C))) with (maps (Args Ws) (U (resid lf A C))).
  now rewrite unfold_res_part, !unfold_wk, unfold_weakened_args, unfold_resid.
Qed.

Local Definition residual_contraction Γ (lf : bool) A C Ws t :=
  let input := maps (if lf then A :: Ws else Ws ++ [A]) C in
  Contraction [j_ty Γ input; j_tm Γ t input]
    [res_part lf (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0); maps Ws (resid lf A C)]
    [res lf A C Ws t 1; res lf A C Ws t 0] (fun Q => j_side (s_maps Q)).

Local Lemma unfold_residual_contraction_data Γ lf A C Ws t :
  contraction_unfolds (residual_contraction Γ lf A C Ws t)
    (residual_contraction (Ctx Γ) lf (U A) (U C) (Args Ws) (U t)).
Proof.
  unfold contraction_unfolds, residual_contraction. cbn [premises telescope point_ map unfold_judgment].
  split.
  - destruct lf; cbn [unfold_ty]; now rewrite ?map_app.
  - split; [apply unfold_residual_telescope|now split].
Qed.

Lemma unfold_residual_contraction Γ lf A C Ws t :
  contraction_computation_unfolds Γ (eRes lf A C Ws t).
Proof.
  eapply contraction_computation_from_data; [| |apply unfold_residual_contraction_data]; reflexivity.
Qed.

Theorem unfold_con_row Σ Σ' Γ M C p e B ps :
  contraction_computation_unfolds Γ (motive_tel M) ->
  rule_tm Σ Γ (con M C p e) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (con M C p e)) = Some (map J' ps, T B).
Proof.
  intros transport row.
  change (rule_tm Σ' (Ctx Γ) (con (M' M) (T C) (U p) (Args e)) = Some (map J' ps, T B)).
  cbn [rule_tm] in row |- *. rewrite unfold_motive_tel.
  destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:lookup; [|discriminate].
  pose proof (f_equal (option_map (fun '(qs, A) => (map J' qs, T A))) row) as image.
  cbn [option_map] in image. rewrite <- image. clear image row.
  destruct (transport K lookup) as (K' & computes & translates).
  rewrite computes, (unfold_motive_condition Γ K K' M C translates).
  destruct translates as (premises_agree & telescope_agrees & point_agrees & _).
  rewrite premises_agree, telescope_agrees, point_agrees, !unfold_instantiate_ty, map_app.
  cbn [map unfold_judgment]. rewrite unfold_instantiate_ty. unfold unfold_ctx. now rewrite map_app.
Qed.

Theorem unfold_conb_row Σ Σ' Γ M C p B ps :
  contraction_computation_unfolds Γ (motive_tel M) ->
  rule_tm Σ Γ (conb M C p) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (conb M C p)) = Some (map J' ps, T B).
Proof.
  intros transport row.
  change (rule_tm Σ' (Ctx Γ) (conb (M' M) (T C) (U p)) = Some (map J' ps, T B)).
  cbn [rule_tm] in row |- *. rewrite unfold_motive_tel.
  destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:lookup; [|discriminate].
  pose proof (f_equal (option_map (fun '(qs, A) => (map J' qs, T A))) row) as image.
  cbn [option_map] in image. rewrite <- image. clear image row.
  destruct (transport K lookup) as (K' & computes & translates).
  rewrite computes, (unfold_motive_condition Γ K K' M C translates).
  destruct translates as (premises_agree & telescope_agrees & point_agrees & _).
  rewrite premises_agree, telescope_agrees, point_agrees, unfold_eqT, !unfold_instantiate_ty, map_app.
  cbn [map unfold_judgment unfold_tm]. rewrite unfold_instantiate_ty. unfold unfold_ctx. now rewrite map_app.
Qed.
End Contract.
