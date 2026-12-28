(* Inductive renaming of contractions with premises in one ambient context. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import RenamingInduction TypedRenaming RenamingStructural
  SubstitutionJudgment RuleWidths NamedTermSubstitution ConeSubstitution
  InverseResidualSubstitution ArrowRuleSubstitution SourceSubstitution StructureSourceSubstitution.

Definition local_contraction_renaming Σ E : Prop :=
  (forall Ω target f, local_contraction_substitution Ω target f E) /\
  (forall Ω K, contracts_to Ω E = Some K -> Forall (local_premise_in Ω) (premises K)) /\
  (forall Ω target f K K' ρ C,
    contracts_to Ω E = Some K -> contracts_to target (sub_tel f E) = Some K' ->
    derivable Σ (condition K C) -> derivable Σ (condition K' (ren_ty ρ C))).

Local Lemma rename_con_syntax ρ E C p s :
  ren ρ (con E C p s) =
  con (sub_tel (fun i => var (ρ i)) E) (ren_ty (up_ren (tel_size E) ρ) C)
    (ren ρ p) (ren_args ρ s).
Proof.
  rewrite !ren_tm_as_sub, ren_ty_as_sub, ren_args_as_sub_args.
  cbn [sub tr_tm]. f_equal. apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Local Lemma rename_conb_syntax ρ E C p :
  ren ρ (conb E C p) =
  conb (sub_tel (fun i => var (ρ i)) E) (ren_ty (up_ren (tel_size E) ρ) C) (ren ρ p).
Proof.
  rewrite !ren_tm_as_sub, ren_ty_as_sub.
  cbn [sub tr_tm]. f_equal. apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Local Lemma rename_eqT ρ A x y :
  ren_ty ρ (eqT A x y) = eqT (ren_ty ρ A) (ren ρ x) (ren ρ y).
Proof. now rewrite !ren_ty_as_sub, !ren_tm_as_sub, subst_eqT. Qed.

Local Lemma rename_contraction_common Σ Ω Γ Δ F ρ E K C p :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  local_contraction_renaming Σ E -> contracts_to Ω E = Some K ->
  Forall (renaming_preserves_at Σ) (premises K) ->
  renaming_preserves_at Σ (j_ty (telescope K ++ Ω) C) ->
  derivable Σ (condition K C) ->
  renaming_preserves_at Σ (j_tm Ω p (C[^ point_ K])) ->
  let target := ren_prefix ρ F ++ Δ in
  let lifted := up_ren (length F) ρ in
  let C' := ren_ty (up_ren (tel_size E) lifted) C in
  exists K',
    contracts_to target (sub_tel (fun i => var (lifted i)) E) = Some K' /\
    telescope K' = ren_prefix lifted (telescope K) /\
    point_ K' = ren_args lifted (point_ K) /\
    Forall (derivable Σ) (premises K' ++
      [j_ty (telescope K' ++ target) C'; condition K' C';
       j_tm target (ren lifted p) (C'[^ point_ K'])]).
Proof.
  intros shape typed [action [local guard]] row IH motive condition point.
  intros target lifted C'.
  pose proof (action Ω target (fun i => var (lifted i))) as images.
  unfold local_contraction_substitution in images. rewrite row in images.
  destruct (contracts_to target (sub_tel (fun i => var (lifted i)) E)) as [K'|] eqn:image;
    [|discriminate].
  cbn [option_map] in images. injection images as local_image telescope_image point_image.
  change (ren_prefix lifted (telescope K) = telescope K') in telescope_image.
  rewrite <- ren_args_as_sub_args in point_image.
  exists K'. split; [reflexivity|]. split; [now symmetry|]. split; [now symmetry|].
  apply Forall_app. split.
  - exact (rename_local_premises Σ Ω Γ Δ F ρ _ _ shape typed (local Ω K row) IH local_image).
  - constructor.
    + pose proof (rename_type_under_prefix Σ Ω (telescope K) C motive Γ Δ F ρ shape typed) as renamed.
      change (derivable Σ (j_ty (ren_prefix lifted (telescope K) ++ target)
        (ren_ty (up_ren (length (telescope K)) lifted) C))) in renamed.
      rewrite (contraction_telescope_length _ _ _ row), telescope_image in renamed. exact renamed.
    + constructor.
      * eapply guard; [exact row | exact image | exact condition].
      * constructor; [|constructor].
        pose proof (point Γ Δ F ρ shape typed) as renamed.
        change (derivable Σ (j_tm target (ren lifted p) (ren_ty lifted (C[^ point_ K])))) in renamed.
        rewrite ren_ty_args, (contraction_point_length _ _ _ row), point_image in renamed.
        exact renamed.
Qed.

Lemma rename_local_con_at Σ Ω E C p s A ps :
  local_contraction_renaming Σ E -> rule_tm Σ Ω (con E C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (con E C p s) A).
Proof.
  intros local table premises IH Γ Δ F ρ shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω E) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in premises as [_ premises]. apply Forall_app in IH as [core IH].
  destruct (rename_contraction_common Σ Ω Γ Δ F ρ E K C p shape typed local contracted
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail premises))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & telescope_image & _ & common).
  assert (width : length s = tel_size E).
  { rewrite <- (contraction_telescope_length _ _ _ contracted).
    apply (arguments_length Σ Ω s). exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))). }
  rewrite rename_con_syntax, ren_ty_args, width.
  apply Forall_app in common as [renamed tail].
  eapply derive.
  - apply r_tm. cbn [rule_tm]. now rewrite image.
  - apply Forall_app. split; [exact renamed|].
    constructor; [exact (Forall_inv tail) |].
    constructor; [exact (Forall_inv (Forall_inv_tail tail)) |].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail tail))) |].
    constructor; [|constructor]. rewrite telescope_image.
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))) Γ Δ F ρ shape typed).
Qed.

Lemma rename_local_conb_at Σ Ω E C p A ps :
  local_contraction_renaming Σ E -> rule_tm Σ Ω (conb E C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (conb E C p) A).
Proof.
  intros local table premises IH Γ Δ F ρ shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω E) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in premises as [_ premises]. apply Forall_app in IH as [core IH].
  destruct (rename_contraction_common Σ Ω Γ Δ F ρ E K C p shape typed local contracted
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail premises))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & _ & point_image & common).
  rewrite rename_conb_syntax, rename_eqT, ren_ty_args, (contraction_point_length _ _ _ contracted).
  rewrite rename_con_syntax, <- point_image.
  eapply derive; [apply r_tm; cbn [rule_tm]; now rewrite image | exact common].
Qed.

Local Lemma rename_maps_condition Σ ρ C :
  derivable Σ (j_side (s_maps C)) ->
  derivable Σ (j_side (s_maps (ren_ty ρ C))).
Proof.
  intros derived. apply (derivable_side_holds Σ) in derived.
  eapply derive; [apply r_side|constructor].
  change (of_maps C) in derived. change (of_maps (ren_ty ρ C)).
  revert derived. induction C as [|Xs Z|k g A IH x y];
    cbn [of_maps ren_ty tr_ty]; auto.
Qed.

Local Lemma rename_cells_condition Σ ρ C :
  derivable Σ (j_side (s_cells C)) ->
  derivable Σ (j_side (s_cells (ren_ty ρ C))).
Proof.
  intros derived. apply (derivable_side_holds Σ) in derived.
  eapply derive; [apply r_side|constructor].
  destruct C; cbn [side_holds ren_ty tr_ty] in *; congruence.
Qed.

Lemma residual_local_contraction_renaming Σ left A C Ws t :
  local_contraction_renaming Σ (eRes left A C Ws t).
Proof.
  split; [intros Ω target f; exact (residual_contraction_substitution Ω target f left A C Ws t)|]. split.
  - intros Ω K row.
    pose proof (f_equal (option_map premises) row) as listed.
    cbn [contracts_to option_map premises] in listed.
    injection listed as <-. repeat constructor.
  - intros Ω target f K K' ρ B row image.
    pose proof (f_equal (option_map (fun K0 => condition K0 B)) row) as before.
    pose proof (f_equal (option_map (fun K0 => condition K0 (ren_ty ρ B))) image) as after.
    cbn [contracts_to option_map condition] in before.
    cbn [sub_tel tr_tel contracts_to option_map condition] in after.
    injection before as <-. injection after as <-. apply rename_maps_condition.
Qed.

Lemma arrow_local_contraction_renaming Σ Xs Ys A bs p q r :
  local_contraction_renaming Σ (eArr Xs Ys A bs p q r).
Proof.
  split; [intros Ω target f; exact (arrow_contraction_substitution Ω target f Xs Ys A bs p q r)|]. split.
  - intros Ω K row.
    pose proof (f_equal (option_map premises) row) as listed.
    cbn [contracts_to option_map premises] in listed.
    injection listed as <-. repeat constructor.
  - intros Ω target f K K' ρ B row image.
    pose proof (f_equal (option_map (fun K0 => condition K0 B)) row) as before.
    pose proof (f_equal (option_map (fun K0 => condition K0 (ren_ty ρ B))) image) as after.
    cbn [contracts_to option_map condition] in before.
    cbn [sub_tel tr_tel contracts_to option_map condition] in after.
    injection before as <-. injection after as <-. apply rename_maps_condition.
Qed.

Local Lemma equality_refl_substitution f H u : sub f (refl H u) = refl (sub_hom f H) (sub f u).
Proof.
  unfold refl, over_generic.
  now rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution,
    shape_args_substitution, subst_gencoh, subst_args_app.
Qed.

Local Lemma equality_contraction_substitution Γ Δ f left g A u :
  local_contraction_substitution Γ Δ f (ePt left g A u).
Proof.
  unfold local_contraction_substitution.
  cbn [sub_tel tr_tel contracts_to option_map premises telescope point_].
  fold sub sub_ty sub_args.
  change (refl (match faces (view A) with [] => set_gap g (view A) | _ => view A end) u)
    with (refl (inverse_hom g A) u).
  change (refl (match faces (view (sub_ty f A)) with
    [] => set_gap g (view (sub_ty f A)) | _ => view (sub_ty f A) end) (sub f u))
    with (refl (inverse_hom g (sub_ty f A)) (sub f u)).
  assert (zero : forall i, up_sub 0 f i = f i).
  { intros i. change (up_sub 0 f (0 + i) = f i). rewrite up_sub_shift. apply wk_zero. }
  destruct left; cbn [map sub_args substitute_local_judgment sub_ctx length].
  all: rewrite (sub_ty_agree_globally (up_sub 0 f) f _ zero).
  all: cbn [sub_ty tr_ty]; fold sub sub_ty.
  all: now rewrite subst_wk_ty, sub_wk_ambient, equality_refl_substitution, subst_inverse_hom.
Qed.

Lemma equality_local_contraction_renaming Σ left g A u :
  local_contraction_renaming Σ (ePt left g A u).
Proof.
  split; [intros Ω target f; exact (equality_contraction_substitution Ω target f left g A u)|]. split.
  - intros Ω K row.
    pose proof (f_equal (option_map premises) row) as listed.
    cbn [contracts_to option_map premises] in listed.
    injection listed as <-. repeat constructor.
  - intros Ω target f K K' ρ B row image.
    pose proof (f_equal (option_map (fun K0 => condition K0 B)) row) as before.
    pose proof (f_equal (option_map (fun K0 => condition K0 (ren_ty ρ B))) image) as after.
    cbn [contracts_to option_map condition] in before.
    cbn [sub_tel tr_tel contracts_to option_map condition] in after.
    injection before as <-. injection after as <-. apply rename_cells_condition.
Qed.
