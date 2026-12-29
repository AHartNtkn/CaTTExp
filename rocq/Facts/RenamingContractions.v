(* Inductive renaming of contractions with premises in one ambient context. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ConeSubstitution
  InverseResidualSubstitution NamedTermSubstitution RenamingInduction
  RuleWidths SourceSubstitution StructureSourceSubstitution SubstitutionJudgment TypedRenaming.

Definition local_contraction_renaming Σ E : Prop :=
  (forall Ω target f, local_contraction_substitution Ω target f E) /\
  (forall Ω K, contracts_to Ω E = Some K -> Forall (local_premise_in Ω) (premises K)) /\
  (forall Ω target f K K' ρ C,
    contracts_to Ω E = Some K -> contracts_to target (sub_tel f E) = Some K' ->
    derivable Σ (condition K C) -> derivable Σ (condition K' (ren_ty ρ C))).

Local Lemma rename_con_syntax ρ E C p s :
  ren ρ (con E C p s) =
  con (sub_motive (fun i => var (ρ i)) E) (ren_ty (up_ren (tel_size (motive_tel E)) ρ) C)
    (ren ρ p) (ren_args ρ s).
Proof.
  rewrite !ren_tm_as_sub, ren_ty_as_sub, ren_args_as_sub_args.
  cbn [sub tr_tm]. f_equal. apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Local Lemma rename_conb_syntax ρ E C p :
  ren ρ (conb E C p) =
  conb (sub_motive (fun i => var (ρ i)) E) (ren_ty (up_ren (tel_size (motive_tel E)) ρ) C) (ren ρ p).
Proof.
  rewrite !ren_tm_as_sub, ren_ty_as_sub.
  cbn [sub tr_tm]. f_equal. apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Local Lemma rename_eqT ρ A x y :
  ren_ty ρ (eqT A x y) = eqT (ren_ty ρ A) (ren ρ x) (ren ρ y).
Proof. now rewrite !ren_ty_as_sub, !ren_tm_as_sub, subst_eqT. Qed.

Definition contraction_body Σ Ω K M C p : Prop :=
  Forall (derivable Σ) (premises K ++
    [j_ty (telescope K ++ Ω) C; motive_condition Ω K M C; j_tm Ω p (C[^ point_ K])]).

(* Read the condition from the computed row before transporting it to K. *)
Local Lemma contraction_result_property (P : contraction -> Prop) result K :
  result = Some K ->
  (match result with Some row => P row | None => True end) -> P K.
Proof. now intros ->. Qed.

Lemma contraction_condition_at Γ E K C :
  contracts_to Γ E = Some K ->
  condition K C =
    match E with
    | ePt _ _ _ _ => j_side (s_cells C)
    | eMor P _ => j_natural (telescope K ++ Γ) P C no_families
    | _ => j_side (s_maps C)
    end.
Proof.
  intros result. pattern K.
  apply (contraction_result_property _ _ _ result).
  destruct E as [left g A u|P s|P s|Xs Ys A bs p q r|left A C' Ws t]; cbn [contracts_to].
  - reflexivity.
  - destruct (subst_ok Γ s (sg_ctx (entries P))), (dir_of P); first [reflexivity | exact I].
  - destruct (subst_ok Γ s (sg_ctx (entries P))); [reflexivity|exact I].
  - reflexivity.
  - reflexivity.
Qed.

Lemma assemble_contraction_body Σ Ω Γ Δ F ρ E K K' C p :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  contracts_to Ω (motive_tel E) = Some K ->
  let target := ren_prefix ρ F ++ Δ in
  let lifted := up_ren (length F) ρ in
  let C' := ren_ty (up_ren (tel_size (motive_tel E)) lifted) C in
  telescope K' = ren_prefix lifted (telescope K) ->
  point_ K' = ren_args lifted (point_ K) ->
  Forall (derivable Σ) (premises K') ->
  renaming_preserves_at Σ (j_ty (telescope K ++ Ω) C) ->
  derivable Σ (motive_condition target K' (sub_motive (fun i => var (lifted i)) E) C') ->
  renaming_preserves_at Σ (j_tm Ω p (C[^ point_ K])) ->
  contraction_body Σ target K' (sub_motive (fun i => var (lifted i)) E) C' (ren lifted p).
Proof.
  intros shape typed row target lifted C' telescope_image point_image core motive guard point.
  unfold contraction_body. apply Forall_app. split; [exact core|].
  constructor.
  - pose proof (rename_type_under_prefix Σ Ω (telescope K) C motive Γ Δ F ρ shape typed) as image.
    change (derivable Σ (j_ty (ren_prefix lifted (telescope K) ++ target)
      (ren_ty (up_ren (length (telescope K)) lifted) C))) in image.
    now rewrite (contraction_telescope_length _ _ _ row), <- telescope_image in image.
  - constructor; [exact guard|]. constructor; [|constructor].
    pose proof (point Γ Δ F ρ shape typed) as image.
    change (derivable Σ (j_tm target (ren lifted p) (ren_ty lifted (C[^ point_ K])))) in image.
    now rewrite ren_ty_args, (contraction_point_length _ _ _ row), <- point_image in image.
Qed.

(* The input action is also used by the standalone telescope judgment. *)
Definition contraction_input_renaming Σ E : Prop :=
  forall Ω Γ Δ F ρ K,
    Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
    contracts_to Ω E = Some K ->
    Forall (derivable Σ) (premises K) ->
    Forall (renaming_preserves_at Σ) (premises K) ->
    let target := ren_prefix ρ F ++ Δ in
    let lifted := up_ren (length F) ρ in
    exists K',
      contracts_to target (sub_tel (fun i => var (lifted i)) E) = Some K' /\
      telescope K' = ren_prefix lifted (telescope K) /\
      point_ K' = ren_args lifted (point_ K) /\
      Forall (derivable Σ) (premises K').

Lemma local_contraction_input_renaming Σ E :
  local_contraction_renaming Σ E -> contraction_input_renaming Σ E.
Proof.
  intros [action [local _]] Ω Γ Δ F ρ K shape typed row _ IH target lifted.
  pose proof (action Ω target (fun i => var (lifted i))) as images.
  unfold local_contraction_substitution in images. rewrite row in images.
  destruct (contracts_to target (sub_tel (fun i => var (lifted i)) E)) as [K'|];
    [|discriminate].
  cbn [option_map] in images. injection images as local_image telescope_image point_image.
  change (ren_prefix lifted (telescope K) = telescope K') in telescope_image.
  rewrite <- ren_args_as_sub_args in point_image.
  exists K'. split; [reflexivity|]. split; [now symmetry|]. split; [now symmetry|].
  exact (rename_local_premises Σ Ω Γ Δ F ρ _ _ shape typed (local Ω K row) IH local_image).
Qed.

Definition contraction_row_renaming Σ E : Prop :=
  forall Ω Γ Δ F ρ K C p,
    Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
    contracts_to Ω (motive_tel E) = Some K ->
    contraction_body Σ Ω K E C p ->
    Forall (renaming_preserves_at Σ) (premises K) ->
    renaming_preserves_at Σ (j_ty (telescope K ++ Ω) C) ->
    renaming_preserves_at Σ (motive_condition Ω K E C) ->
    renaming_preserves_at Σ (j_tm Ω p (C[^ point_ K])) ->
    let target := ren_prefix ρ F ++ Δ in
    let lifted := up_ren (length F) ρ in
    let C' := ren_ty (up_ren (tel_size (motive_tel E)) lifted) C in
    exists K',
      contracts_to target (sub_tel (fun i => var (lifted i)) (motive_tel E)) = Some K' /\
      telescope K' = ren_prefix lifted (telescope K) /\
      point_ K' = ren_args lifted (point_ K) /\
      contraction_body Σ target K' (sub_motive (fun i => var (lifted i)) E) C' (ren lifted p).

Local Lemma local_contraction_row_renaming Σ E :
  local_contraction_renaming Σ E -> contraction_row_renaming Σ E.
Proof.
  intros local Ω Γ Δ F ρ K C p shape typed row body IH motive _ point.
  unfold contraction_body in body. apply Forall_app in body as [prefix rest].
  destruct (local_contraction_input_renaming Σ E local Ω Γ Δ F ρ K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_contraction_body Σ Ω Γ Δ F ρ E K K' C p shape typed row); try assumption.
  destruct local as (_ & _ & guard).
  eapply guard; [exact row | exact image | exact (Forall_inv (Forall_inv_tail rest))].
Qed.

Lemma rename_con_with Σ Ω E C p s A ps :
  contraction_row_renaming Σ E -> rule_tm Σ Ω (con E C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (con E C p s) A).
Proof.
  intros action table premises IH Γ Δ F ρ shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in premises as [prefix premises]. apply Forall_app in IH as [core IH].
  assert (body : contraction_body Σ Ω K E C p).
  { unfold contraction_body. apply Forall_app. split; [exact prefix|].
    constructor; [exact (Forall_inv premises)|].
    constructor; [exact (Forall_inv (Forall_inv_tail premises))|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises)))|constructor]. }
  destruct (action Ω Γ Δ F ρ K C p shape typed contracted body
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & telescope_image & _ & common).
  assert (width : length s = tel_size (motive_tel E)).
  { rewrite <- (contraction_telescope_length _ _ _ contracted).
    apply (arguments_length Σ Ω s). exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))). }
  rewrite rename_con_syntax, ren_ty_args, width.
  unfold contraction_body in common. apply Forall_app in common as [renamed tail].
  eapply derive.
  - apply r_tm. cbn [rule_tm]. now rewrite motive_tel_substitution, image.
  - apply Forall_app. split; [exact renamed|].
    constructor; [exact (Forall_inv tail) |].
    constructor; [exact (Forall_inv (Forall_inv_tail tail)) |].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail tail))) |].
    constructor; [|constructor]. rewrite telescope_image.
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))) Γ Δ F ρ shape typed).
Qed.

Lemma rename_conb_with Σ Ω E C p A ps :
  contraction_row_renaming Σ E -> rule_tm Σ Ω (conb E C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (conb E C p) A).
Proof.
  intros action table premises IH Γ Δ F ρ shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in IH as [core IH].
  destruct (action Ω Γ Δ F ρ K C p shape typed contracted premises
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & _ & point_image & common).
  rewrite rename_conb_syntax, rename_eqT, ren_ty_args, (contraction_point_length _ _ _ contracted).
  rewrite rename_con_syntax, <- point_image.
  eapply derive; [apply r_tm; cbn [rule_tm]; now rewrite motive_tel_substitution, image | exact common].
Qed.

Lemma rename_local_con_at Σ Ω E C p s A ps :
  local_contraction_renaming Σ E -> rule_tm Σ Ω (con E C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (con E C p s) A).
Proof. intros local. apply rename_con_with, local_contraction_row_renaming, local. Qed.

Lemma rename_local_conb_at Σ Ω E C p A ps :
  local_contraction_renaming Σ E -> rule_tm Σ Ω (conb E C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (conb E C p) A).
Proof. intros local. apply rename_conb_with, local_contraction_row_renaming, local. Qed.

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

Local Definition equality_telescope_entry (left : bool) g A u :=
  if left then cell Eq g (wk_ty 1 A) (wk 1 u) (var 0)
  else cell Eq g (wk_ty 1 A) (var 0) (wk 1 u).

Local Lemma equality_telescope_entry_substitution f left g A u :
  sub_ty (up_sub 1 f) (equality_telescope_entry left g A u) =
  equality_telescope_entry left g (sub_ty f A) (sub f u).
Proof.
  destruct left; cbn [equality_telescope_entry sub_ty tr_ty]; fold sub sub_ty;
    now rewrite subst_wk_ty, sub_wk_ambient.
Qed.

Local Lemma equality_telescope_substitution f left g A u :
  sub_ctx f [equality_telescope_entry left g A u; A] =
    [equality_telescope_entry left g (sub_ty f A) (sub f u); sub_ty f A].
Proof.
  cbn [sub_ctx length].
  apply (f_equal2 (@cons _)).
  - apply equality_telescope_entry_substitution.
  - apply (f_equal (fun B => [B])).
    apply sub_ty_agree_globally.
    intros i. change (up_sub 0 f (0 + i) = f i).
    rewrite up_sub_shift. apply wk_zero.
Qed.

Local Lemma equality_point_substitution f g A u :
  sub f (refl (inverse_hom g A) u) =
  refl (inverse_hom g (sub_ty f A)) (sub f u).
Proof. now rewrite equality_refl_substitution, subst_inverse_hom. Qed.

Local Lemma equality_contraction_substitution Γ Δ f left g A u :
  local_contraction_substitution Γ Δ f (ePt left g A u).
Proof.
  unfold local_contraction_substitution.
  change (sub_tel f (ePt left g A u)) with (ePt left g (sub_ty f A) (sub f u)).
  cbn [contracts_to option_map premises telescope point_].
  apply (f_equal (@Some _)).
  apply (f_equal2 (@Datatypes.pair _ _)); [apply (f_equal2 (@Datatypes.pair _ _))|].
  - reflexivity.
  - exact (equality_telescope_substitution f left g A u).
  - exact (f_equal (fun t => [t; sub f u]) (equality_point_substitution f g A u)).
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
