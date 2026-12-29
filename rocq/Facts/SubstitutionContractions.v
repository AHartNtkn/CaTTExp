(* Shared substitution action for a contraction telescope and the two term
   rows that use it. Standalone contractions use only the input action. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution PlacesAmbientSyntax
  RenamingContractions RenamingInduction RenamingSyntax RuleWidths SubstitutionInduction SubstitutionJudgment.
Import ListNotations.

Definition contraction_input_substitution Σ E : Prop :=
  forall Ω Γ Δ F f K,
    Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
    contracts_to Ω E = Some K ->
    Forall (derivable Σ) (premises K) ->
    Forall (substitution_preserves_at Σ) (premises K) ->
    let target := sub_ctx f F ++ Δ in
    let lifted := up_sub (length F) f in
    exists K',
      contracts_to target (sub_tel lifted E) = Some K' /\
      telescope K' = sub_ctx lifted (telescope K) /\
      point_ K' = sub_args lifted (point_ K) /\
      Forall (derivable Σ) (premises K').

Lemma local_contraction_input_substitution Σ E :
  local_contraction_renaming Σ E -> contraction_input_substitution Σ E.
Proof.
  intros [action [local _]] Ω Γ Δ F f K shape typed row _ IH target lifted.
  pose proof (action Ω target lifted) as images.
  unfold local_contraction_substitution in images. rewrite row in images.
  destruct (contracts_to target (sub_tel lifted E)) as [K'|]; [|discriminate].
  cbn [option_map] in images. injection images as local_image telescope_image point_image.
  exists K'. split; [reflexivity|]. split; [now symmetry|]. split; [now symmetry|].
  exact (substitute_local_premises Σ Ω Γ Δ F f (premises K) (premises K')
    shape typed (local Ω K row) IH local_image).
Qed.

Lemma assemble_substituted_contraction_body Σ Ω Γ Δ F f E K K' C p :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  contracts_to Ω (motive_tel E) = Some K ->
  let target := sub_ctx f F ++ Δ in
  let lifted := up_sub (length F) f in
  let C' := sub_ty (up_sub (tel_size (motive_tel E)) lifted) C in
  telescope K' = sub_ctx lifted (telescope K) ->
  point_ K' = sub_args lifted (point_ K) ->
  Forall (derivable Σ) (premises K') ->
  substitution_preserves_at Σ (j_ty (telescope K ++ Ω) C) ->
  derivable Σ (motive_condition target K' (sub_motive lifted E) C') ->
  substitution_preserves_at Σ (j_tm Ω p (C[^ point_ K])) ->
  contraction_body Σ target K' (sub_motive lifted E) C' (sub lifted p).
Proof.
  intros shape typed row target lifted C' telescope_image point_image core motive guard point.
  unfold contraction_body. apply Forall_app. split; [exact core|].
  constructor.
  - pose proof (substitute_type_under_prefix Σ Ω (telescope K) C motive Γ Δ F f shape typed) as image.
    change (derivable Σ (j_ty (sub_ctx lifted (telescope K) ++ target)
      (sub_ty (up_sub (length (telescope K)) lifted) C))) in image.
    now rewrite (contraction_telescope_length _ _ _ row), <- telescope_image in image.
  - constructor; [exact guard|]. constructor; [|constructor].
    pose proof (point Γ Δ F f shape typed) as image.
    change (derivable Σ (j_tm target (sub lifted p) (sub_ty lifted (C[^ point_ K])))) in image.
    now rewrite subst_instantiated_type, (contraction_point_length _ _ _ row), <- point_image in image.
Qed.

Definition contraction_row_substitution Σ E : Prop :=
  forall Ω Γ Δ F f K C p,
    Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
    contracts_to Ω (motive_tel E) = Some K ->
    contraction_body Σ Ω K E C p ->
    Forall (substitution_preserves_at Σ) (premises K) ->
    substitution_preserves_at Σ (j_ty (telescope K ++ Ω) C) ->
    substitution_preserves_at Σ (motive_condition Ω K E C) ->
    substitution_preserves_at Σ (j_tm Ω p (C[^ point_ K])) ->
    let target := sub_ctx f F ++ Δ in
    let lifted := up_sub (length F) f in
    let C' := sub_ty (up_sub (tel_size (motive_tel E)) lifted) C in
    exists K',
      contracts_to target (sub_tel lifted (motive_tel E)) = Some K' /\
      telescope K' = sub_ctx lifted (telescope K) /\
      point_ K' = sub_args lifted (point_ K) /\
      contraction_body Σ target K' (sub_motive lifted E) C' (sub lifted p).

Local Lemma substitute_con_syntax f E C p s :
  sub f (con E C p s) = con (sub_motive f E) (sub_ty (up_sub (tel_size (motive_tel E)) f) C) (sub f p) (sub_args f s).
Proof. reflexivity. Qed.

Local Lemma substitute_conb_syntax f E C p :
  sub f (conb E C p) = conb (sub_motive f E) (sub_ty (up_sub (tel_size (motive_tel E)) f) C) (sub f p).
Proof. reflexivity. Qed.

Lemma substitute_con_with Σ Ω E C p s A ps :
  contraction_row_substitution Σ E -> rule_tm Σ Ω (con E C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (con E C p s) A).
Proof.
  intros action table premises IH Γ Δ F f shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in premises as [prefix premises]. apply Forall_app in IH as [core IH].
  assert (body : contraction_body Σ Ω K E C p).
  { unfold contraction_body. apply Forall_app. split; [exact prefix|].
    constructor; [exact (Forall_inv premises)|].
    constructor; [exact (Forall_inv (Forall_inv_tail premises))|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises)))|constructor]. }
  destruct (action Ω Γ Δ F f K C p shape typed contracted body
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & telescope_image & _ & common).
  assert (width : length s = tel_size (motive_tel E)).
  { rewrite <- (contraction_telescope_length _ _ _ contracted).
    apply (arguments_length Σ Ω s). exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))). }
  rewrite substitute_con_syntax, subst_instantiated_type, width.
  unfold contraction_body in common. apply Forall_app in common as [renamed tail].
  eapply derive.
  - apply r_tm. cbn [rule_tm]. now rewrite motive_tel_substitution, image.
  - apply Forall_app. split; [exact renamed|].
    constructor; [exact (Forall_inv tail)|].
    constructor; [exact (Forall_inv (Forall_inv_tail tail))|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail tail)))|].
    constructor; [|constructor]. rewrite telescope_image.
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))) Γ Δ F f shape typed).
Qed.

Lemma substitute_conb_with Σ Ω E C p A ps :
  contraction_row_substitution Σ E -> rule_tm Σ Ω (conb E C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (substitution_preserves_at Σ) ps ->
  substitution_preserves_at Σ (j_tm Ω (conb E C p) A).
Proof.
  intros action table premises IH Γ Δ F f shape typed.
  cbn [rule_tm] in table.
  destruct (contracts_to Ω (motive_tel E)) as [K|] eqn:contracted; [|discriminate].
  injection table as <- <-.
  apply Forall_app in IH as [core IH].
  destruct (action Ω Γ Δ F f K C p shape typed contracted premises
    core (Forall_inv IH) (Forall_inv (Forall_inv_tail IH))
    (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))))
    as (K' & image & _ & point_image & common).
  rewrite substitute_conb_syntax, subst_eqT, subst_instantiated_type, (contraction_point_length _ _ _ contracted).
  rewrite substitute_con_syntax, <- point_image.
  eapply derive; [apply r_tm; cbn [rule_tm]; now rewrite motive_tel_substitution, image|exact common].
Qed.

Local Lemma local_contraction_guard_substitution Σ Ω target E K K' f C :
  (forall P s, E <> eMor P s) ->
  contracts_to Ω E = Some K -> contracts_to target (sub_tel f E) = Some K' ->
  derivable Σ (condition K C) -> derivable Σ (condition K' (sub_ty (up_sub (tel_size E) f) C)).
Proof.
  intros ordinary row image guard.
  rewrite (contraction_condition_at _ _ _ _ row) in guard.
  rewrite (contraction_condition_at _ _ _ _ image).
  destruct E as [left g A u|P s|P s|Xs Ys A bs p q r|left A C' Ws t];
    cbn [sub_tel tr_tel] in *.
  3: exfalso; apply (ordinary P s); reflexivity.
  all: apply derivable_side_holds in guard.
  all: eapply derive; [apply r_side|constructor].
  1: destruct C; cbn [side_holds sub_ty tr_ty] in *; congruence.
  all: now apply of_maps_substitution.
Qed.

Lemma local_contraction_row_substitution Σ E :
  local_contraction_renaming Σ E ->
  (forall P s, E <> eMor P s) ->
  contraction_row_substitution Σ E.
Proof.
  intros local ordinary Ω Γ Δ F f K C p shape typed row body IH motive _ point.
  unfold contraction_body in body. apply Forall_app in body as [prefix rest].
  destruct (local_contraction_input_substitution Σ E local Ω Γ Δ F f K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_substituted_contraction_body Σ Ω Γ Δ F f E K K' C p shape typed row); try assumption.
  cbn [sub_motive tr_motive motive_condition].
  eapply local_contraction_guard_substitution; [exact ordinary|exact row|exact image|].
  exact (Forall_inv (Forall_inv_tail rest)).
Qed.

Definition telescope_contracts_substitution Σ : Prop :=
  forall Γ Δ F f E T δ,
    typed_substitution_action Σ Γ Δ f ->
    telescope_contracts Σ (F ++ Γ) E T δ ->
    let lifted := up_sub (length F) f in
    telescope_contracts Σ (sub_ctx f F ++ Δ)
      (sub_tel lifted E) (sub_ctx lifted T) (sub_args lifted δ).

Lemma substitute_telescope_contracts_with Σ :
  (forall J, derivable Σ J -> substitution_preserves_at Σ J) ->
  (forall E, contraction_input_substitution Σ E) ->
  telescope_contracts_substitution Σ.
Proof.
  intros derived inputs Γ Δ F f E T δ typed contracted lifted.
  destruct contracted as [K row source_core].
  assert (IH : Forall (substitution_preserves_at Σ) (premises K)).
  { eapply Forall_impl; [exact derived|exact source_core]. }
  destruct (inputs E _ Γ Δ F f K eq_refl typed row source_core IH)
    as (K' & image & telescope_image & point_image & core).
  cbv zeta in telescope_image, point_image. fold lifted in telescope_image, point_image.
  rewrite <- telescope_image, <- point_image.
  now apply telescope_contraction.
Qed.
