(* Renaming the contractions that compute over a signature. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Renaming Scope.
From CaTTExp.Facts Require Import RenamingContractions SignatureContractionPremises
  SignatureContractionSubstitution PlacesAmbientPlacement RenamingInduction RenamingSyntax
  RuleWidths SourceSubstitution TypingScope RuleScope.
Import ListNotations.

Local Lemma contraction_input_scoped Σ Ω E K :
  definitions_ok Σ -> contracts_to Ω E = Some K ->
  Forall (derivable Σ) (premises K) -> scoped_tel (length Ω) E.
Proof.
  intros checked row core. apply (contraction_input_scope Σ Ω E K row core).
  eapply Forall_impl; [|exact core].
  exact (RuleScope.derivable_full_scope Σ (checked_registry_term_results Σ checked)).
Qed.

Local Lemma rename_morphism_guard Σ Ω Γ Δ F ρ P E E' C :
  Ω = F ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  length E = sg_mor P + sg_size P ->
  E' = ren_prefix (up_ren (length F) ρ) E ->
  renaming_preserves_at Σ (j_natural (E ++ Ω) P C) ->
  let lifted := up_ren (length F) ρ in
  derivable Σ (j_natural (E' ++ (ren_prefix ρ F ++ Δ))
    (sub_sg (fun i => var (lifted i)) P)
    (ren_ty (up_ren (sg_size P + sg_mor P) lifted) C)).
Proof.
  intros shape typed width telescope_image IH lifted.
  pose proof (IH Γ Δ E F ρ ltac:(now rewrite shape) width typed) as image.
  rewrite ren_prefix_app, <- app_assoc, <- telescope_image in image.
  rewrite length_app, width in image.
  assert (indices : forall i,
    up_ren (sg_size P + sg_mor P) lifted i =
    up_ren (sg_mor P + sg_size P + length F) ρ i).
  { intros i. unfold lifted. rewrite up_ren_plus. now rewrite (Nat.add_comm (sg_size P) (sg_mor P)). }
  rewrite (ren_ty_ext _ _ indices). exact image.
Qed.

Local Lemma sub_lift_tel f P s :
  sub_tel f (eLift P s) = eLift (sub_sg f P) (sub_args f s).
Proof. reflexivity. Qed.

Lemma rename_lift_contraction_input (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_input_renaming Σ (eLift P s).
Proof.
  intros checked Ω Γ Δ F ρ K shape typed row core IH.
  pose proof (contraction_input_scoped Σ Ω _ _ checked row core) as scope.
  change (scoped_sg (length Ω) P /\ scoped_args (length Ω) s) in scope.
  destruct scope as [scope _]. destruct P as [d es].
  destruct (subst_ok Ω s (sg_ctx es)) as [ps|] eqn:args.
  2: { destruct d; cbn [contracts_to entries dir_of] in row; now rewrite args in row. }
  destruct d.
  all: pose proof row as selected; cbn [contracts_to entries dir_of] in selected;
    rewrite args in selected; injection selected as <-.
  all: cbn [premises] in core, IH.
  all: match type of core with
       | Forall _ (j_side (s_signature ?P) :: _) =>
           pose proof (derivable_side_holds Σ (s_signature P) (Forall_inv core)) as placed
       end.
  all: assert (entries_ok : all_entries _ [] [] None es)
       by (unfold first_or_last in placed; inversion placed; eassumption).
  all: pose proof (Forall_inv_tail core) as actual.
  all: lazymatch type of row with contracts_to _ (eLift ?P _) = _ =>
    change (Forall (derivable Σ) (sg_ok Ω P ++ ps)) in actual
  end.
  all: apply Forall_app in actual as [actual _].
  all: destruct (rename_signature_contraction_inputs Σ Ω Γ Δ F ρ _ es _ s ps
    checked shape typed entries_ok args actual (Forall_inv_tail IH))
    as (context & signature_ok & qs & new_args & typed_args).
  all: set (target := ren_prefix ρ F ++ Δ) in *;
    set (lifted := up_ren (length F) ρ) in *;
    set (f := fun i => var (lifted i)) in *.
  all: pose proof (lift_contraction_data_substitution slices (length Ω) f _ _ es s
    entries_ok scope context ltac:(rewrite (subst_ok_length _ _ _ _ args), sg_ctx_length; reflexivity)) as data.
  all: cbv beta iota zeta in data; destruct data as [telescope_action point_action].
  all: assert (args_image := new_args); rewrite ren_args_as_sub_args in args_image; fold f in args_image.
  all: cbv beta iota zeta; fold target lifted f; rewrite sub_lift_tel.
  all: unfold contracts_to; cbv beta iota zeta.
  all: rewrite args_image; cbn [option_map].
  all: eexists; split; [reflexivity|].
  all: split; [symmetry; exact telescope_action|];
    split; [rewrite ren_args_as_sub_args; symmetry; exact point_action|].
  all: cbn [premises]; constructor;
       [eapply derive; [apply r_side; now apply first_or_last_ambient_substitution|constructor]
       |apply Forall_app; now split].
Qed.

Local Lemma sub_morphism_tel f P s :
  sub_tel f (eMor P s) = eMor (sub_sg f P) (sub_args f s).
Proof. reflexivity. Qed.

Lemma rename_morphism_contraction_input (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_input_renaming Σ (eMor P s).
Proof.
  intros checked Ω Γ Δ F ρ K shape typed row core IH.
  pose proof (contraction_input_scoped Σ Ω _ _ checked row core) as scope.
  change (scoped_sg (length Ω) P /\ scoped_args (length Ω) s) in scope.
  destruct scope as [scope _]. destruct P as [d es].
  set (P := Sg d es) in *.
  destruct (subst_ok Ω s (sg_ctx es)) as [ps|] eqn:args.
  2: { unfold contracts_to in row. cbv beta iota zeta in row.
       assert (empty : subst_ok Ω s (sg_ctx (entries P)) = None) by exact args.
       now rewrite empty in row. }
  pose proof row as selected. unfold contracts_to in selected. cbv beta iota zeta in selected.
  assert (chosen : subst_ok Ω s (sg_ctx (entries P)) = Some ps) by exact args.
  rewrite chosen in selected. injection selected as <-.
  cbn [premises] in core, IH.
  pose proof (derivable_side_holds Σ (s_any P) (Forall_inv core)) as placed.
  change (any_signature P) in placed.
  pose proof (Logic.proj1 placed) as entries_ok.
  pose proof (Forall_inv_tail core) as actual.
  change (Forall (derivable Σ) (sg_ok Ω P ++ ps)) in actual.
  apply Forall_app in actual as [actual _].
  destruct (rename_signature_contraction_inputs Σ Ω Γ Δ F ρ d es AnySignature s ps
    checked shape typed entries_ok args actual (Forall_inv_tail IH))
    as (context & signature_ok & qs & new_args & typed_args).
  set (target := ren_prefix ρ F ++ Δ) in *.
  set (lifted := up_ren (length F) ρ) in *.
  set (f := fun i => var (lifted i)) in *.
  set (Q := sub_sg f P) in *.
  pose proof (morphism_contraction_data_substitution slices (length Ω) f AnySignature d es s
    entries_ok scope context ltac:(rewrite (subst_ok_length _ _ _ _ args), sg_ctx_length; reflexivity)) as data.
  cbv zeta in data. destruct data as [telescope_action point_action].
  assert (args_image : subst_ok target (sub_args f s) (sg_ctx (entries Q)) = Some qs).
  { unfold f. rewrite <- ren_args_as_sub_args. exact new_args. }
  cbv beta iota zeta. fold target lifted f. rewrite sub_morphism_tel.
  fold Q. unfold contracts_to. cbv beta iota zeta. rewrite args_image. cbn [option_map].
  eexists. split; [reflexivity|].
  split; [symmetry; exact telescope_action|].
  split; [rewrite ren_args_as_sub_args; symmetry; exact point_action|].
  cbn [premises]. constructor.
  - eapply derive; [apply r_side; now apply any_signature_ambient_substitution|constructor].
  - apply Forall_app. now split.
Qed.

Local Lemma lift_condition_at Γ P s K C :
  contracts_to Γ (eLift P s) = Some K -> condition K C = j_side (s_maps C).
Proof.
  destruct P as [d es]. destruct d; cbn [contracts_to entries dir_of].
  all: destruct (subst_ok Γ s (sg_ctx es)); [now intros [= <-]|discriminate].
Qed.

Local Lemma morphism_condition_at Γ P s K C :
  contracts_to Γ (eMor P s) = Some K -> condition K C = j_natural (telescope K ++ Γ) P C.
Proof.
  unfold contracts_to. destruct (subst_ok Γ s (sg_ctx (entries P)));
    [now intros [= <-]|discriminate].
Qed.

Local Lemma rename_lift_contraction_action (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_row_renaming Σ (eLift P s).
Proof.
  intros checked Ω Γ Δ F ρ K C p shape typed row body IH motive _ point.
  unfold contraction_body in body. apply Forall_app in body as [prefix rest].
  destruct (rename_lift_contraction_input slices Σ P s checked Ω Γ Δ F ρ K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_contraction_body Σ Ω Γ Δ F ρ (eLift P s) K K' C p shape typed row); try assumption.
  pose proof (Forall_inv (Forall_inv_tail rest)) as guard.
  rewrite (lift_condition_at _ _ _ _ _ row) in guard.
  rewrite sub_lift_tel in image. rewrite (lift_condition_at _ _ _ _ _ image).
  now apply RenamingContractions.rename_maps_condition.
Qed.

Local Lemma rename_morphism_contraction_action (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_row_renaming Σ (eMor P s).
Proof.
  intros checked Ω Γ Δ F ρ K C p shape typed row body IH motive guard point.
  unfold contraction_body in body. apply Forall_app in body as [prefix _].
  destruct (rename_morphism_contraction_input slices Σ P s checked Ω Γ Δ F ρ K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_contraction_body Σ Ω Γ Δ F ρ (eMor P s) K K' C p shape typed row); try assumption.
  rewrite (morphism_condition_at _ _ _ _ _ row) in guard.
  rewrite sub_morphism_tel in image. rewrite (morphism_condition_at _ _ _ _ _ image).
  eapply (rename_morphism_guard Σ Ω Γ Δ F ρ P); try eassumption.
  rewrite (contraction_telescope_length _ _ _ row). cbn [tel_size]. lia.
Qed.

Theorem rename_lift_con_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s C p e A ps :
  definitions_ok Σ ->
  rule_tm Σ Ω (con (eLift P s) C p e) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (con (eLift P s) C p e) A).
Proof. intros checked. apply rename_con_with. now apply rename_lift_contraction_action. Qed.

Theorem rename_lift_conb_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s C p A ps :
  definitions_ok Σ ->
  rule_tm Σ Ω (conb (eLift P s) C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (conb (eLift P s) C p) A).
Proof. intros checked. apply rename_conb_with. now apply rename_lift_contraction_action. Qed.

Theorem rename_morphism_con_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s C p e A ps :
  definitions_ok Σ ->
  rule_tm Σ Ω (con (eMor P s) C p e) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (con (eMor P s) C p e) A).
Proof. intros checked. apply rename_con_with. now apply rename_morphism_contraction_action. Qed.

Theorem rename_morphism_conb_aligned (slices : aligned_slice_ambient_transport) Σ Ω P s C p A ps :
  definitions_ok Σ ->
  rule_tm Σ Ω (conb (eMor P s) C p) = Some (ps, A) ->
  Forall (derivable Σ) ps -> Forall (renaming_preserves_at Σ) ps ->
  renaming_preserves_at Σ (j_tm Ω (conb (eMor P s) C p) A).
Proof. intros checked. apply rename_conb_with. now apply rename_morphism_contraction_action. Qed.
