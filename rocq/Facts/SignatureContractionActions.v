(* Ambient action on lift and morphism contractions, including the protected
   naturality premise of the morphism row. *)
From Stdlib Require Import Lia List PeanoNat.
From CaTTExp.Kernel Require Import Renaming Rules Scope.
From CaTTExp.Facts Require Import PlacesAmbientPlacement RenamingContractions
  RenamingInduction RenamingSyntax RuleWidths SignatureContextSubstitution
  SignatureContractionSubstitution SourceSubstitution StructureSourceSubstitution
  SubstitutionContractions SubstitutionInduction TypedSignaturePremises.
Import ListNotations.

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
  all: rewrite ren_args_as_sub_args in new_args; fold f in new_args.
  all: lazymatch type of row with contracts_to _ (eLift (Sg ?d ?es0) ?s0) = Some ?K =>
    pose proof (checked_lift_contraction_image slices Σ Ω target f d es0 s0 ps qs K
      placed scope context row args new_args signature_ok typed_args) as action
  end.
  all: destruct action as (K' & image & telescope_image & point_image & core_image);
    exists K'; repeat split; try assumption.
  all: now rewrite ren_args_as_sub_args.
Qed.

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
  rewrite ren_args_as_sub_args in new_args. fold f in new_args.
  destruct (checked_morphism_contraction_image slices Σ Ω target f d es s ps qs _
    placed scope context row args new_args signature_ok typed_args)
    as (K' & image & telescope_image & point_image & core_image).
  exists K'. split; [exact image|]. split; [exact telescope_image|].
  split; [now rewrite ren_args_as_sub_args|exact core_image].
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
  rewrite (contraction_condition_at _ _ _ _ row) in guard.
  rewrite (contraction_condition_at _ _ _ _ image), sub_lift_tel.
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
  rewrite (contraction_condition_at _ _ _ _ row) in guard.
  rewrite (contraction_condition_at _ _ _ _ image), sub_morphism_tel.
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

Lemma substitute_lift_contraction_input (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_input_substitution Σ (eLift P s).
Proof.
  intros checked Ω Γ Δ F f K shape typed row core IH.
  pose proof (contraction_input_scoped Σ Ω _ _ checked row core)
    as [scope _].
  destruct P as [d es].
  destruct (subst_ok Ω s (sg_ctx es)) as [ps|] eqn:args.
  2: { destruct d; cbn [contracts_to entries dir_of] in row; now rewrite args in row. }
  assert (premise_list :
    premises K = j_side (s_signature (Sg d es)) :: sg_ok Ω (Sg d es) ++ ps).
  { destruct d; pose proof row as selected; cbn [contracts_to dir_of entries] in selected;
    rewrite args in selected; now injection selected as <-. }
  rewrite premise_list in core, IH.
  pose proof (derivable_side_holds Σ _ (Forall_inv core)) as placed.
  change (first_or_last (Sg d es)) in placed.
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  pose proof (Forall_inv_tail core) as actual. apply Forall_app in actual as [actual _].
  destruct (substitute_signature_contraction_inputs Σ Ω Γ Δ F f d es _ s ps
    checked shape typed entries_ok args actual (Forall_inv_tail IH))
    as (context & signature_ok & qs & new_args & typed_args).
  exact (checked_lift_contraction_image slices Σ Ω _ _ d es s ps qs K
    placed scope context row args new_args signature_ok typed_args).
Qed.

Lemma substitute_morphism_contraction_input (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_input_substitution Σ (eMor P s).
Proof.
  intros checked Ω Γ Δ F f K shape typed row core IH.
  pose proof (contraction_input_scoped Σ Ω _ _ checked row core)
    as [scope _].
  destruct P as [d es].
  destruct (subst_ok Ω s (sg_ctx es)) as [ps|] eqn:args.
  2: { cbn [contracts_to entries] in row. now rewrite args in row. }
  assert (premise_list : premises K = j_side (s_any (Sg d es)) :: sg_ok Ω (Sg d es) ++ ps).
  { pose proof row as selected. cbn [contracts_to entries] in selected.
    rewrite args in selected. now injection selected as <-. }
  rewrite premise_list in core, IH.
  pose proof (derivable_side_holds Σ _ (Forall_inv core)) as placed.
  change (any_signature (Sg d es)) in placed.
  pose proof (Forall_inv_tail core) as actual. apply Forall_app in actual as [actual _].
  destruct (substitute_signature_contraction_inputs Σ Ω Γ Δ F f d es AnySignature s ps
    checked shape typed (Logic.proj1 placed) args actual (Forall_inv_tail IH))
    as (context & signature_ok & qs & new_args & typed_args).
  exact (checked_morphism_contraction_image slices Σ Ω _ _ d es s ps qs K
    placed scope context row args new_args signature_ok typed_args).
Qed.

Local Lemma substitute_morphism_guard Σ Ω Γ Δ F f P E E' C :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  length E = sg_size P + sg_mor P ->
  E' = sub_ctx (up_sub (length F) f) E ->
  substitution_preserves_at Σ (j_natural (E ++ Ω) P C) ->
  let lifted := up_sub (length F) f in
  derivable Σ (j_natural (E' ++ (sub_ctx f F ++ Δ))
    (sub_sg lifted P) (sub_ty (up_sub (sg_size P + sg_mor P) lifted) C)).
Proof.
  intros shape typed width telescope_image IH lifted.
  pose proof (IH Γ Δ E F f ltac:(now rewrite shape) ltac:(rewrite width; lia) typed) as image.
  rewrite sub_ctx_app, <- app_assoc, <- telescope_image in image.
  rewrite length_app, width in image.
  unfold lifted.
  rewrite (sub_ty_ext C _ _ (up_sub_nested f (sg_size P + sg_mor P) (length F))).
  exact image.
Qed.

Lemma substitute_lift_contraction_action (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_row_substitution Σ (eLift P s).
Proof.
  intros checked Ω Γ Δ F f K C p shape typed row body IH motive _ point.
  unfold contraction_body in body. apply Forall_app in body as [prefix rest].
  destruct (substitute_lift_contraction_input slices Σ P s checked Ω Γ Δ F f K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_substituted_contraction_body Σ Ω Γ Δ F f (eLift P s) K K' C p shape typed row);
    try assumption.
  pose proof (Forall_inv (Forall_inv_tail rest)) as guard.
  rewrite (contraction_condition_at _ _ _ _ row) in guard.
  rewrite (contraction_condition_at _ _ _ _ image), sub_lift_tel.
  apply derivable_side_holds in guard.
  eapply derive; [apply r_side|constructor].
  now apply PlacesAmbientSyntax.of_maps_substitution.
Qed.

Lemma substitute_morphism_contraction_action (slices : aligned_slice_ambient_transport) Σ P s :
  definitions_ok Σ -> contraction_row_substitution Σ (eMor P s).
Proof.
  intros checked Ω Γ Δ F f K C p shape typed row body IH motive guard point.
  unfold contraction_body in body. apply Forall_app in body as [prefix _].
  destruct (substitute_morphism_contraction_input slices Σ P s checked Ω Γ Δ F f K shape typed row prefix IH)
    as (K' & image & telescope_image & point_image & core).
  exists K'. split; [exact image|]. split; [exact telescope_image|]. split; [exact point_image|].
  apply (assemble_substituted_contraction_body Σ Ω Γ Δ F f (eMor P s) K K' C p shape typed row);
    try assumption.
  rewrite (contraction_condition_at _ _ _ _ row) in guard.
  rewrite (contraction_condition_at _ _ _ _ image), sub_morphism_tel.
  cbn [tel_size].
  eapply (substitute_morphism_guard Σ Ω Γ Δ F f P); try eassumption.
  exact (contraction_telescope_length _ _ _ row).
Qed.

Theorem substitute_contraction_input_aligned (slices : aligned_slice_ambient_transport) Σ :
  definitions_ok Σ -> forall E, contraction_input_substitution Σ E.
Proof.
  intros checked E. destruct E.
  - apply local_contraction_input_substitution, equality_local_contraction_renaming.
  - now apply substitute_lift_contraction_input.
  - now apply substitute_morphism_contraction_input.
  - apply local_contraction_input_substitution, arrow_local_contraction_renaming.
  - apply local_contraction_input_substitution, residual_local_contraction_renaming.
Qed.

Theorem substitute_contraction_action_aligned (slices : aligned_slice_ambient_transport) Σ :
  definitions_ok Σ -> forall E, contraction_row_substitution Σ E.
Proof.
  intros checked E. destruct E.
  - apply local_contraction_row_substitution; [apply equality_local_contraction_renaming|discriminate].
  - now apply substitute_lift_contraction_action.
  - now apply substitute_morphism_contraction_action.
  - apply local_contraction_row_substitution; [apply arrow_local_contraction_renaming|discriminate].
  - apply local_contraction_row_substitution; [apply residual_local_contraction_renaming|discriminate].
Qed.
