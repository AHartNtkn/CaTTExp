(* Naturality of a map from the first carrier of a last structure. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CoherenceSound ConeSubstitution ContractionReflexivityTyping
  EqualityTelescopeFormation JudgmentPresentations MorphismTelescopeFormation OrdinaryMorphismFormation PasteSubstitution PlacesAmbientSyntax Presupposition ProductProjectionTyping
  RecordedSignatureFormation RecordedSignatureSyntax RenamingSound ResidualFormation RuleWidths RunSound SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.
Local Abbreviation v := var.

Local Definition unit_template := unit_l (v 2) (v 1) (v 0).
Local Definition unit_domain := match unit_template with coh D _ _ => D | _ => [] end.
Local Definition unit_codomain := match unit_template with coh _ A _ => A | _ => star end.

Lemma left_unit_typed Σ Γ W U f :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ f (mapT W U)) ->
  derivable Σ (j_tm Γ (unit_l W U f) (eqm W U (thenm W W U (id_ob W) f) f)).
Proof.
  intros W_typed U_typed f_typed.
  change (derivable Σ (j_tm Γ (coh unit_domain unit_codomain [f; U; W]) (unit_codomain[^ [f; U; W]]))).
  assert (base : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Σ (j_ty unit_domain unit_codomain)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 18 [] _ base). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply (coherent_b_sound 10). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Definition first_structure P (s : list tm) := nth (sg_size P - 1) s (v 0).
Local Definition first_morphism P (h : list tm) := nth (sg_mor P - 1) h (v 0).
Local Definition natural_width P := sg_size P + sg_mor P.
Local Definition natural_map_type P σ U F :=
  let k := natural_width P in
  let W := wk k (first_structure P σ) in let Z := wk k U in
  eqm W Z
    (thenm W (v (k - 1)) Z (v (sg_mor P - 1)) (wk (sg_mor P) F))
    (wk k (F[! σ])).

Definition natural_last_map P σ τ h U F :=
  con (ordinary_motive (eMor P σ)) (natural_map_type P σ U F)
    (unit_l (first_structure P σ) U (F[! σ])) (h ++ τ).

Local Lemma lookup_after_prefix h τ i : at_ (h ++ τ) (length h + i) = at_ τ i.
Proof.
  unfold at_. rewrite app_nth2 by lia. rewrite length_app.
  replace (length h + i - length h) with i by lia.
  now replace (length h + i - (length h + length τ)) with (i - length τ) by lia.
Qed.

Local Lemma natural_map_instance P σ τ h U F :
  0 < sg_size P -> 0 < sg_mor P ->
  length τ = sg_size P -> length h = sg_mor P ->
  (natural_map_type P σ U F)[^ h ++ τ] =
    eqm (first_structure P σ) U
      (thenm (first_structure P σ) (first_structure P τ) U (first_morphism P h) (F[! τ])) (F[! σ]).
Proof.
  intros size_pos mor_pos widthτ widthh.
  set (k := natural_width P). set (args := h ++ τ).
  assert (width : length args = k) by (unfold args, k, natural_width; rewrite length_app, widthτ, widthh; lia).
  unfold natural_map_type. cbv zeta. fold k.
  rewrite subst_eqm, subst_thenm. fold args.
  rewrite <- width at 1 2 3 4 5 6.
  rewrite !SourceSubstitution.subst_args_cancel_wk.
  assert (object_index : k - 1 = length h + (sg_size P - 1)) by (unfold k, natural_width; lia).
  assert (first_object : at_ args (k - 1) = first_structure P τ).
  { unfold args. rewrite object_index, lookup_after_prefix.
    unfold first_structure, at_. replace (sg_size P - 1 - length τ) with 0 by lia. reflexivity. }
  assert (first_map : at_ args (sg_mor P - 1) = first_morphism P h).
  { unfold args, first_morphism, at_. rewrite app_nth1 by lia. apply nth_indep. lia. }
  assert (applied : sub (at_ args) (wk (sg_mor P) F) = F[! τ]).
  { rewrite substitute_weakened_morphism_term. apply SourceSubstitution.sub_agree. intro i.
    unfold args. rewrite <- widthh. apply lookup_after_prefix. }
  rewrite width.
  change (eqm (first_structure P σ) U
    (thenm (first_structure P σ) (at_ args (k - 1)) U (at_ args (sg_mor P - 1))
      ((wk (sg_mor P) F)[! args])) (F[! σ]) =
    eqm (first_structure P σ) U
      (thenm (first_structure P σ) (first_structure P τ) U (first_morphism P h) (F[! τ])) (F[! σ])).
  now rewrite first_object, first_map, applied.
Qed.

Local Lemma natural_last_map_rules_typed Σ Γ P σ U F :
  definitions_ok Σ ->
  0 < sg_size P -> 0 < sg_mor P ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  length σ = sg_size P ->
  first_morphism P (one_mor (dir_of P) (entries P) σ) = id_ob (first_structure P σ) ->
  derivable Σ (j_tm Γ (first_structure P σ) star) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ (F[! σ]) (mapT (first_structure P σ) U)) ->
  let Δ := morphism_frame P σ ++ Γ in let k := natural_width P in
  derivable Σ (j_tm Δ (v (k - 1)) star) ->
  derivable Σ (j_tm Δ (v (sg_mor P - 1)) (mapT (wk k (first_structure P σ)) (v (k - 1)))) ->
  derivable Σ (j_tm Δ (wk (sg_mor P) F) (mapT (v (k - 1)) (wk k U))) ->
  let C := natural_map_type P σ U F in
  let point := unit_l (first_structure P σ) U (F[! σ]) in
  derivable Σ (j_tm Γ (conb (ordinary_motive (eMor P σ)) C point)
    (eqT (C[^ morphism_point P σ]) (con (ordinary_motive (eMor P σ)) C point (morphism_point P σ)) point)) /\
  (forall args, derivable Σ (j_args Γ args (morphism_frame P σ)) ->
    derivable Σ (j_tm Γ (con (ordinary_motive (eMor P σ)) C point args) (C[^ args]))).
Proof.
  intros checked size_pos mor_pos contract widthσ point_first W_typed U_typed source Δ k
    target_carrier morphism_carrier target C center.
  pose proof (term_context _ _ _ _ target) as frame.
  set (es := morphism_frame P σ).
  assert (width : length es = k) by apply morphism_frame_width.
  pose proof (weaken_typed_term_aligned Σ Γ es _ _ checked frame W_typed) as W_frame.
  pose proof (weaken_typed_term_aligned Σ Γ es _ _ checked frame U_typed) as U_frame.
  pose proof (weaken_typed_term_aligned Σ Γ es _ _ checked frame source) as source_frame.
  rewrite width in W_frame, U_frame, source_frame.
  assert (map_formed : derivable Σ (j_ty Δ (mapT (wk k (first_structure P σ)) (wk k U)))).
  { apply maps_formation_iff. split; [exact frame|]. split; [exact U_frame|now constructor]. }
  assert (motive : derivable Σ (j_ty Δ (natural_map_type P σ U F))).
  { unfold natural_map_type. cbv zeta. fold k.
    apply equality_type_formation_at_last_gap; [exact map_formed| |exact source_frame].
    exact (thenm_typed _ _ _ _ _ _ _ W_frame target_carrier U_frame morphism_carrier target). }
  assert (guard : displayed_natural P (natural_map_type P σ U F) no_families).
  { apply displayed_maps; [exact I| |].
    - change (Forall (over_ctx (total entry_size (dummies (sg_mor P) ++ entries P))) [wk k (first_structure P σ)]).
      rewrite total_entry_size_app, morphism_dummies_width, Nat.add_comm.
      constructor; [now exists (first_structure P σ)|constructor].
    - change (cov (dummies (sg_mor P) ++ entries P) [] None (wk k U)).
      apply cov_fixed, fixed_over. rewrite app_nil_r, total_entry_size_app, morphism_dummies_width, Nat.add_comm.
      now exists U. }
  assert (point : derivable Σ (j_tm Γ (unit_l (first_structure P σ) U (F[! σ]))
    ((natural_map_type P σ U F)[^ morphism_point P σ]))).
  { unfold morphism_point. rewrite natural_map_instance, point_first by (try assumption; apply one_mor_length).
    now apply left_unit_typed. }
  exact (ordinary_morphism_contraction_rules Σ Γ P σ _ _ contract motive guard point).
Qed.

Theorem natural_last_map_typed Σ Γ P σ τ h U F :
  definitions_ok Σ ->
  0 < sg_size P -> 0 < sg_mor P ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  length σ = sg_size P -> length τ = sg_size P -> length h = sg_mor P ->
  first_morphism P (one_mor (dir_of P) (entries P) σ) = id_ob (first_structure P σ) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame P σ)) ->
  derivable Σ (j_tm Γ (first_structure P σ) star) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ (F[! σ]) (mapT (first_structure P σ) U)) ->
  let Δ := morphism_frame P σ ++ Γ in let k := natural_width P in
  derivable Σ (j_tm Δ (v (k - 1)) star) ->
  derivable Σ (j_tm Δ (v (sg_mor P - 1)) (mapT (wk k (first_structure P σ)) (v (k - 1)))) ->
  derivable Σ (j_tm Δ (wk (sg_mor P) F) (mapT (v (k - 1)) (wk k U))) ->
  derivable Σ (j_tm Γ (natural_last_map P σ τ h U F)
    (eqm (first_structure P σ) U
      (thenm (first_structure P σ) (first_structure P τ) U (first_morphism P h) (F[! τ])) (F[! σ]))).
Proof.
  intros checked size_pos mor_pos contract widthσ widthτ widthh point_first actual W_typed U_typed source Δ k
    target_carrier morphism_carrier target.
  destruct (natural_last_map_rules_typed Σ Γ P σ U F checked size_pos mor_pos contract widthσ point_first
    W_typed U_typed source target_carrier morphism_carrier target) as [_ apply_natural].
  rewrite <- (natural_map_instance P σ τ h U F size_pos mor_pos widthτ widthh). now apply apply_natural.
Qed.

Definition natural_last_map_identity P σ U F :=
  natural_last_map P σ σ (one_mor (dir_of P) (entries P) σ) U F.

Definition natural_last_map_identity_computation P σ U F :=
  conb (ordinary_motive (eMor P σ)) (natural_map_type P σ U F) (unit_l (first_structure P σ) U (F[! σ])).

Theorem natural_last_map_identity_computation_typed Σ Γ P σ U F :
  definitions_ok Σ ->
  0 < sg_size P -> 0 < sg_mor P ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  length σ = sg_size P ->
  first_morphism P (one_mor (dir_of P) (entries P) σ) = id_ob (first_structure P σ) ->
  derivable Σ (j_tm Γ (first_structure P σ) star) ->
  derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ (F[! σ]) (mapT (first_structure P σ) U)) ->
  let Δ := morphism_frame P σ ++ Γ in let k := natural_width P in
  derivable Σ (j_tm Δ (v (k - 1)) star) ->
  derivable Σ (j_tm Δ (v (sg_mor P - 1)) (mapT (wk k (first_structure P σ)) (v (k - 1)))) ->
  derivable Σ (j_tm Δ (wk (sg_mor P) F) (mapT (v (k - 1)) (wk k U))) ->
  let W := first_structure P σ in let f := F[! σ] in
  derivable Σ (j_tm Γ (natural_last_map_identity_computation P σ U F)
    (eqq W U (thenm W W U (id_ob W) f) f (natural_last_map_identity P σ U F) (unit_l W U f))).
Proof.
  intros checked size_pos mor_pos contract widthσ point_first W_typed U_typed source Δ k
    target_carrier morphism_carrier target W f.
  destruct (natural_last_map_rules_typed Σ Γ P σ U F checked size_pos mor_pos contract widthσ point_first
    W_typed U_typed source target_carrier morphism_carrier target) as (beta & _).
  cbv zeta in beta.
  change (derivable Σ (j_tm Γ (natural_last_map_identity_computation P σ U F)
    (eqT ((natural_map_type P σ U F)[^ morphism_point P σ])
      (natural_last_map_identity P σ U F) (unit_l W U f)))) in beta.
  unfold morphism_point in beta.
  rewrite natural_map_instance, point_first in beta by (try assumption; apply one_mor_length).
  exact beta.
Qed.

Theorem last_operation_lift_morphism Σ Γ es σ :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  let P := Sg Last es in let frame := morphism_frame P σ in
  telescope_contracts Σ Γ (eMor P σ) frame (morphism_point P σ) /\
  derivable Σ (j_ctx (frame ++ Γ)) /\
  derivable Σ (j_args Γ (lifts P σ (sg_mor P) ++ gens P) frame).
Proof.
  intros checked fragment signature source P frame.
  pose proof (generated_structure_typed Σ Γ Last es signature) as target.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last es) signature) as premises.
  assert (formed : derivable Σ (j_ctx (sg_ctx es ++ Γ))) by exact (Forall_inv (Forall_inv_tail premises)).
  destruct (operation_morphism_contraction_formation Σ Γ Last es σ checked fragment formed source)
    as (contract & frame_typed & _).
  split; [exact contract|]. split; [exact frame_typed|].
  destruct (operation_signature_scopes Σ Γ Last es checked fragment formed) as (placed & scope & display).
  apply morphism_frame_arguments; try assumption.
  pose proof (operation_lift_prefix_typed Σ Γ Last es σ checked fragment signature source (sg_mor P) (Nat.le_refl _)) as lift.
  exact lift.
Qed.
