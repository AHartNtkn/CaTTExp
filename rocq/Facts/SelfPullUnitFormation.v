(* Typing the two unit witnesses of the identity pullback. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivity
  ContractionReflexivityTyping EqualityTelescopeFormation JudgmentPresentations
  LiftRenaming Presupposition ProductProjectionTyping PullbackFormation PullbackMorphismFormation
  RenamingSound ResidualFormation RunSound SelfPullFormation SourceSubstitution SubstitutionJudgment
  TermFormation TypedRenaming.
Import ListNotations.

Local Lemma instantiate_self_unit_motive B t h :
  length h = 4 ->
  (eqT (wk_ty 4 (mapT B B)) (wk 4 t) (var 3))[^ h] = eqm B B t (nth 3 h (var 0)).
Proof.
  destruct h as [|h3 [|h2 [|h1 [|h0 [|extra tail]]]]]; intro width; try discriminate.
  rewrite subst_eqT.
  change (eqm ((wk (length [h3; h2; h1; h0]) B)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) B)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) t)[! [h3; h2; h1; h0]]) h0 = eqm B B t h0).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem self_unit_typed Σ Γ E X p h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let υ := gens P in
  let T := mor_ctx P υ υ (one_mor Last (entries P) υ) in
  derivable Σ (j_args Γ h T) ->
  derivable Σ (j_tm Γ (self_unit E X p h) (eqm B B (lft P υ 0) (nth 3 h (var 0)))).
Proof.
  intros registry total base projection P B υ T h_typed.
  pose proof (object_identity_typed _ _ _ base) as one.
  assert (signature : last_signature_over Σ Γ (entries P)) by (unfold P; now apply pull_signature_formed).
  destruct (pullback_identity_morphism _ _ _ _ _ _ _ registry signature) as [frame _].
  change (derivable Σ (j_ctx (T ++ Γ))) in frame.
  assert (frame_size : length T = 4) by reflexivity.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as actual.
  change (derivable Σ (j_args Γ υ (sg_ctx (entries P)))) in actual.
  apply signature_over_iff in signature.
  set (t := lft P υ 0).
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (t_typed : derivable Σ (j_tm Γ t (mapT B B))).
  { eapply derive; [apply r_tm; reflexivity|].
    change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ [j_args Γ υ (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|now constructor]. }
  assert (map_type : derivable Σ (j_ty Γ (mapT B B))).
  { apply maps_formation_iff. split; [exact (term_context Σ Γ B star B_typed)|].
    split; [exact B_typed|now constructor]. }
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame B_typed) as shifted_B.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame t_typed) as shifted_t.
  rewrite frame_size in shifted_B, shifted_t.
  set (C := eqT (wk_ty 4 (mapT B B)) (wk 4 t) (var 3)).
  assert (C_formed : derivable Σ (j_ty (T ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap; [|exact shifted_t|].
    - apply maps_formation_iff. split; [exact frame|]. split; [exact shifted_B|now constructor].
    - apply variable_derivable; [exact frame|].
      replace (mapT B B) with (mapT (wk 0 B) (wk 0 B)) by now rewrite !wk_zero.
      reflexivity. }
  assert (point_typed : derivable Σ (j_tm Γ (reflT (mapT B B) t) (C[^ lifts P υ 4]))).
  { unfold C. rewrite instantiate_self_unit_motive by reflexivity.
    change (derivable Σ (j_tm Γ (refl_at 1 (mapT B B) t) (eqm B B t t))).
    apply (refl_at_typed Σ Γ 1 (mapT B B) t t).
    exact (equality_type_formation_at_last_gap Σ Γ (mapT B B) t t map_type t_typed t_typed). }
  pose proof (arguments_length _ _ _ _ h_typed) as width. rewrite frame_size in width.
  rewrite <- (instantiate_self_unit_motive B t h width).
  change (derivable Σ (j_tm Γ (con (ordinary_motive (eLift P υ)) C (reflT (mapT B B) t) h) (C[^ h]))).
  apply arguments_premises_iff in actual as (ps & computed & checked).
  eapply derive.
  - apply r_tm. cbn [rule_tm motive_tel contracts_to].
    change (subst_ok Γ υ (sg_ctx (entries P)) = Some ps) in computed.
    rewrite computed. reflexivity.
  - apply Forall_app. split.
    + change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ ps)).
      now apply Forall_app.
    + change (Forall (derivable Σ) [j_ty (T ++ Γ) C; j_side (s_maps C);
        j_tm Γ (reflT (mapT B B) t) (C[^ lifts P υ 4]); j_args Γ h T]).
      constructor; [exact C_formed|].
      constructor; [eapply derive; [apply r_side; exact I|constructor]|now repeat constructor].
Qed.

Local Definition unit_glue_domain : list ty := tel_ctx
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   eqm (var 0) (var 1) (var 3) (var 2); eqm (var 0) (var 1) (var 3) (var 4)].
Local Definition unit_glue_codomain := eqm (var 6) (var 5) (var 4) (var 2).

Local Lemma unit_glue_template_formed Σ : derivable Σ (j_ty unit_glue_domain unit_glue_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 24 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma unit_glue_typed Σ Γ W Z k t d e f :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ k (mapT W Z)) -> derivable Σ (j_tm Γ t (mapT W Z)) ->
  derivable Σ (j_tm Γ d (mapT W Z)) -> derivable Σ (j_tm Γ e (eqm W Z t k)) ->
  derivable Σ (j_tm Γ f (eqm W Z t d)) ->
  derivable Σ (j_tm Γ (glue (mH W Z) [k; t; d] [(1, 0, e); (1, 2, f)] 0 2) (eqm W Z k d)).
Proof.
  intros W_typed Z_typed k_typed t_typed d_typed e_typed f_typed.
  change (derivable Σ (j_tm Γ (coh unit_glue_domain unit_glue_codomain [f; e; d; t; k; Z; W])
    (unit_glue_codomain[^ [f; e; d; t; k; Z; W]]))).
  apply reflexivity_apply_coherence.
  - apply unit_glue_template_formed.
  - apply (coherent_b_sound 9). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + eapply type_context. exact (unit_glue_template_formed Σ).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Theorem self_pull_right_unit_typed_from_morphism Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let υ := gens P in
  let T := mor_ctx P υ υ (one_mor Last (entries P) υ) in
  let k := thenm B E B (gen P 1) (self_m E X p) in
  derivable Σ (j_args Γ [self_i E X p; self_x E X p; self_e E X p; k] T) ->
  derivable Σ (j_tm Γ (self_pull_right_unit E X p) (eqm B B k (id_ob B))).
Proof.
  intros registry total base projection P B υ T k morphism.
  pose proof (object_identity_typed _ _ _ base) as one.
  assert (signature : last_signature_over Σ Γ (entries P)) by (unfold P; now apply pull_signature_formed).
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  destruct (pullback_identity_morphism _ _ _ _ _ _ _ registry signature) as [_ identity].
  change (derivable Σ (j_args Γ (cone_ones (entries P) υ) T)) in identity.
  set (h := [self_i E X p; self_x E X p; self_e E X p; k]).
  pose proof (self_unit_typed _ _ _ _ _ h registry total base projection morphism) as left.
  pose proof (self_unit_typed _ _ _ _ _ _ registry total base projection identity) as right.
  change (derivable Σ (j_tm Γ (self_unit E X p h) (eqm B B (lft P υ 0) k))) in left.
  change (derivable Σ (j_tm Γ (self_unit E X p (cone_ones (entries P) υ))
    (eqm B B (lft P υ 0) (id_ob B)))) in right.
  assert (comparison : derivable Σ (j_ty Γ (eqm B B (lft P υ 0) k))).
  { apply term_derivation_iff in left as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ registry row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ comparison) as [t_typed k_typed].
  change (derivable Σ (j_tm Γ (glue (mH B B) [k; lft P υ 0; id_ob B]
    [(1, 0, self_unit E X p h); (1, 2, self_unit E X p (cone_ones (entries P) υ))] 0 2)
    (eqm B B k (id_ob B)))).
  apply unit_glue_typed; try assumption. now apply object_identity_typed.
Qed.
