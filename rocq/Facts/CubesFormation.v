(* Formation of cube diagrams and maps induced on their cores. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CommaObjectFormation
  ContractionReflexivityTyping CoreFormation CubeTowerFormation JudgmentPresentations
  FiniteSubstitution NaturalNumberFormation PlacesAmbientComma Presupposition ProductProjectionTyping
  RenamingSound ResidualFormation ScopeReflection SourceMap SourceSubstitution Substitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition cube_projection := maps [var 0] N_.

Local Definition cube_diagram_map X :=
  maps [gen (comma_ob_sg false 1 (gen Q_sg 0) (var 1) N_ (gen Q_sg 1) (var 0)) 0] (wk 2 X).

Lemma cubes_signature_shape X :
  cubes_sg X = Sg Last [field (cube_diagram_map X) [Some 2]; field cube_projection [Some 1]; carrier].
Proof. reflexivity. Qed.

Local Lemma cube_constants_scoped :
  scoped_tm 0 N_ /\ scoped_tm 0 (gen Q_sg 0) /\ scoped_tm 0 (gen Q_sg 1).
Proof.
  split; [|split]; apply check_tm_scope_sound; vm_compute; reflexivity.
Qed.

Lemma cube_constants_substitution f :
  sub f N_ = N_ /\ sub f (gen Q_sg 0) = gen Q_sg 0 /\ sub f (gen Q_sg 1) = gen Q_sg 1.
Proof.
  assert (closed : forall t, scoped_tm 0 t -> sub f t = t).
  { intros t scope. transitivity (sub var t).
    - apply (sub_tm_agree _ _ _ _ scope). intros i inside. lia.
    - now apply sub_tm_identity. }
  destruct cube_constants_scoped as (numbers & tower & projection).
  split; [|split]; now apply closed.
Qed.

Local Lemma cube_constants_weakening k :
  wk k N_ = N_ /\ wk k (gen Q_sg 0) = gen Q_sg 0 /\ wk k (gen Q_sg 1) = gen Q_sg 1.
Proof. rewrite !wk_as_sub. apply cube_constants_substitution. Qed.

Local Lemma cubes_context X :
  sg_ctx (entries (cubes_sg X)) = [cube_diagram_map X; cube_projection; star].
Proof. now rewrite cubes_signature_shape. Qed.

Local Lemma cubes_generator_list X :
  let P := cubes_sg X in gens P = [gen P 2; gen P 1; gen P 0].
Proof.
  assert (size : sg_size (cubes_sg X) = 3) by now rewrite cubes_signature_shape.
  cbn zeta. unfold gens. now rewrite size.
Qed.

Local Lemma cubes_signature_placed X : first_or_last (cubes_sg X).
Proof.
  rewrite cubes_signature_shape. apply ordinary_signature, placed_sg.
  - constructor.
    + constructor; [repeat constructor|].
      apply ok_field; try exact I.
      * constructor; [|constructor]. split; [exact (le_n 1)|]. exists (var 0). apply wk_zero.
      * apply (between_last LastOnly [] [] None [carrier] [] (var 0) []).
        -- reflexivity.
        -- constructor.
        -- apply from_X. exact (carrier_at_prefix [] []).
        -- constructor.
        -- apply cov_fixed, fixed_over. exists N_. reflexivity.
        -- exact I.
      * intros impossible. exfalso. apply impossible. reflexivity.
    + apply ok_field; try exact I.
      * split; reflexivity.
      * constructor; [|constructor]. split; [exact (le_n 2)|]. eexists. apply wk_zero.
      * apply (between_last LastOnly [] [] None [field cube_projection [Some 1]; carrier] []
          (gen (comma_ob_sg false 1 (gen Q_sg 0) (var 1) N_ (gen Q_sg 1) (var 0)) 0) []).
        -- reflexivity.
        -- constructor.
        -- apply from_XN.
           ++ exact (carrier_at_prefix [field cube_projection [Some 1]] []).
           ++ reflexivity.
           ++ apply fixed_over. exists (gen Q_sg 0). exact (Logic.proj1 (Logic.proj2 (cube_constants_weakening 2))).
           ++ apply fixed_over. exists N_. exact (Logic.proj1 (cube_constants_weakening 2)).
           ++ apply fixed_map_over. exists (gen Q_sg 1). exact (Logic.proj2 (Logic.proj2 (cube_constants_weakening 2))).
        -- constructor.
        -- apply cov_fixed, fixed_over. now exists X.
        -- destruct X; try exact I. intros place. exfalso. apply place.
           apply comp_index_outside. change (2 <= 2 + n). lia.
      * intros impossible. apply False_rect. apply impossible.
        destruct X; reflexivity.
  - repeat constructor.
  - change (proj_of [field cube_projection [Some 1]; carrier] (target_of (cube_diagram_map X)) = None /\
    el_of [field cube_projection [Some 1]; carrier] (target_of (cube_diagram_map X)) = None).
    destruct X; split; reflexivity.
Qed.

Theorem cubes_signature_formed Σ Γ X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  last_signature_over Σ Γ (entries (cubes_sg X)).
Proof.
  intros checked X_typed.
  constructor; [exact (cubes_signature_placed X)|].
  change (Forall (derivable Σ) [j_ctx (sg_ctx (entries (cubes_sg X)) ++ Γ)]).
  rewrite cubes_context.
  pose proof (term_context Σ Γ X star X_typed) as formed.
  assert (carrier_context : derivable Σ (j_ctx (star :: Γ))).
  { apply reflexivity_context_extend. eapply derive; [apply r_star|now constructor]. }
  assert (projection_context : derivable Σ (j_ctx (cube_projection :: star :: Γ))).
  { apply reflexivity_context_extend, maps_formation_iff. split; [exact carrier_context|]. split.
    - exact (N_typed Σ _ checked carrier_context).
    - constructor; [exact (variable_derivable Σ _ 0 star carrier_context eq_refl)|constructor]. }
  set (D := cube_projection :: star :: Γ).
  pose proof (cube_tower_object_typed Σ D checked projection_context) as tower.
  pose proof (cube_tower_projection_typed Σ D checked projection_context) as tower_map.
  pose proof (N_typed Σ D checked projection_context) as numbers.
  pose proof (variable_derivable Σ D 1 star projection_context eq_refl) as object.
  pose proof (variable_derivable Σ D 0 cube_projection projection_context eq_refl) as projection.
  change (derivable Σ (j_tm D (var 0) (maps [var 1] (wk 1 N_)))) in projection.
  rewrite (Logic.proj1 (cube_constants_weakening 1)) in projection.
  constructor; [|constructor]. apply reflexivity_context_extend, maps_formation_iff.
  split; [exact projection_context|]. split.
  - exact (weaken_typed_term_aligned Σ Γ [cube_projection; star] X star checked projection_context X_typed).
  - constructor; [|constructor].
    exact (comma_object_typed Σ D false 1 _ _ _ _ _ checked (le_n 1) tower object numbers tower_map projection).
Qed.

Local Lemma cube_diagram_map_instance X W j :
  (cube_diagram_map X)[^ [j; W]] =
  maps [gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0] X.
Proof.
  change (maps [gen (sub_sg (at_ [j; W])
    (comma_ob_sg false 1 (gen Q_sg 0) (var 1) N_ (gen Q_sg 1) (var 0))) 0]
    ((wk (length [j; W]) X)[! [j; W]]) =
    maps [gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0] X).
  rewrite comma_ob_sg_ambient_substitution, SourceSubstitution.subst_args_cancel_wk.
  destruct (cube_constants_substitution (at_ [j; W])) as (numbers & tower & projection).
  now rewrite numbers, tower, projection.
Qed.

Theorem cubes_generators_typed Σ Γ X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  let P := cubes_sg X in let W := gen P 0 in let j := gen P 1 in
  let QW := gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0 in
  derivable Σ (j_tm Γ W star) /\ derivable Σ (j_tm Γ j (maps [W] N_)) /\
  derivable Σ (j_tm Γ (gen P 2) (maps [QW] X)).
Proof.
  intros checked X_typed P W j QW.
  pose proof (cubes_signature_formed Σ Γ X checked X_typed) as signature.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as generators.
  change (derivable Σ (j_args Γ (gens (cubes_sg X)) (sg_ctx (entries (cubes_sg X))))) in generators.
  rewrite cubes_context, cubes_generator_list in generators.
  fold P W j in generators.
  apply arguments_ext_iff in generators as [generators diagram].
  apply arguments_ext_iff in generators as [generators projection].
  apply arguments_ext_iff in generators as [_ object].
  rewrite cube_diagram_map_instance in diagram.
  change (derivable Σ (j_tm Γ j (maps [W] (sub (at_ [W]) N_)))) in projection.
  rewrite (Logic.proj1 (cube_constants_substitution (at_ [W]))) in projection.
  exact (conj object (conj projection diagram)).
Qed.

Theorem Cube_typed Σ Γ X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ (Cube X) star).
Proof.
  intros checked X_typed. unfold Cube.
  apply core_typed; [exact checked|]. exact (Logic.proj1 (cubes_generators_typed Σ Γ X checked X_typed)).
Qed.

Local Lemma cubes_lift_row Σ Γ Y s :
  rule_tm Σ Γ (lft (cubes_sg Y) s 0) =
  Some ((j_side (s_signature (cubes_sg Y)) :: sg_ok Γ (cubes_sg Y)) ++
    [j_args Γ s [cube_diagram_map Y; cube_projection; star]],
    maps [nth 2 s (var 0)] (gen (cubes_sg Y) 0)).
Proof. rewrite cubes_signature_shape. destruct s as [|a [|b [|c s]]]; reflexivity. Qed.

Local Lemma cubes_lift_typed Σ Γ Y W j a :
  definitions_ok Σ -> derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ j (maps [W] N_)) ->
  derivable Σ (j_tm Γ a (maps [gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0] Y)) ->
  derivable Σ (j_tm Γ (lft (cubes_sg Y) [a; j; W] 0) (maps [W] (gen (cubes_sg Y) 0))).
Proof.
  intros checked Y_typed W_typed j_typed a_typed.
  pose proof (cubes_signature_formed Σ Γ Y checked Y_typed) as signature.
  apply signature_over_iff in signature.
  eapply derive; [apply r_tm, cubes_lift_row|].
  apply Forall_app. split; [exact signature|].
  constructor; [|constructor].
  apply arguments_ext_iff. split; [|now rewrite cube_diagram_map_instance].
  apply arguments_ext_iff. split; [|exact j_typed].
  apply arguments_ext_iff. split; [|exact W_typed].
  apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Theorem Cube_map_typed Σ Γ X Y f :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ (Cube_map X Y f) (maps [Cube X] (Cube Y))).
Proof.
  intros checked X_typed Y_typed f_typed.
  destruct (cubes_generators_typed Σ Γ X checked X_typed) as (W_typed & j_typed & diagram).
  pose proof (Logic.proj1 (cubes_generators_typed Σ Γ Y checked Y_typed)) as target.
  unfold Cube_map, Cube. cbn zeta.
  apply core_map_typed; try assumption.
  apply cubes_lift_typed; try assumption.
  apply thenm_typed; try assumption.
  pose proof (term_context Σ Γ X star X_typed) as formed.
  exact (comma_object_typed Σ Γ false 1 _ _ _ _ _ checked (le_n 1)
    (cube_tower_object_typed Σ Γ checked formed) W_typed (N_typed Σ Γ checked formed)
    (cube_tower_projection_typed Σ Γ checked formed) j_typed).
Qed.
