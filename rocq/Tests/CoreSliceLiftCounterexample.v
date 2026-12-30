(* Result-type formation for the Core lift with a relative nested source. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import BasedSignatureFormation CheckedSignaturePrefixes
  CompleteSubstitution CoreFormation EqualityTelescopeFormation JudgmentPresentations
  LiftCarrierFormation LiftRenaming MorphismTelescopeFormation NaturalityPremises NullaryProductFormation
  OperationFramePlugs OperationFreeTyping OrdinaryFieldFormation OrdinaryMorphismFormation
  PlacesAmbientSyntax PlacesSound Presupposition ProductProjectionTyping RecordedSourceActions
  RenamingInduction RenamingSound RenamingSyntax ResidualFormation RunSound SignatureContextSubstitution
  SignatureFamilyPremises SignatureProjectionTyping SimultaneousWhiskArguments SourceSubstitution
  StructureSourceScope Substitution SubstitutionInduction SubstitutionJudgment TermFormation
  TypedRenaming TypingScope.
Import ListNotations.

(* Both signatures are over Core(⊤). The inner field reads the outer
   carrier through its displayed projection, and the outer field uses
   the total object of the inner structure as a recorded source. *)
Local Definition core_base := core top.
Local Definition projected_carrier := [proj (wk 1 core_base); carrier].
Local Definition inner_tail := projected_carrier ++ el Cocart After :: projected_carrier.
Local Definition inner_width := total entry_size inner_tail.
Local Definition outer_carrier := var (inner_width + 1).
Local Definition inner_field := field (maps [outer_carrier] (var 1)) [None].
Local Definition inner_projection_comparison := over (wk 1 (var inner_width)).
Local Definition inner := Sg First (inner_projection_comparison :: inner_field :: inner_tail).
Local Definition nested_source := gen inner 0.
Local Definition nested_projection := gen inner 1.
Local Definition outer_field := field (maps [nested_source] (var 1)) [Some 2].
Local Definition outer_projection_comparison := over (wk 1 nested_projection).
Local Definition outer := Sg First (outer_projection_comparison :: outer_field :: projected_carrier).

(* Type the El context over a variable base, then instantiate the base. *)
Local Lemma checked_registry : definitions_ok [].
Proof. constructor. Qed.

Local Lemma empty_formed : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma core_base_typed Γ : derivable [] (j_ctx Γ) ->
  derivable [] (j_tm Γ core_base star).
Proof. intros formed. apply (core_typed [] checked_registry), top_typed, formed. Qed.

Local Lemma prefix_context_formed Γ :
  derivable [] (j_ctx Γ) -> derivable [] (j_ctx (sg_ctx projected_carrier ++ Γ)).
Proof.
  intro formed.
  assert (object_ctx : derivable [] (j_ctx (star :: Γ)))
    by (eapply derive; [apply r_ext|]; constructor; [eapply derive; [apply r_star|now constructor]|constructor]).
  change (derivable [] (j_ctx (maps [var 0] (wk 1 core_base) :: star :: Γ))).
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  eapply derive; [apply r_maps|].
  constructor; [exact object_ctx|]. constructor.
  - unfold core_base. rewrite wk_as_sub, core_ambient_substitution.
    change (derivable [] (j_tm (star :: Γ) (core top) star)). now apply core_base_typed.
  - constructor; [exact (variable_derivable [] (star :: Γ) 0 star object_ctx eq_refl)|constructor].
Qed.

Local Definition generic_el_context :=
  sg_ctx [el Cocart After; proj (var 1); carrier].

Local Lemma generic_el_context_formed :
  derivable [] (j_ctx (generic_el_context ++ [star])).
Proof.
  apply (run_at_sound [] 20 96 []); [exact empty_formed|].
  vm_compute. reflexivity.
Qed.

Local Lemma generic_el_context_instance B :
  sub_ctx (at_ [B]) generic_el_context =
  sg_ctx [el Cocart After; proj (wk 1 B); carrier].
Proof.
  unfold generic_el_context. symmetry.
  change (sg_ctx (entries (sub_sg (at_ [B]) (Sg First [el Cocart After; proj (var 1); carrier]))) =
    sub_ctx (at_ [B]) (sg_ctx [el Cocart After; proj (var 1); carrier])).
  apply signature_context_substitution_from_parts.
  intros [|x [|y [|z before]]] e tail cut; cbn [app] in cut;
    inversion cut; subst; clear cut.
  - apply el_parts_substitution. cbn [total entry_size]. lia.
  - apply projection_parts_substitution. cbn [total entry_size]. lia.
  - apply carrier_parts_substitution.
  - destruct before; discriminate.
Qed.

Local Lemma inner_el_context_formed :
  derivable [] (j_ctx (sg_ctx (el Cocart After :: projected_carrier) ++ sg_ctx projected_carrier)).
Proof.
  pose proof (prefix_context_formed [] empty_formed) as outer_context.
  rewrite app_nil_r in outer_context.
  assert (base_formed : derivable [] (j_ctx [star])).
  { eapply derive; [apply r_ext|]. constructor; [|constructor].
    eapply derive; [apply r_star|]. constructor; [exact empty_formed|constructor]. }
  assert (instance : derivable [] (j_sub (sg_ctx projected_carrier) [core_base] [star])).
  { apply substitution_iff. split; [exact base_formed|].
    apply arguments_ext_iff. split.
    - now apply arguments_empty_iff.
    - now apply core_base_typed. }
  pose proof (derivable_substitution_aligned [] checked_registry _ generic_el_context_formed
    [star] _ generic_el_context _ eq_refl (complete_substitution_action [] _ _ _ instance))
    as result.
  change (derivable [] (j_ctx (sub_ctx (at_ [core_base]) generic_el_context ++ sg_ctx projected_carrier))) in result.
  exact (eq_ind _ (fun D => derivable [] (j_ctx (D ++ sg_ctx projected_carrier))) result _
    (generic_el_context_instance core_base)).
Qed.

(* Form the operation and projection comparison in each signature.
   The generators of the outer signature supply the lift point. *)
Local Lemma core_base_weaken n : wk n core_base = core_base.
Proof.
  unfold core_base. rewrite wk_as_sub, core_ambient_substitution. reflexivity.
Qed.

Local Lemma core_base_weaken_twice a b : wk a (wk b core_base) = core_base.
Proof.
  exact (eq_trans (f_equal (wk a) (core_base_weaken b)) (core_base_weaken a)).
Qed.

Local Lemma typed_core_projection Γ p X a b :
  derivable [] (j_tm Γ p (maps [X] (wk a (wk b core_base)))) ->
  derivable [] (j_tm Γ p (maps [X] core_base)).
Proof.
  intro typed. exact (eq_ind (wk a (wk b core_base))
    (fun B => derivable [] (j_tm Γ p (maps [X] B))) typed
    core_base (core_base_weaken_twice a b)).
Qed.

Local Lemma projection_equality_formed Γ X Y d p q :
  derivable [] (j_tm Γ X star) ->
  derivable [] (j_tm Γ Y star) ->
  derivable [] (j_tm Γ d (maps [X] Y)) ->
  derivable [] (j_tm Γ p (maps [Y] core_base)) ->
  derivable [] (j_tm Γ q (maps [X] core_base)) ->
  derivable [] (j_ty Γ
    (eqm X core_base (term (postc (map_cel [X] Y d) core_base p)) q)).
Proof.
  intros X_typed Y_typed d_typed p_typed q_typed.
  pose proof (term_context _ _ _ _ X_typed) as formed.
  pose proof (core_base_typed Γ formed) as base_typed.
  apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. repeat split; try assumption.
    now constructor.
  - change (derivable [] (j_tm Γ (thenm X Y core_base d p) (maps [X] core_base))).
    now apply thenm_typed.
  - exact q_typed.
Qed.

Local Lemma inner_tail_formed :
  derivable [] (j_ctx (sg_ctx inner_tail ++ sg_ctx projected_carrier)).
Proof.
  change (derivable [] (j_ctx
    (sg_ctx projected_carrier ++
      (sg_ctx (el Cocart After :: projected_carrier) ++ sg_ctx projected_carrier)))).
  apply prefix_context_formed. exact inner_el_context_formed.
Qed.

Local Lemma inner_field_context :
  derivable [] (j_ctx (sg_ctx (inner_field :: inner_tail) ++ sg_ctx projected_carrier)).
Proof.
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  apply maps_formation_iff. split; [exact inner_tail_formed|]. split.
  - exact (variable_derivable [] _ 1 star inner_tail_formed eq_refl).
  - constructor; [|constructor].
    exact (variable_derivable [] _ (inner_width + 1) star inner_tail_formed eq_refl).
Qed.

Local Lemma inner_context_formed :
  derivable [] (j_ctx (sg_ctx (entries inner) ++ sg_ctx projected_carrier)).
Proof.
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  change (derivable [] (j_ty (sg_ctx (inner_field :: inner_tail) ++ sg_ctx projected_carrier)
    (eqm (var (inner_width + 2)) (wk 2 (wk 1 core_base))
      (term (postc (map_cel [var (inner_width + 2)] (var 2) (var 0)) (wk 2 (wk 1 core_base)) (var 1)))
      (var (inner_width + 1))))).
  refine (eq_ind_r
    (fun B => derivable [] (j_ty _ (eqm _
      B (term (postc (map_cel [_] _ (var 0)) B (var 1))) _))) _
    (core_base_weaken_twice 2 1)).
  apply projection_equality_formed.
  - exact (variable_derivable [] _ (inner_width + 2) star inner_field_context eq_refl).
  - exact (variable_derivable [] _ 2 star inner_field_context eq_refl).
  - exact (variable_derivable [] _ 0 (maps [outer_carrier] (var 1)) inner_field_context eq_refl).
  - pose proof (variable_derivable [] _ 1 (maps [var 0] (wk 1 core_base)) inner_field_context eq_refl) as p.
    change (derivable [] (j_tm (sg_ctx (inner_field :: inner_tail) ++ sg_ctx projected_carrier) (var 1) (maps [var 2] (wk 2 (wk 1 core_base))))) in p.
    exact (typed_core_projection _ _ _ 2 1 p).
  - pose proof (variable_derivable [] _ (inner_width + 1)
      (maps [var 0] (wk 1 core_base)) inner_field_context eq_refl) as q.
    change (derivable [] (j_tm (sg_ctx (inner_field :: inner_tail) ++ sg_ctx projected_carrier) (var (inner_width + 1))
      (maps [var (inner_width + 2)] (wk (inner_width + 2) (wk 1 core_base))))) in q.
    exact (typed_core_projection _ _ _ (inner_width + 2) 1 q).
Qed.

Local Lemma inner_placement : first_or_last inner.
Proof.
  apply (derivable_side_holds [] (s_signature inner)).
  apply (run_at_sound [] 20 1 []); [exact empty_formed|].
  vm_compute. reflexivity.
Qed.

Local Lemma inner_checked :
  signature_over [] (sg_ctx projected_carrier) First (entries inner).
Proof.
  constructor.
  - exact inner_placement.
  - change (Forall (derivable []) [j_ctx (sg_ctx (entries inner) ++ sg_ctx projected_carrier)]).
    now constructor; [apply inner_context_formed|constructor].
Qed.

Local Lemma nested_source_typed :
  derivable [] (j_tm (sg_ctx projected_carrier) nested_source star).
Proof.
  eapply derive; [apply r_tm; reflexivity|].
  exact (Logic.proj1 (signature_over_iff [] _ First _) inner_checked).
Qed.

Local Lemma nested_projection_typed :
  derivable [] (j_tm (sg_ctx projected_carrier) nested_projection (maps [nested_source] core_base)).
Proof.
  set (f := at_ [nested_source]).
  assert (same : sub f (wk 1 core_base) = core_base).
  { refine (eq_trans (f_equal (sub f) (core_base_weaken 1)) _).
    unfold core_base. rewrite core_ambient_substitution. reflexivity. }
  refine (eq_ind _ (fun B =>
    derivable [] (j_tm (sg_ctx projected_carrier) nested_projection (maps [nested_source] B)))
    _ _ same).
  eapply derive; [apply r_tm; reflexivity|].
  exact (Logic.proj1 (signature_over_iff [] _ First _) inner_checked).
Qed.

Local Lemma outer_field_context :
  derivable [] (j_ctx (maps [nested_source] (var 1) :: sg_ctx projected_carrier)).
Proof.
  pose proof (prefix_context_formed [] empty_formed) as formed.
  rewrite app_nil_r in formed.
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  eapply derive; [apply r_maps|].
  constructor; [exact formed|]. constructor.
  - exact (variable_derivable [] _ 1 star formed eq_refl).
  - now constructor; [apply nested_source_typed|constructor].
Qed.

Local Lemma outer_placement : first_or_last outer.
Proof.
  apply (derivable_side_holds [] (s_signature outer)).
  apply (run_at_sound [] 20 1 []); [exact empty_formed|].
  vm_compute. reflexivity.
Qed.

Local Lemma outer_formed :
  derivable [] (j_ctx (sg_ctx (entries outer))).
Proof.
  eapply derive; [apply r_ext|]. constructor; [|constructor].
  set (A := maps [nested_source] (var 1)).
  set (Γ := A :: sg_ctx projected_carrier).
  change (derivable [] (j_ty Γ
    (eqm (wk 1 nested_source) (wk 2 (wk 1 core_base))
      (term (postc (map_cel [wk 1 nested_source] (var 2) (var 0)) (wk 2 (wk 1 core_base)) (var 1)))
      (wk 1 nested_projection)))).
  refine (eq_ind_r
    (fun B => derivable [] (j_ty _ (eqm _
      B (term (postc (map_cel [_] _ (var 0)) B (var 1))) _))) _
    (core_base_weaken_twice 2 1)).
  apply projection_equality_formed.
  - exact (weaken_typed_term_aligned [] _ [A] _ _ checked_registry outer_field_context nested_source_typed).
  - exact (variable_derivable [] _ 2 star outer_field_context eq_refl).
  - exact (variable_derivable [] _ 0 A outer_field_context eq_refl).
  - pose proof (variable_derivable [] _ 1 (maps [var 0] (wk 1 core_base)) outer_field_context eq_refl) as p.
    change (derivable [] (j_tm Γ (var 1) (maps [var 2] (wk 2 (wk 1 core_base))))) in p.
    exact (typed_core_projection _ _ _ 2 1 p).
  - pose proof (weaken_typed_term_aligned [] _ [A] _ _ checked_registry outer_field_context nested_projection_typed) as q.
    change (derivable [] (j_tm Γ (wk 1 nested_projection) (maps [wk 1 nested_source] (wk 1 core_base)))) in q.
    exact (eq_ind (wk 1 core_base)
      (fun B => derivable [] (j_tm Γ (wk 1 nested_projection) (maps [wk 1 nested_source] B)))
      q core_base (core_base_weaken 1)).
Qed.

Local Lemma outer_checked : signature_over [] [] First (entries outer).
Proof.
  constructor; [exact outer_placement|].
  cbn [sg_ok entries]. constructor; [rewrite app_nil_r; exact outer_formed|constructor].
Qed.

Local Lemma outer_lift_component i :
  i < sg_mor outer ->
  derivable [] (j_tm [] (lft outer (gens outer) i) (lift_result_type outer (gens outer) i)).
Proof.
  intro inside. eapply derive.
  - apply r_tm. rewrite LiftRenaming.lift_row.
    rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside). reflexivity.
  - change (Forall (derivable [])
      ((j_side (s_signature outer) :: sg_ok [] outer) ++
        [j_args [] (gens outer) (sg_ctx (entries outer))])).
    apply Forall_app. split.
    + exact (Logic.proj1 (signature_over_iff [] [] First _) outer_checked).
    + constructor; [exact (generated_structure_typed [] [] First _ outer_checked)|constructor].
Qed.

Local Lemma outer_lift_derivable :
  derivable [] (j_tm [] (lft outer (gens outer) 2) (lift_result_type outer (gens outer) 2)).
Proof. apply outer_lift_component. change (2 < 4). lia. Qed.

Local Definition recorded_prefix := Sg First projected_carrier.
Local Definition source_motive_target := wk (sg_mor recorded_prefix) nested_source.

(* The nested signature supplies its own base for the ordinary motive. *)
Example nested_source_covariant_at_motive :
  cov_b 20 (dummies (sg_mor recorded_prefix) ++ entries recorded_prefix)
    [] None source_motive_target = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma recorded_prefix_available Γ :
  derivable [] (j_ctx Γ) ->
  any_signature recorded_prefix /\ Forall (derivable []) (sg_ok Γ recorded_prefix).
Proof.
  intro formed. split.
  - apply (derivable_side_holds [] (s_any recorded_prefix)).
    apply (run_at_sound [] 20 1 []); [exact empty_formed|vm_compute; reflexivity].
  - change (Forall (derivable []) [j_ctx (sg_ctx projected_carrier ++ Γ)]).
    constructor; [now apply prefix_context_formed|constructor].
Qed.

Local Lemma recorded_prefix_based : Forall based_carrier_entry projected_carrier.
Proof. repeat constructor. Qed.

Local Lemma recorded_prefix_frame Γ σ :
  derivable [] (j_ctx Γ) ->
  derivable [] (j_args Γ σ (sg_ctx projected_carrier)) ->
  derivable [] (j_ctx (morphism_frame recorded_prefix σ ++ Γ)).
Proof.
  intros formed typed.
  destruct (recorded_prefix_available Γ formed) as [placement premises].
  exact (based_carrier_suffix_frames [] Γ First projected_carrier checked_registry
    recorded_prefix_based placement premises [] projected_carrier σ eq_refl typed).
Qed.

Local Lemma full_record_selects_nested_source σ τ h ones :
  source_map self_pull First projected_carrier σ τ h ones (of_ty nested_source (Some 2)) =
  Some (object_source_map First projected_carrier σ τ h nested_source).
Proof.
  change (Some (object_source_map First projected_carrier σ τ h (unwk 0 nested_source)) =
    Some (object_source_map First projected_carrier σ τ h nested_source)).
  rewrite <- (wk_zero nested_source) at 1. now rewrite unwk_wk.
Qed.

Local Lemma recorded_nested_source_plug Γ σ τ h ones :
  derivable [] (j_ctx Γ) ->
  derivable [] (j_tm (sg_ctx projected_carrier ++ Γ) nested_source star) ->
  derivable [] (j_args Γ σ (sg_ctx projected_carrier)) ->
  derivable [] (j_args Γ τ (sg_ctx projected_carrier)) ->
  derivable [] (j_args Γ h (mor_ctx recorded_prefix σ τ (one_mor First projected_carrier σ))) ->
  typed_input_plugs [] Γ [sub (at_ τ) nested_source]
    [source_map self_pull First projected_carrier σ τ h ones (of_ty nested_source (Some 2))].
Proof.
  intros formed nested src tgt mor.
  destruct (recorded_prefix_available Γ formed) as [placement premises].
  pose proof (ordinary_morphism_contraction [] Γ recorded_prefix σ placement premises src) as contract.
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes [] Γ First projected_carrier checked_registry placement premises)
    as [scope context].
  pose proof (morphism_frame_arguments_at_placement [] Γ First projected_carrier σ τ h
    placed scope context src tgt mor) as args.
  pose proof (recorded_prefix_frame Γ σ formed src) as frame.
  pose proof (covariant_places_sound _ _ _ _ _ nested_source_covariant_at_motive) as covariance.
  destruct (object_naturality_source_typed [] Γ First projected_carrier σ τ h nested_source
    checked_registry eq_refl covariance nested src tgt contract frame args) as [input typed].
  rewrite full_record_selects_nested_source.
  destruct (object_source_map First projected_carrier σ τ h nested_source) as [Ws f].
  cbn [fst snd] in input, typed. subst Ws.
  apply typed_plugs_insert; [|exact typed|constructor].
  constructor; [|constructor].
  exact (substitute_relative_term [] Γ (sg_ctx projected_carrier) σ nested_source star checked_registry src nested).
Qed.

Local Definition lift_structure := gens outer.
Local Definition cut_structure := [gen outer 1; gen outer 0].
Local Definition cut_operation := gen outer 2.
Local Definition cut_lift := lifts outer lift_structure 2.
Local Definition cut_ones := one_mor First projected_carrier cut_structure.
Local Definition cut_frame := morphism_frame recorded_prefix cut_structure.

Local Lemma cut_field_args :
  derivable [] (j_args [] (cut_operation :: cut_structure) (sg_ctx (outer_field :: projected_carrier))).
Proof.
  pose proof (generated_structure_typed [] [] First _ outer_checked) as generated.
  change (derivable [] (j_args [] (gen outer 3 :: cut_operation :: cut_structure)
    (part_ty (outer_field :: projected_carrier) outer_projection_comparison 0 ::
     sg_ctx (outer_field :: projected_carrier)))) in generated.
  now apply arguments_ext_iff in generated as [generated _].
Qed.

Local Lemma cut_args : derivable [] (j_args [] cut_structure (sg_ctx projected_carrier)).
Proof.
  pose proof cut_field_args as cut. apply arguments_ext_iff in cut as [cut _]. exact cut.
Qed.

Local Lemma cut_component_instance k h :
  k < 2 -> length h = k ->
  (mor_ty First (entries (wk_sg k recorded_prefix)) k (map (wk k) cut_structure)
    (map (wk k) cut_structure) (vs 0 k) (map (wk k) cut_ones))[^ h] =
  mor_ty First projected_carrier k cut_structure cut_structure h cut_ones.
Proof.
  intros index width.
  destruct (recorded_prefix_available [] empty_formed) as [placement premises].
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes [] [] First projected_carrier
    checked_registry placement premises) as [scope context].
  exact (instantiate_indexed_morphism_type_at_placement 0 First projected_carrier k
    cut_structure cut_structure h cut_ones placed scope context index eq_refl eq_refl width eq_refl).
Qed.

Local Lemma cut_morphism :
  derivable [] (j_args [] cut_lift (mor_ctx recorded_prefix cut_structure cut_structure cut_ones)).
Proof.
  change (derivable [] (j_args []
    [lft outer lift_structure 1; lft outer lift_structure 0]
    [mor_ty First (entries (wk_sg 1 recorded_prefix)) 1 (map (wk 1) cut_structure)
       (map (wk 1) cut_structure) (vs 0 1) (map (wk 1) cut_ones);
     mor_ty First (entries (wk_sg 0 recorded_prefix)) 0 (map (wk 0) cut_structure)
       (map (wk 0) cut_structure) (vs 0 0) (map (wk 0) cut_ones)])).
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [apply arguments_empty_iff; exact empty_formed|].
    rewrite cut_component_instance by (reflexivity || lia).
    exact (outer_lift_component 0 ltac:(change (0 < 4); lia)).
  - rewrite cut_component_instance by (reflexivity || lia).
    exact (outer_lift_component 1 ltac:(change (1 < 4); lia)).
Qed.

Local Lemma nested_source_typed_closed :
  derivable [] (j_tm (sg_ctx projected_carrier ++ []) nested_source star).
Proof. rewrite app_nil_r. exact nested_source_typed. Qed.

Local Lemma cut_frame_formed : derivable [] (j_ctx (cut_frame ++ [])).
Proof. exact (recorded_prefix_frame [] _ empty_formed cut_args). Qed.

Local Lemma nested_source_typed_in_cut_frame :
  derivable [] (j_tm (sg_ctx projected_carrier ++ cut_frame ++ []) nested_source star).
Proof.
  pose proof (derivable_renaming_aligned [] checked_registry _ nested_source_typed_closed
    [] (cut_frame ++ []) (sg_ctx projected_carrier) (Nat.add (length cut_frame))
    eq_refl (typed_renaming_weaken [] [] cut_frame cut_frame_formed)) as typed.
  assert (context : ren_prefix (Nat.add (length cut_frame)) (sg_ctx projected_carrier) =
    sg_ctx projected_carrier) by (vm_compute; reflexivity).
  assert (source : ren (up_ren (length (sg_ctx projected_carrier)) (Nat.add (length cut_frame)))
    nested_source = nested_source) by (vm_compute; reflexivity).
  change (derivable [] (j_tm
    (ren_prefix (Nat.add (length cut_frame)) (sg_ctx projected_carrier) ++ cut_frame ++ [])
    (ren (up_ren (length (sg_ctx projected_carrier)) (Nat.add (length cut_frame))) nested_source) star)) in typed.
  now rewrite context, source in typed.
Qed.

Local Lemma cut_identity :
  derivable [] (j_args [] cut_ones (mor_ctx recorded_prefix cut_structure cut_structure cut_ones)).
Proof.
  destruct (recorded_prefix_available [] empty_formed) as [placed premises].
  exact (Logic.proj2 (based_carrier_signature_morphism_formation [] First projected_carrier
    checked_registry recorded_prefix_based [] cut_structure cut_structure placed premises cut_args cut_args)).
Qed.

Local Lemma cut_frame_args :
  derivable [] (j_args [] (cut_lift ++ cut_structure) cut_frame).
Proof.
  destruct (recorded_prefix_available [] empty_formed) as [placement premises].
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes [] [] First projected_carrier
    checked_registry placement premises) as [scope context].
  exact (morphism_frame_arguments_at_placement [] [] First projected_carrier cut_structure cut_structure cut_lift
    placed scope context cut_args cut_args cut_morphism).
Qed.

Local Lemma cut_generic_plug :
  typed_input_plugs [] (cut_frame ++ []) [wk 2 nested_source]
    [source_map self_pull First (entries (wk_sg 4 recorded_prefix))
      (map (wk 4) cut_structure) (vs 2 2) (vs 0 2) (map (wk 4) cut_ones)
      (of_ty (ren (wk_in 2 4) nested_source) (Some 2))].
Proof.
  destruct (recorded_prefix_available [] empty_formed) as [placement premises].
  destruct (any_signature_entries _ placement) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes [] [] First projected_carrier
    checked_registry placement premises) as [scope context].
  pose proof (frame_generic_arguments_at_placement [] [] First projected_carrier cut_structure
    AnySignature bz checked_registry placed scope context cut_args cut_frame_formed)
    as (_ & src & tgt & mor).
  assert (prefix : wk_sg 4 recorded_prefix = recorded_prefix) by (vm_compute; reflexivity).
  assert (source : ren (wk_in 2 4) nested_source = nested_source) by (vm_compute; reflexivity).
  assert (shifted : wk 2 nested_source = sub (at_ (vs 2 2)) nested_source) by (vm_compute; reflexivity).
  cbn zeta in src, tgt, mor.
  change (derivable [] (j_args (cut_frame ++ []) (map (wk 4) cut_structure)
    (sg_ctx (entries (wk_sg 4 recorded_prefix))))) in src.
  change (derivable [] (j_args (cut_frame ++ []) (vs 2 2)
    (sg_ctx (entries (wk_sg 4 recorded_prefix))))) in tgt.
  change (derivable [] (j_args (cut_frame ++ []) (vs 0 2)
    (mor_ctx (wk_sg 4 recorded_prefix) (map (wk 4) cut_structure) (vs 2 2)
      (one_mor First (entries (wk_sg 4 recorded_prefix)) (map (wk 4) cut_structure))))) in mor.
  rewrite prefix, source, shifted. rewrite prefix in src, tgt, mor.
  exact (recorded_nested_source_plug _ _ _ _ _ cut_frame_formed nested_source_typed_in_cut_frame src tgt mor).
Qed.

Local Lemma outer_lift_type_formed :
  derivable [] (j_ty [] (lift_result_type outer (gens outer) 2)).
Proof.
  destruct (recorded_prefix_available [] empty_formed) as [placement premises].
  pose proof (ordinary_morphism_contraction [] [] recorded_prefix cut_structure
    placement premises cut_args) as contract.
  assert (scoped : Forall (scoped_recorded_source 0 projected_carrier) [of_ty nested_source (Some 2)]).
  { constructor; [|constructor]. split.
    - exact (Logic.proj1 (Logic.proj2 (checked_term_scope [] checked_registry _ _ _ nested_source_typed))).
    - split; [reflexivity|]. exists nested_source. apply wk_zero. }
  assert (formed : derivable [] (j_ctx (sg_ctx (outer_field :: projected_carrier) ++ [])))
    by (rewrite app_nil_r; exact outer_field_context).
  assert (guard : displayed_natural recorded_prefix
    (gen_C self_pull First projected_carrier
      (Atom (maps [nested_source] (var 1)) [of_ty nested_source (Some 2)]) cut_structure cut_ones)
    no_families).
  { apply (natural_b_sound 20). vm_compute. reflexivity. }
  pose proof (recorded_nested_source_plug [] cut_structure cut_structure cut_ones cut_ones
    empty_formed nested_source_typed_closed cut_args cut_args cut_identity) as point_plug.
  pose proof (recorded_nested_source_plug [] cut_structure cut_structure cut_lift cut_ones
    empty_formed nested_source_typed_closed cut_args cut_args cut_morphism) as lift_plug.
  pose proof (ordinary_field_entry_component_formation [] [] First projected_carrier
    (maps [nested_source] (var 1)) [Some 2] cut_structure cut_structure cut_lift cut_operation cut_operation
    checked_registry I scoped contract formed cut_frame_formed cut_field_args cut_field_args cut_frame_args
    guard cut_generic_plug point_plug lift_plug) as [result _].
  exact result.
Qed.

Theorem theorem_6_core_lift_formed :
  exists ps, rule_tm [] [] (lft outer (gens outer) 2) =
    Some (ps, lift_result_type outer (gens outer) 2) /\
    Forall (derivable []) ps /\
    derivable [] (j_ty [] (lift_result_type outer (gens outer) 2)).
Proof.
  destruct (OperationFreeTyping.typed_term_rule _ _ _ _ outer_lift_derivable) as (ps & row & premises).
  exists ps. exact (conj row (conj premises outer_lift_type_formed)).
Qed.

Corollary theorem_4_core_lift_type_formed :
  let t := lft outer (gens outer) 2 in
  let A := lift_result_type outer (gens outer) 2 in
  derivable [] (j_tm [] t A) /\ derivable [] (j_ty [] A).
Proof. split; [exact outer_lift_derivable|exact outer_lift_type_formed]. Qed.

Print Assumptions theorem_6_core_lift_formed.
Print Assumptions theorem_4_core_lift_type_formed.
