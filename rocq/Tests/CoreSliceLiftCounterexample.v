(* A counterexample to result-type formation for the current (lift) row. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import CompleteSubstitution CoreFormation EqualityTelescopeFormation
  JudgmentPresentations LiftCarrierFormation LiftRenaming NullaryProductFormation
  OperationFreeTyping PlacesAmbientSyntax Presupposition ProductProjectionTyping
  RelativePlacementFrame RelativePlacementSupport RelativePlacementTransport
  RenamingInduction RenamingSound RenamingSyntax ResidualFormation RunSound
  SignatureContextSubstitution SignatureFamilyPremises SignatureProjectionTyping
  SourceSubstitution Substitution SubstitutionInduction SubstitutionJudgment TermFormation TypedRenaming.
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

Local Lemma outer_lift_derivable :
  derivable [] (j_tm [] (lft outer (gens outer) 2) (lift_result_type outer (gens outer) 2)).
Proof.
  eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable [])
    ((j_side (s_signature outer) :: sg_ok [] outer) ++
      [j_args [] (gens outer) (sg_ctx (entries outer))])).
  apply Forall_app. split.
  - exact (Logic.proj1 (signature_over_iff [] [] First _) outer_checked).
  - constructor; [exact (generated_structure_typed [] [] First _ outer_checked)|constructor].
Qed.

(* The ordinary source action is a morphism contraction whose
   motive requires covariance without a Core base. *)
Local Lemma nested_source_uses_outer_carrier :
  ~ over_ctx (total entry_size projected_carrier) nested_source.
Proof.
  intros [t image].
  pose proof (weakened_term_observed projected_carrier [] t) as observed.
  rewrite image in observed.
  apply observed_generated_signature, observed_signature_entries in observed.
  unfold inner in observed. cbn [entries] in observed.
  apply observed_entries_cons in observed as [_ observed].
  apply observed_entries_cons in observed as [head _].
  pose proof (f_equal (fun e => match e with field A _ => A | _ => star end) head) as type_observed.
  change (observed_type (up_sub inner_width (replace_variables projected_carrier []))
    (maps [outer_carrier] (var 1))) in type_observed.
  destruct (observed_map_boundaries _ (maps [outer_carrier] (var 1)) I type_observed)
    as [inputs _].
  destruct (observed_var_retained _ _ (Forall_inv inputs)) as [i impossible].
  change (up_sub inner_width (replace_variables projected_carrier []) (inner_width + 1) = var i) in impossible.
  rewrite up_sub_shift in impossible.
  change (wk inner_width top = var i) in impossible. discriminate.
Qed.

Local Lemma inner_entries_require_core_base :
  ~ all_entries FirstOnly projected_carrier [] None (entries inner).
Proof.
  unfold inner. cbn [entries]. unfold inner_tail, projected_carrier. cbn [app].
  intro placed.
  inversion placed; subst; clear placed.
  match goal with rest : all_entries FirstOnly _ [] None (inner_field :: _) |- _ =>
    inversion rest; subst; clear rest
  end.
  match goal with rest : all_entries FirstOnly _ [] None (proj _ :: carrier :: el _ _ :: _) |- _ =>
    inversion rest; subst; clear rest
  end.
  match goal with rest : all_entries FirstOnly _ [] None (carrier :: el _ _ :: _) |- _ =>
    inversion rest; subst; clear rest
  end.
  match goal with rest : all_entries FirstOnly _ [] None (el _ _ :: proj _ :: _) |- _ =>
    inversion rest; subst; clear rest
  end.
  match goal with el_placed : entry_ok FirstOnly _ [] None (proj _ :: _) (el _ _) |- _ =>
    inversion el_placed; subst; contradiction
  end.
Qed.

Local Lemma nested_source_is_not_baseless_covariant :
  ~ cov projected_carrier [] None nested_source.
Proof.
  intro impossible. inversion impossible; subst.
  - match goal with witness : fixed projected_carrier [] None nested_source |- _ =>
      inversion witness; subst; try contradiction
    end.
    now apply nested_source_uses_outer_carrier.
  - assert (placement : placed FirstOnly projected_carrier [] None inner) by assumption.
    apply inner_entries_require_core_base. now inversion placement.
Qed.

Local Lemma nested_source_motive_target :
  sub (fun x => if x <? total entry_size projected_carrier
    then var (total mor_size projected_carrier + x)
    else var (x + total mor_size projected_carrier)) nested_source =
  wk (total mor_size projected_carrier) nested_source.
Proof.
  rewrite wk_as_sub. apply SourceSubstitution.sub_agree. intro x.
  destruct (x <? total entry_size projected_carrier); [reflexivity|].
  now rewrite Nat.add_comm.
Qed.

Local Lemma natural_judgment Σ Γ P C D :
  derivable Σ (j_natural Γ P C D) -> displayed_natural P C D.
Proof.
  intros claim. inversion claim as [J ps row premises]. subst J.
  now inversion row.
Qed.

Local Lemma ordinary_morphism_motive_necessary Σ Γ P σ C p args T :
  derivable Σ (j_tm Γ (con (ordinary_motive (eMor P σ)) C p args) T) ->
  displayed_natural P C no_families.
Proof.
  intro claim.
  destruct (OperationFreeTyping.typed_term_rule _ _ _ _ claim) as (ps & row & premises).
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (K & computed & exact_premises).
  pose proof (Logic.proj1 exact_premises premises) as (_ & checked).
  pose proof (Forall_inv (Forall_inv_tail checked)) as natural.
  cbn [motive_condition motive_tel] in natural, computed.
  cbn [contracts_to] in computed.
  destruct (subst_ok Γ σ (sg_ctx (entries P))); [|discriminate].
  injection computed as <-.
  exact (natural_judgment Σ _ P C no_families natural).
Qed.

Local Lemma displayed_map_covariance P Xs Z :
  displayed_natural P (maps Xs Z) no_families ->
  cov (dummies (sg_mor P) ++ entries P) [] None Z.
Proof. inversion 1; subst. assumption. Qed.

Local Lemma nested_source_action_is_untypable Σ Γ σ τ h T :
  ~ derivable Σ (j_tm Γ
    (snd (object_source_map First projected_carrier σ τ h nested_source)) T).
Proof.
  intro claim.
  unfold object_source_map in claim. cbn [source_comp_index snd] in claim.
  apply ordinary_morphism_motive_necessary in claim.
  apply displayed_map_covariance in claim.
  change (cov (dummies (total mor_size projected_carrier) ++ projected_carrier) [] None
    (sub (fun x => if x <? total entry_size projected_carrier
      then var (total mor_size projected_carrier + x)
      else var (x + total mor_size projected_carrier)) nested_source)) in claim.
  rewrite nested_source_motive_target in claim.
  apply nested_source_is_not_baseless_covariant.
  apply (covariance_after_arbitrary_cut (dummies (total mor_size projected_carrier))).
  exact claim.
Qed.

(* Formation of the computed lift type would type the coherence
   containing the untypable source action. *)
Local Lemma unary_whisk_contains_input_map Σ Γ W X Y f t A :
  derivable Σ (j_tm Γ
    (term (whisk [Some ([W], f)] None (map_cel [X] Y t))) A) ->
  exists B, derivable Σ (j_tm Γ f B).
Proof.
  intros typed.
  eapply typed_coherence_argument; [exact typed|].
  change (In f [t; f; W; Y; X]).
  now right; left.
Qed.

Local Lemma full_record_selects_nested_source σ τ h ones :
  source_map self_pull First projected_carrier σ τ h ones (of_ty nested_source (Some 2)) =
  Some (object_source_map First projected_carrier σ τ h nested_source).
Proof.
  change (Some (object_source_map First projected_carrier σ τ h (unwk 0 nested_source)) = Some (object_source_map First projected_carrier σ τ h nested_source)).
  assert (same : unwk 0 nested_source = nested_source).
  { unfold unwk. rewrite (ren_tm_ext (fun n => n - 0) (fun n => n)) by apply Nat.sub_0_r.
    apply ren_tm_id. }
  now rewrite same.
Qed.

Local Lemma nested_source_field_component_is_unformed Σ Γ σ τ h ones x y :
  ~ derivable Σ (j_ty Γ
    (comp_at self_pull First projected_carrier
      (Atom (maps [nested_source] (var 1)) [of_ty nested_source (Some 2)]) σ τ h ones x y)).
Proof.
  intro typed. unfold comp_at in typed.
  destruct (typed_comparison_endpoints _ _ _ _ _ typed) as [_ rhs].
  unfold along in rhs.
  cbn [sources map atom_ty] in rhs.
  rewrite full_record_selects_nested_source in rhs.
  destruct (object_source_map First projected_carrier σ τ h nested_source) as [Xs f] eqn:action in rhs.
  assert (inputs : Xs = [sub (at_ σ) nested_source])
    by exact (f_equal fst (eq_sym action)).
  subst Xs.
  destruct (unary_whisk_contains_input_map _ _ _ _ _ _ _ _ rhs) as (B & typed_map).
  apply (nested_source_action_is_untypable Σ Γ σ τ h B).
  now rewrite action.
Qed.

Local Lemma ordinary_core_lift_result_is_unformed Σ Γ s :
  ~ derivable Σ (j_ty Γ (lift_result_type outer s 2)).
Proof.
  apply nested_source_field_component_is_unformed.
Qed.

(* The lift rule has derivations for every premise in the empty
   context and empty definition registry. *)
Theorem theorem_6_lift_rule_failure :
  exists ps, rule_tm [] [] (lft outer (gens outer) 2) =
    Some (ps, lift_result_type outer (gens outer) 2) /\
    Forall (derivable []) ps /\
    ~ derivable [] (j_ty [] (lift_result_type outer (gens outer) 2)).
Proof.
  destruct (OperationFreeTyping.typed_term_rule _ _ _ _ outer_lift_derivable) as (ps & row & premises).
  exists ps. repeat split; try assumption.
  apply ordinary_core_lift_result_is_unformed.
Qed.

Print Assumptions theorem_6_lift_rule_failure.


(* Thm 4 also requires that the type of every typed term is formed. *)
Corollary theorem_4_term_type_failure :
  let t := lft outer (gens outer) 2 in
  let A := lift_result_type outer (gens outer) 2 in
  derivable [] (j_tm [] t A) /\
  ~ derivable [] (j_ty [] A).
Proof.
  split.
  - exact outer_lift_derivable.
  - apply ordinary_core_lift_result_is_unformed.
Qed.

Print Assumptions theorem_4_term_type_failure.
