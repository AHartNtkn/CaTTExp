(* Result-type formation for the Core lift with a relative nested source. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Places.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import BasedSignatureFormation CompleteSubstitution CoreFormation
  EqualityTelescopeFormation JudgmentPresentations LiftRenaming NullaryProductFormation OrdinaryLastLiftFormation
  PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingInduction RenamingSound RenamingSyntax ResidualFormation
  RunSound SignatureContextSubstitution SignatureFamilyPremises SourceSubstitution Substitution
  SubstitutionInduction SubstitutionJudgment TermFormation TypedRenaming TypingScope.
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

Local Lemma outer_ordinary_entries : Forall ordinary_based_entry (entries outer).
Proof. repeat constructor. Qed.

Local Lemma outer_lift_type_formed :
  derivable [] (j_ty [] (lift_result_type outer (gens outer) 2)).
Proof.
  exact (ordinary_lift_type_formation [] [] First (entries outer) (gens outer) 2 _
    checked_registry outer_ordinary_entries outer_lift_derivable).
Qed.

Theorem theorem_6_core_lift_formed :
  exists ps, rule_tm [] [] (lft outer (gens outer) 2) =
    Some (ps, lift_result_type outer (gens outer) 2) /\
    Forall (derivable []) ps /\
    derivable [] (j_ty [] (lift_result_type outer (gens outer) 2)).
Proof.
  pose proof outer_lift_derivable as typed.
  apply term_derivation_iff in typed as (ps & row & premises).
  exists ps. exact (conj row (conj premises outer_lift_type_formed)).
Qed.

Corollary theorem_4_core_lift_type_formed :
  let t := lft outer (gens outer) 2 in
  let A := lift_result_type outer (gens outer) 2 in
  derivable [] (j_tm [] t A) /\ derivable [] (j_ty [] A).
Proof. split; [exact outer_lift_derivable|exact outer_lift_type_formed]. Qed.

Print Assumptions theorem_6_core_lift_formed.
Print Assumptions theorem_4_core_lift_type_formed.
