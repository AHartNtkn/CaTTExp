(* Formation of the signature classifying the sphere lifts used in (fill). *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping
  Equality EqualityTelescopeFormation JudgmentPresentations NaturalNumberFormation ProductProjectionTyping Presupposition RenamingInduction
  PasteSubstitution RenamingSyntax ResidualFormation RunSound ScopeReflection SourceSubstitution
  SphereOverFormation SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Abbreviation v := var.
Definition lifts_section_type G W j := maps [gen (S_over W j) 0] G.

Local Definition lifts_triangle SW G H W g y e q :=
  eqT (maps [SW] H) (thenm SW G H e g) (thenm SW W H q y).

Definition lifts_comparison_type G H W g y j e :=
  lifts_triangle (gen (S_over W j) 0) G H W g y e (gen (S_over W j) 2).

Local Lemma lifts_triangle_substitution f SW G H W g y e q :
  sub_ty f (lifts_triangle SW G H W g y e q) =
  lifts_triangle (sub f SW) (sub f G) (sub f H) (sub f W) (sub f g) (sub f y) (sub f e) (sub f q).
Proof.
  unfold lifts_triangle. rewrite subst_eqT.
  rewrite (subst_thenm f SW G H e g), (subst_thenm f SW W H q y). reflexivity.
Qed.

Lemma lifts_section_substitution f G W j :
  sub_ty f (lifts_section_type G W j) = lifts_section_type (sub f G) (sub f W) (sub f j).
Proof.
  change (maps [sub f (gen (S_over W j) 0)] (sub f G) = lifts_section_type (sub f G) (sub f W) (sub f j)).
  now rewrite S_over_generator_substitution.
Qed.

Lemma lifts_comparison_substitution f G H W g y j e :
  sub_ty f (lifts_comparison_type G H W g y j e) =
  lifts_comparison_type (sub f G) (sub f H) (sub f W) (sub f g) (sub f y) (sub f j) (sub f e).
Proof.
  unfold lifts_comparison_type. rewrite lifts_triangle_substitution.
  rewrite (S_over_generator_substitution f W j 0), (S_over_generator_substitution f W j 2). reflexivity.
Qed.

Local Definition lifts_y_decl := maps [v 0] (v 2).
Local Definition lifts_j_decl := maps [v 1] N_.
Local Definition lifts_e_decl := lifts_section_type (v 5) (v 2) (v 0).
Local Definition lifts_k_decl := lifts_comparison_type (v 6) (v 5) (v 3) (v 4) (v 2) (v 1) (v 0).
Local Definition lifts_y_field := field lifts_y_decl [Some 1].
Local Definition lifts_j_field := field lifts_j_decl [Some 1].
Local Definition lifts_e_field := field lifts_e_decl [Some 3].
Local Definition lifts_k_field := field lifts_k_decl [Some 3].
Local Definition lifts_fields := [lifts_k_field; lifts_e_field; lifts_j_field; lifts_y_field; carrier].

Local Lemma lifts_section_lower : lower_ty 6 (lifts_section_type (v 0) (v 3) (v 5)) = lifts_e_decl.
Proof. unfold lower_ty. rewrite ren_ty_as_sub, lifts_section_substitution. reflexivity. Qed.

Local Lemma lifts_comparison_lower :
  lower_ty 7 (lifts_comparison_type (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)) = lifts_k_decl.
Proof. unfold lower_ty. rewrite ren_ty_as_sub, lifts_comparison_substitution. reflexivity. Qed.

Local Lemma lifts_section_record :
  record [lifts_j_field; lifts_y_field; carrier] (op_ lifts_e_decl) = lifts_e_field.
Proof.
  apply eqentry_eq. vm_compute. reflexivity.
Qed.

Local Lemma lifts_comparison_record :
  record [lifts_e_field; lifts_j_field; lifts_y_field; carrier] (op_ lifts_k_decl) = lifts_k_field.
Proof.
  apply eqentry_eq. vm_compute. reflexivity.
Qed.

Lemma lifts_template G H g : Lifts_sg G H g = sub_sg (at_ [g; H; G]) (Sg Last lifts_fields).
Proof.
  unfold Lifts_sg. cbn zeta.
  change (sig Last 3 [carrier; op_ (maps [v 3] (v 1)); op_ (maps [v 3] N_);
     op_ (lifts_section_type (v 0) (v 3) (v 5));
     op_ (lifts_comparison_type (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6))] [G; H; g] =
     sub_sg (at_ [g; H; G]) (Sg Last lifts_fields)).
  set (r := record [lifts_j_field; lifts_y_field; carrier]
    (op_ (lower_ty 6 (lifts_section_type (v 0) (v 3) (v 5))))).
  change (sub_sg (at_ [g; H; G]) (Sg Last
    (record [r; lifts_j_field; lifts_y_field; carrier]
      (op_ (lower_ty 7 (lifts_comparison_type (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)))) ::
      r :: [lifts_j_field; lifts_y_field; carrier])) = sub_sg (at_ [g; H; G]) (Sg Last lifts_fields)).
  unfold r. now rewrite lifts_section_lower, lifts_section_record, lifts_comparison_lower, lifts_comparison_record.
Qed.

Lemma lifts_signature_substitution f G H g :
  sub_sg f (Lifts_sg G H g) = Lifts_sg (sub f G) (sub f H) (sub f g).
Proof.
  rewrite !lifts_template.
  assert (scope : scoped_tm 3 (gen (Sg Last lifts_fields) 0)).
  { apply check_tm_scope_sound. vm_compute. reflexivity. }
  pose proof (subst_scoped_macro f (gen (Sg Last lifts_fields) 0) [g; H; G] scope) as same.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end) same).
Qed.

Lemma lifts_object_substitution f G H g :
  sub f (gen (Lifts_sg G H g) 0) = gen (Lifts_sg (sub f G) (sub f H) (sub f g)) 0.
Proof.
  change (gen (sub_sg f (Lifts_sg G H g)) 0 = gen (Lifts_sg (sub f G) (sub f H) (sub f g)) 0).
  now rewrite lifts_signature_substitution.
Qed.

Local Definition lifts_parameters := [maps [v 1] (v 0); star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma lifts_template_placed : first_or_last (Sg Last lifts_fields).
Proof.
  apply (derivable_side_holds [] (s_signature (Sg Last lifts_fields))).
  apply (run_sound [] 10 [] _ empty_context). vm_compute. reflexivity.
Qed.

Section Template.
Context (Σ : list opaque) (checked : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).
Local Definition D0 := star :: lifts_parameters.
Local Definition D1 := lifts_y_decl :: D0.
Local Definition D2 := lifts_j_decl :: D1.
Local Definition D3 := lifts_e_decl :: D2.

Local Lemma lifts_parameters_formed : holds (j_ctx lifts_parameters).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 12 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma lifts_unary_type Δ W X :
  holds (j_ctx Δ) -> holds (j_tm Δ W star) -> holds (j_tm Δ X star) ->
  holds (j_ty Δ (maps [W] X)).
Proof.
  intros formed W_typed X_typed. apply maps_formation_iff.
  split; [exact formed|]. split; [exact X_typed|now constructor].
Qed.

Local Lemma lifts_formed_carrier : holds (j_ctx D0).
Proof.
  apply reflexivity_context_extend. eapply derive; [apply r_star|].
  constructor; [exact lifts_parameters_formed|constructor].
Qed.

Local Lemma lifts_formed_y : holds (j_ctx D1).
Proof.
  apply reflexivity_context_extend, lifts_unary_type.
  - exact lifts_formed_carrier.
  - exact (variable_derivable Σ D0 0 star lifts_formed_carrier eq_refl).
  - exact (variable_derivable Σ D0 2 star lifts_formed_carrier eq_refl).
Qed.

Local Lemma lifts_formed_j : holds (j_ctx D2).
Proof.
  apply reflexivity_context_extend, lifts_unary_type.
  - exact lifts_formed_y.
  - exact (variable_derivable Σ D1 1 star lifts_formed_y eq_refl).
  - exact (N_typed Σ D1 checked lifts_formed_y).
Qed.

Local Lemma lifts_formed_e : holds (j_ctx D3).
Proof.
  pose proof (variable_derivable Σ D2 2 star lifts_formed_j eq_refl) as W_typed.
  pose proof (variable_derivable Σ D2 0 lifts_j_decl lifts_formed_j eq_refl) as j_typed.
  destruct (S_over_generators_typed Σ D2 (v 2) (v 0) checked W_typed j_typed) as (SW_typed & _).
  apply reflexivity_context_extend, lifts_unary_type.
  - exact lifts_formed_j.
  - exact SW_typed.
  - exact (variable_derivable Σ D2 5 star lifts_formed_j eq_refl).
Qed.

Local Lemma lifts_formed_k : holds (j_ctx (lifts_k_decl :: D3)).
Proof.
  pose proof (variable_derivable Σ D3 3 star lifts_formed_e eq_refl) as W_typed.
  pose proof (variable_derivable Σ D3 6 star lifts_formed_e eq_refl) as G_typed.
  pose proof (variable_derivable Σ D3 5 star lifts_formed_e eq_refl) as H_typed.
  pose proof (variable_derivable Σ D3 2 lifts_y_decl lifts_formed_e eq_refl) as y_typed.
  pose proof (variable_derivable Σ D3 1 lifts_j_decl lifts_formed_e eq_refl) as j_typed.
  pose proof (variable_derivable Σ D3 4 (maps [v 1] (v 0)) lifts_formed_e eq_refl) as g_typed.
  destruct (S_over_generators_typed Σ D3 (v 3) (v 1) checked W_typed j_typed) as (SW_typed & _ & q_typed & _).
  assert (e_typed : holds (j_tm D3 (v 0) (lifts_section_type (v 6) (v 3) (v 1)))).
  { replace (lifts_section_type (v 6) (v 3) (v 1)) with (wk_ty 1 lifts_e_decl).
    - exact (variable_derivable Σ D3 0 lifts_e_decl lifts_formed_e eq_refl).
    - unfold lifts_e_decl, wk_ty. rewrite ren_ty_as_sub, lifts_section_substitution. reflexivity. }
  apply reflexivity_context_extend. unfold lifts_k_decl, lifts_comparison_type, lifts_triangle.
  apply equality_type_formation_at_last_gap.
  - exact (lifts_unary_type D3 _ _ lifts_formed_e SW_typed H_typed).
  - apply ProductProjectionTyping.thenm_typed; assumption.
  - apply ProductProjectionTyping.thenm_typed; assumption.
Qed.

Local Lemma lifts_template_formed : last_signature_over Σ lifts_parameters lifts_fields.
Proof.
  constructor; [exact lifts_template_placed|].
  change (Forall holds [j_ctx (lifts_k_decl :: D3)]).
  constructor; [exact lifts_formed_k|constructor].
Qed.
End Template.

Theorem lifts_signature_formed Σ Γ G H g :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ g (maps [G] H)) -> last_signature_over Σ Γ (entries (Lifts_sg G H g)).
Proof.
  intros checked G_typed H_typed g_typed. rewrite lifts_template.
  apply (substitute_complete_signature Σ checked lifts_parameters Γ [g; H; G] Last lifts_fields).
  - apply substitution_iff. split; [apply lifts_parameters_formed|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed).
  - exact (lifts_template_formed Σ checked).
Qed.

Theorem lifts_object_typed Σ Γ G H g :
  definitions_ok Σ -> derivable Σ (j_tm Γ G star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ g (maps [G] H)) -> derivable Σ (j_tm Γ (gen (Lifts_sg G H g) 0) star).
Proof.
  intros checked G_typed H_typed g_typed.
  pose proof (lifts_signature_formed Σ Γ G H g checked G_typed H_typed g_typed) as signature.
  apply signature_over_iff in signature.
  change (Forall (derivable Σ) (j_side (s_signature (Lifts_sg G H g)) :: sg_ok Γ (Lifts_sg G H g))) in signature.
  apply (derive Σ _ (j_side (s_signature (Lifts_sg G H g)) :: sg_ok Γ (Lifts_sg G H g)));
    [|exact signature].
  apply r_tm. rewrite lifts_template. reflexivity.
Qed.
