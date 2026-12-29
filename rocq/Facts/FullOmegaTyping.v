(* Typing of the comparison between the two composites over the base of an image. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowsOverFormation CompleteSubstitution FillersOverFormation
  FillersOverGeneratorTyping ImageCellSubstitution ImageOmegaSubstitution ImageOmegaTemplate
  PasteSubstitution Presupposition Substitution SubstitutionJudgment TermFormation.
Import ListNotations.

Definition full_omega_domain X L p :=
  let P := arrows_over X L p in
  cell To 1 (maps [gen P 0] X) (gen P 1) (gen P 2).

Definition full_omega_over_type X L p d :=
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  omega_data_over H X L a b p d (gen P 3).

Definition full_omega_boundary_type X L p d :=
  let P := arrows_over X L p in let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  let Q := fillers_over X L p in let W := gen Q 0 in let h := gen Q 1 in let r := gen Q 2 in
  eqc (omega_leg_left W H X L h a b p d) (omega_leg_right W H X L h a b p r).

Local Lemma omega_data_term_instance W H X L h a b p d g r od k :
  (omega_body (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5)
    (var 4) (var 3) (var 2) (var 1) (var 0))[! [k; od; r; g; d; p; b; a; h; L; X; H; W]] =
  omega_body W H X L h a b p d g r od k.
Proof. apply omega_body_substitution. Qed.

Local Lemma omega_data_result_instance W H X L h a b p d g r od k :
  (eqc (omega_leg_left (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4))
    (omega_leg_right (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 2)))
    [^ [k; od; r; g; d; p; b; a; h; L; X; H; W]] =
  eqc (omega_leg_left W H X L h a b p d) (omega_leg_right W H X L h a b p r).
Proof. reflexivity. Qed.

Local Lemma omega_decl_application n T s :
  (lower_ty n T)[^ s] = sub_ty (fun i => at_ s (n - 1 - i)) T.
Proof. unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity. Qed.

Local Lemma omega_data_over_substitution f H X L a b p d g :
  sub_ty f (omega_data_over H X L a b p d g) =
  omega_data_over (sub f H) (sub f X) (sub f L) (sub f a) (sub f b) (sub f p) (sub f d) (sub f g).
Proof.
  unfold omega_data_over. rewrite image_eqc_substitution.
  rewrite image_post_substitution by apply image_Hc_unary.
  now rewrite !image_Hc_substitution, !subst_thenm.
Qed.

Local Lemma omega_data_comparison_substitution f W H X L h a b p g r :
  sub_ty f (omega_data_comparison W H X L h a b p g r) =
  omega_data_comparison (sub f W) (sub f H) (sub f X) (sub f L) (sub f h)
    (sub f a) (sub f b) (sub f p) (sub f g) (sub f r).
Proof.
  unfold omega_data_comparison, omega_leg_right. rewrite image_eqc_substitution.
  rewrite image_pre_substitution by apply image_Hc_unary.
  rewrite image_reassoc_in_substitution by apply image_post_unary, image_Hc_unary.
  rewrite image_post_substitution by apply image_Hc_unary.
  now rewrite !image_Hc_substitution, !subst_thenm.
Qed.

Local Lemma omega_data_instance_typed Σ Γ W H X L h a b p d g r od k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ h (maps [W] H)) ->
  derivable Σ (j_tm Γ a (maps [H] X)) -> derivable Σ (j_tm Γ b (maps [H] X)) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  derivable Σ (j_tm Γ d (cell To 1 (maps [H] X) a b)) ->
  derivable Σ (j_tm Γ g (cell To 1 (maps [H] L) (thenm H X L a p) (thenm H X L b p))) ->
  derivable Σ (j_tm Γ r (cell To 1 (maps [W] X) (thenm W H X h a) (thenm W H X h b))) ->
  derivable Σ (j_tm Γ od (omega_data_over H X L a b p d g)) ->
  derivable Σ (j_tm Γ k (omega_data_comparison W H X L h a b p g r)) ->
  derivable Σ (j_tm Γ (omega_body W H X L h a b p d g r od k)
    (eqc (omega_leg_left W H X L h a b p d) (omega_leg_right W H X L h a b p r))).
Proof.
  intros checked W_typed H_typed X_typed L_typed h_typed a_typed b_typed p_typed
    d_typed g_typed r_typed od_typed k_typed.
  pose proof (derivable_registry_extension [] Σ _ omega_data_context_formed) as context_formed.
  pose proof (derivable_registry_extension [] Σ _ omega_data_typed) as template.
  cbn zeta in template.
  assert (args : derivable Σ (j_sub Γ [k; od; r; g; d; p; b; a; h; L; X; H; W] omega_data_context)).
  { apply substitution_iff. split; [exact context_formed|].
    unfold omega_data_context. cbn [tel_ctx tel_ctx_from].
    apply arguments_ext_iff. split; [|rewrite omega_decl_application, omega_data_comparison_substitution; exact k_typed].
    apply arguments_ext_iff. split; [|rewrite omega_decl_application, omega_data_over_substitution; exact od_typed].
    let argument typed := apply arguments_ext_iff; split; [|exact typed] in
    argument r_typed; argument g_typed; argument d_typed; argument p_typed; argument b_typed;
    argument a_typed; argument h_typed; argument L_typed; argument X_typed; argument H_typed; argument W_typed.
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as instance.
  now rewrite omega_data_term_instance, omega_data_result_instance in instance.
Qed.



Local Lemma omega_from_generators Σ Γ P Q X L p d od :
  let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in let g := gen P 3 in
  let W := gen Q 0 in let h := gen Q 1 in let r := gen Q 2 in let k := gen Q 3 in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  derivable Σ (j_tm Γ d (cell To 1 (maps [H] X) a b)) ->
  derivable Σ (j_tm Γ od (omega_data_over H X L a b p d g)) ->
  (derivable Σ (j_tm Γ H star) /\
   derivable Σ (j_tm Γ a (maps [H] X)) /\
   derivable Σ (j_tm Γ b (maps [H] X)) /\
   derivable Σ (j_tm Γ g (cell To 1 (maps [H] L) (thenm H X L a p) (thenm H X L b p)))) ->
  (derivable Σ (j_tm Γ W star) /\
   derivable Σ (j_tm Γ h (maps [W] H)) /\
   derivable Σ (j_tm Γ r (cell To 1 (maps [W] X) (thenm W H X h a) (thenm W H X h b))) /\
   derivable Σ (j_tm Γ k (fillers_over_comparison X L H W p a b g h r))) ->
  derivable Σ (j_tm Γ (omega_body W H X L h a b p d g r od k)
    (eqc (omega_leg_left W H X L h a b p d) (omega_leg_right W H X L h a b p r))).
Proof.
  cbn zeta. intros checked X_typed L_typed p_typed d_typed od_typed
    (H_typed & a_typed & b_typed & g_typed) (W_typed & h_typed & r_typed & k_typed).
  exact (omega_data_instance_typed Σ Γ (gen Q 0) (gen P 0) X L (gen Q 1) (gen P 1) (gen P 2) p
    d (gen P 3) (gen Q 2) od (gen Q 3) checked W_typed H_typed X_typed L_typed h_typed a_typed
    b_typed p_typed d_typed g_typed r_typed od_typed k_typed).
Qed.

Local Lemma omega_boundary_form X L p d :
  let P := arrows_over X L p in let Q := fillers_over X L p in
  full_omega_boundary_type X L p d =
  eqc (omega_leg_left (gen Q 0) (gen P 0) X L (gen Q 1) (gen P 1) (gen P 2) p d)
    (omega_leg_right (gen Q 0) (gen P 0) X L (gen Q 1) (gen P 1) (gen P 2) p (gen Q 2)).
Proof. unfold full_omega_boundary_type. reflexivity. Qed.

Theorem full_omega_typed Σ Γ X L p d od :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  derivable Σ (j_tm Γ d (full_omega_domain X L p)) ->
  derivable Σ (j_tm Γ od (full_omega_over_type X L p d)) ->
  derivable Σ (j_tm Γ (full_omega X L p d od) (full_omega_boundary_type X L p d)).
Proof.
  intros checked X_typed L_typed p_typed d_typed od_typed.
  rewrite full_omega_body_form, omega_boundary_form.
  exact (omega_from_generators Σ Γ (arrows_over X L p) (fillers_over X L p) X L p d od
    checked X_typed L_typed p_typed d_typed od_typed
    (arrows_over_generators_typed Σ Γ X L p checked X_typed L_typed p_typed)
    (fillers_over_generators_typed Σ Γ X L p checked X_typed L_typed p_typed)).
Qed.
