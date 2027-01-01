(* Coordinate compatibility of a triangle pasted from two relative maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ConeSubstitution GenericTemplateInstantiation
  ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms InverseReadback LastRelativeMapEquationSyntax
  Presupposition ResultTypeFormation PasteSubstitution ProductProjectionTyping PullbackConeBaseNaturality PullbackEndpointProjectionPasting UnaryArrowTransport RunSound SelfPullDataSubstitution SelfPullCellCoherences SelfPullSupportingCoherences SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiProjectedPullbackReturn.
Import ListNotations.
Local Abbreviation v := var.

Section Coordinate.
Context (W J H B C f chi projected forget left right proj coord old new
  triangle left_beta right_beta forget_coord chi_coord projected_coord left_coord right_coord : tm).
Local Definition prefix := thenm W J B f left.
Local Definition source := thenm W B C prefix proj.
Local Definition nested := thenm W J C f (thenm J B C left proj).
Local Definition old_on_W := thenm W J C f old.
Local Definition right_on_W := thenm W B C right proj.
Local Definition prefix_assoc := assoc3 W J B C f left proj.
Local Definition whiskered_left := wh W J C f (thenm J B C left proj) old left_coord.

Local Definition base_path :=
  chi_base_triangle_pasting W J H B f chi projected forget left right triangle left_beta right_beta.
Local Definition coordinate_path :=
  chi_base_triangle_pasting W J H C f chi projected coord old new triangle chi_coord projected_coord.
Local Definition base_path_projected :=
  PullbackEndpointProjectionPasting.post_path W B C proj prefix right base_path.
Local Definition left_path :=
  cylinder_endpoint_chain W C source nested old_on_W prefix_assoc whiskered_left.

Definition chi_base_triangle_projection_type :=
  eqq W C source new
    (cylinder_endpoint_chain W C source right_on_W new base_path_projected right_coord)
    (cylinder_endpoint_chain W C source old_on_W new left_path coordinate_path).
End Coordinate.

(* Isolate the third edge of the three-edge naturality route. *)
Local Definition final_path W C a b c d p q h :=
  three_endpoint_paths W C d a b c h
    (reverse_map_equality W C a b p) (reverse_map_equality W C b c q).

Local Definition final_path_comparison_type W C a b c d p q r h :=
  eqq W C c d (final_path W C a b c d p q h) r.

Local Definition end_parameters :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5);eqm (v 0) (v 1) (v 2) (v 5);
   eqq (v 0) (v 1) (v 2) (v 5) (v 9)
     (three_endpoint_paths (v 0) (v 1) (v 5) (v 4) (v 3) (v 2) (v 8) (v 7) (v 6))].
Local Definition end_goal := final_path_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9).
Local Definition final_path_comparison W C a b c d p q r h naturality :=
  gencoh end_parameters end_goal [W;C;a;b;c;d;p;q;r;h;naturality].

Local Definition relative_final_path_type W H B C k proj f0 f1 g0 g1 e0 e1 nf ng :=
  let orig := thenm W B C (thenm W H B k f1) proj in
  let nested_coord := thenm H B C f1 proj in
  let nested := thenm W H C k nested_coord in
  let declared := thenm W H C k g1 in
  final_path_comparison_type W C orig nested declared g0
    (assoc3 W H B C k f1 proj) (wh W H C k nested_coord g1 e1) ng
    (relative_map_equation_left W H B C k proj f0 f1 g0 e0 nf).
Definition relative_final_path_comparison W H B C k proj f0 f1 g0 g1 e0 e1 nf ng naturality :=
  let orig := thenm W B C (thenm W H B k f1) proj in
  let nested_coord := thenm H B C f1 proj in
  let nested := thenm W H C k nested_coord in
  let declared := thenm W H C k g1 in
  final_path_comparison W C orig nested declared g0
    (assoc3 W H B C k f1 proj) (wh W H C k nested_coord g1 e1) ng
    (relative_map_equation_left W H B C k proj f0 f1 g0 e0 nf) naturality.

Local Definition parameters :=
  [star;star;star;star;star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 1) (v 3); mapT (v 0) (v 3);
   mapT (v 3) (v 4); mapT (v 2) (v 4); mapT (v 1) (v 4); mapT (v 0) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 8)) (v 9);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 7) (v 8)) (v 10);
   eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 8) (v 11)) (v 12);
   eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 12)) (v 13);
   eqm (v 0) (v 4) (thenm (v 0) (v 2) (v 4) (v 7) (v 12)) (v 14);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 9) (v 11)) (v 13);
   eqm (v 0) (v 4) (thenm (v 0) (v 3) (v 4) (v 10) (v 11)) (v 14);
   relative_final_path_type (v 1) (v 2) (v 3) (v 4) (v 6) (v 11)
     (v 9) (v 8) (v 13) (v 12) (v 21) (v 18) (v 16) (v 19);
   relative_final_path_type (v 0) (v 2) (v 3) (v 4) (v 7) (v 11)
     (v 10) (v 8) (v 14) (v 12) (v 22) (v 18) (v 17) (v 20)].

Local Definition goal :=
  chi_base_triangle_projection_type (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14)
    (v 15) (v 16) (v 17) (v 19) (v 20) (v 21) (v 22).

Definition chi_base_triangle_projection W J H B C f chi projected forget left right proj coord old new
  triangle left_beta right_beta forget_coord chi_coord projected_coord left_coord right_coord left_square right_square :=
  gencoh parameters goal [W;J;H;B;C;f;chi;projected;forget;left;right;proj;coord;old;new;
    triangle;left_beta;right_beta;forget_coord;chi_coord;projected_coord;left_coord;right_coord;left_square;right_square].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma template_context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  apply (run_sound [] 90 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof.
  apply (run_at_sound [] 60 90 _ _ template_context_typed). vm_compute. reflexivity.
Qed.

Local Lemma coherent_template : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof.
  apply (coherent_b_sound 55). vm_compute. reflexivity.
Qed.

Local Lemma chi_base_triangle_pasting_substitution ρ W J H B f chi projected base at_left at_right tr lb rb :
  sub ρ (chi_base_triangle_pasting W J H B f chi projected base at_left at_right tr lb rb) =
  chi_base_triangle_pasting (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ B)
    (sub ρ f) (sub ρ chi) (sub ρ projected) (sub ρ base) (sub ρ at_left) (sub ρ at_right)
    (sub ρ tr) (sub ρ lb) (sub ρ rb).
Proof.
  unfold InverseReadback.chi_base_triangle_pasting, InverseReadback.base_chain, InverseReadback.left,
    InverseReadback.comp_base, InverseReadback.projected_base, InverseReadback.assoc_base,
    InverseReadback.assoc, InverseReadback.in_left, InverseReadback.over_triangle, InverseReadback.fchi,
    InverseReadback.chi_base.
  rewrite !ChiProjectedPullbackReturn.chain_substitution.
  rewrite !reverse_map_equality_substitution, !subst_wh, !subst_assoc3,
    PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  reflexivity.
Qed.

Local Lemma projection_type_substitution ρ W J H B C f chi projected forget left right proj coord old new
  triangle left_beta right_beta chi_coord projected_coord left_coord right_coord :
  sub_ty ρ (chi_base_triangle_projection_type W J H B C f chi projected forget left right proj coord old new
    triangle left_beta right_beta chi_coord projected_coord left_coord right_coord) =
  chi_base_triangle_projection_type (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ B) (sub ρ C)
    (sub ρ f) (sub ρ chi) (sub ρ projected) (sub ρ forget) (sub ρ left) (sub ρ right)
    (sub ρ proj) (sub ρ coord) (sub ρ old) (sub ρ new)
    (sub ρ triangle) (sub ρ left_beta) (sub ρ right_beta) (sub ρ chi_coord) (sub ρ projected_coord)
    (sub ρ left_coord) (sub ρ right_coord).
Proof.
  unfold chi_base_triangle_projection_type, base_path_projected, left_path, base_path, coordinate_path,
    prefix_assoc, whiskered_left, PullbackEndpointProjectionPasting.post_path, source, prefix, nested, right_on_W, old_on_W.
  rewrite subst_eqq, !ChiProjectedPullbackReturn.chain_substitution,
    PullbackConeBaseNaturality.unary_post_path_substitution, !chi_base_triangle_pasting_substitution,
    !subst_wh, !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Theorem chi_base_triangle_projection_typed Σ Γ W J H B C f chi projected forget left right proj coord old new
  triangle left_beta right_beta forget_coord chi_coord projected_coord left_coord right_coord left_square right_square :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (mapT W J)) -> derivable Σ (j_tm Γ chi (mapT J H)) ->
  derivable Σ (j_tm Γ projected (mapT W H)) -> derivable Σ (j_tm Γ forget (mapT H B)) ->
  derivable Σ (j_tm Γ left (mapT J B)) -> derivable Σ (j_tm Γ right (mapT W B)) ->
  derivable Σ (j_tm Γ proj (mapT B C)) -> derivable Σ (j_tm Γ coord (mapT H C)) ->
  derivable Σ (j_tm Γ old (mapT J C)) -> derivable Σ (j_tm Γ new (mapT W C)) ->
  derivable Σ (j_tm Γ triangle (eqm W H (thenm W J H f chi) projected)) ->
  derivable Σ (j_tm Γ left_beta (eqm J B (thenm J H B chi forget) left)) ->
  derivable Σ (j_tm Γ right_beta (eqm W B (thenm W H B projected forget) right)) ->
  derivable Σ (j_tm Γ forget_coord (eqm H C (thenm H B C forget proj) coord)) ->
  derivable Σ (j_tm Γ chi_coord (eqm J C (thenm J H C chi coord) old)) ->
  derivable Σ (j_tm Γ projected_coord (eqm W C (thenm W H C projected coord) new)) ->
  derivable Σ (j_tm Γ left_coord (eqm J C (thenm J B C left proj) old)) ->
  derivable Σ (j_tm Γ right_coord (eqm W C (thenm W B C right proj) new)) ->
  derivable Σ (j_tm Γ left_square
    (relative_final_path_type J H B C chi proj left forget old coord
      left_coord forget_coord left_beta chi_coord)) ->
  derivable Σ (j_tm Γ right_square
    (relative_final_path_type W H B C projected proj right forget new coord
      right_coord forget_coord right_beta projected_coord)) ->
  derivable Σ (j_tm Γ (chi_base_triangle_projection W J H B C f chi projected forget left right proj coord old new
    triangle left_beta right_beta forget_coord chi_coord projected_coord left_coord right_coord left_square right_square)
    (chi_base_triangle_projection_type W J H B C f chi projected forget left right proj coord old new
      triangle left_beta right_beta chi_coord projected_coord left_coord right_coord)).
Proof.
  intros Wt Jt Ht Bt Ct ft chit projected_t forget_t left_t right_t proj_t coord_t old_t new_t
    triangle_t left_beta_t right_beta_t forget_coord_t chi_coord_t projected_coord_t left_coord_t right_coord_t
    left_square_t right_square_t.
  set (args := [W;J;H;B;C;f;chi;projected;forget;left;right;proj;coord;old;new;triangle;left_beta;right_beta;
    forget_coord;chi_coord;projected_coord;left_coord;right_coord;left_square;right_square]).
  pose proof (derivable_registry_extension [] Σ _ formed) as template.
  assert (instance : (lower_ty (length parameters) goal)[^rev args] =
    chi_base_triangle_projection_type W J H B C f chi projected forget left right proj coord old new
      triangle left_beta right_beta chi_coord projected_coord left_coord right_coord).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal.
    rewrite projection_type_substitution. reflexivity. }
  rewrite <- instance. unfold chi_base_triangle_projection, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact template|exact coherent_template|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ template)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
Local Lemma final_path_comparison_typed Σ Γ W C a b c d p q r h naturality :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ a (mapT W C)) -> derivable Σ (j_tm Γ b (mapT W C)) ->
  derivable Σ (j_tm Γ c (mapT W C)) -> derivable Σ (j_tm Γ d (mapT W C)) ->
  derivable Σ (j_tm Γ p (eqm W C a b)) -> derivable Σ (j_tm Γ q (eqm W C b c)) ->
  derivable Σ (j_tm Γ r (eqm W C c d)) -> derivable Σ (j_tm Γ h (eqm W C a d)) ->
  derivable Σ (j_tm Γ naturality (eqq W C a d h (three_endpoint_paths W C d c b a r q p))) ->
  derivable Σ (j_tm Γ (final_path_comparison W C a b c d p q r h naturality)
    (final_path_comparison_type W C a b c d p q r h)).
Proof.
  intros Wt Ct atype bt ct dt pt qt rt ht nt.
  set (D := tel_ctx end_parameters).
  set (T := lower_ty (length end_parameters) end_goal).
  set (args := [naturality;h;r;q;p;d;c;b;a;C;W]).
  assert (formed_end : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 [] _ empty). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D T args) (final_path_comparison_type W C a b c d p q r h))).
  replace (final_path_comparison_type W C a b c d p q r h) with (T[^ args]) by reflexivity.
  apply reflexivity_apply_coherence; [exact formed_end|apply (coherent_b_sound 35); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ formed_end)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Opaque thenm postc pre glue reverse_map_equality.

Theorem relative_final_path_comparison_typed Σ Γ W H B C k proj f0 f1 g0 g1 e0 e1 nf ng naturality :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ k (mapT W H)) -> derivable Σ (j_tm Γ proj (mapT B C)) ->
  derivable Σ (j_tm Γ f1 (mapT H B)) -> derivable Σ (j_tm Γ g0 (mapT W C)) ->
  derivable Σ (j_tm Γ g1 (mapT H C)) ->
  derivable Σ (j_tm Γ e1 (eqm H C (thenm H B C f1 proj) g1)) ->
  derivable Σ (j_tm Γ ng (eqm W C (thenm W H C k g1) g0)) ->
  derivable Σ (j_tm Γ naturality
    (relative_map_equation_naturality_type W H B C k proj f0 f1 g0 g1 e0 e1 nf ng)) ->
  derivable Σ (j_tm Γ (relative_final_path_comparison W H B C k proj f0 f1 g0 g1 e0 e1 nf ng naturality)
    (relative_final_path_type W H B C k proj f0 f1 g0 g1 e0 e1 nf ng)).
Proof.
  intros checked Wt Ht Bt Ct kt pt f1t g0t g1t e1t ngt natural.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Bt kt f1t) as kf.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Bt Ct f1t pt) as fp.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Ct kf pt) as atype.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Ct kt fp) as bt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Ct kt g1t) as ct.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Ht Bt Ct kt f1t pt) as eq1.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked Wt Ht Ct kt fp g1t e1t) as eq2.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked natural)) as formed_nat.
  apply typed_cell_endpoints in formed_nat as [lhs _].
  exact (final_path_comparison_typed Σ Γ W C
    (thenm W B C (thenm W H B k f1) proj) (thenm W H C k (thenm H B C f1 proj))
    (thenm W H C k g1) g0 (assoc3 W H B C k f1 proj)
    (wh W H C k (thenm H B C f1 proj) g1 e1) ng
    (relative_map_equation_left W H B C k proj f0 f1 g0 e0 nf) naturality
    Wt Ct atype bt ct g0t eq1 eq2 ngt lhs natural).
Qed.
