(* Paste the relative base-coordinate diagram with an arrow-only change of cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping JudgmentPresentations Presupposition SubstitutionJudgment TermFormation CylinderEvaluationPostcomposition UnaryArrowTransport CoherenceSound GenericTemplateInstantiation LastRelativeMapEquationSyntax PasteSubstitution PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting RunSound.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.

Section Square.
Context (W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change : tm).
Context (reverse_change : bool).
Local Definition start := thenm W J B k f1.
Local Definition projected x := thenm W B C x p.
Local Definition declared := thenm W J C k g1.
Local Definition nested := thenm W J C k (thenm J B C f1 p).
Local Definition change_edge := if reverse_change then reverse_map_equality W B f2 f0 change else change.
Local Definition carrier_path := cylinder_endpoint_chain W B start f0 f2 nf change_edge.
Local Definition change_type :=
  if reverse_change then map_path_projection_type W B C p f2 f0 g0 e2 e0 change
  else map_path_projection_type W B C p f0 f2 g0 e0 e2 change.
Local Definition relative_type := ChiBaseTriangleProjection.relative_final_path_type W J B C k p f0 f1 g0 g1 e0 e1 nf ng.
Local Definition declared_route := relative_map_equation_right W J B C k p f1 g0 g1 e1 ng.
Local Definition projected_route :=
  cylinder_endpoint_chain W C (projected start) (projected f2) g0
    (PullbackEndpointProjectionPasting.post_path W B C p start f2 carrier_path) e2.
Definition chi_base_square_coordinate_type :=
  eqq W C (projected start) g0 projected_route declared_route.
End Square.

Local Definition parameters (back : bool) :=
  [star;star;star;star;
   mapT (v 0) (v 1);mapT (v 2) (v 3);
   mapT (v 0) (v 2);mapT (v 1) (v 2);mapT (v 0) (v 2);
   mapT (v 0) (v 3);mapT (v 1) (v 3);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 6) (v 5)) (v 9);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 5)) (v 10);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 8) (v 5)) (v 9);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 7)) (v 6);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 10)) (v 9);
   (if back then eqm (v 0) (v 2) (v 8) (v 6) else eqm (v 0) (v 2) (v 6) (v 8));
   relative_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 10) (v 11) (v 12) (v 14) (v 15);
   change_type (v 0) (v 2) (v 3) (v 5) (v 6) (v 8) (v 9) (v 11) (v 13) (v 16) back].
Local Definition goal back :=
  chi_base_square_coordinate_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 10) (v 12) (v 13) (v 14) (v 15) (v 16) back.

Definition chi_base_square_coordinate W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change back relative adjusted :=
  gencoh (parameters back) (goal back)
    [W;J;B;C;k;p;f0;f1;f2;g0;g1;e0;e1;e2;nf;ng;change;relative;adjusted].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma checked_frame back : derivable [] (j_ctx (tel_ctx (parameters back))).
Proof.
  destruct back.
  - apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity.
  - apply (run_sound [] 62 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma checked_goal back :
  derivable [] (j_ty (tel_ctx (parameters back)) (lower_ty (length (parameters back)) (goal back))).
Proof.
  destruct back.
  - apply (run_at_sound [] 55 62 _ _ (checked_frame true)). vm_compute. reflexivity.
  - apply (run_at_sound [] 55 62 _ _ (checked_frame false)). vm_compute. reflexivity.
Qed.

Local Lemma square_type_substitution ρ W J B C k p f0 f1 f2 g0 g1 e1 e2 nf ng change back :
  sub_ty ρ (chi_base_square_coordinate_type W J B C k p f0 f1 f2 g0 g1 e1 e2 nf ng change back) =
  chi_base_square_coordinate_type (sub ρ W) (sub ρ J) (sub ρ B) (sub ρ C) (sub ρ k) (sub ρ p)
    (sub ρ f0) (sub ρ f1) (sub ρ f2) (sub ρ g0) (sub ρ g1) (sub ρ e1) (sub ρ e2)
    (sub ρ nf) (sub ρ ng) (sub ρ change) back.
Proof.
  unfold chi_base_square_coordinate_type, projected_route, declared_route, projected, start,
    relative_map_equation_right, carrier_path, change_edge, cylinder_endpoint_chain,
    PullbackEndpointProjectionPasting.post_path, EndpointPathNormalForms.three_endpoint_paths.
  repeat rewrite subst_eqq || rewrite subst_glue || rewrite subst_mH || rewrite subst_wh ||
    rewrite subst_assoc3 || rewrite subst_thenm || rewrite PullbackConeBaseNaturality.unary_post_path_substitution.
  cbn [sub_args map].
  destruct back; rewrite ?reverse_map_equality_substitution; reflexivity.
Qed.

Local Opaque thenm.
Theorem chi_base_square_coordinate_typed Σ Γ W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change (back : bool) relative adjusted :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ k (mapT W J)) -> derivable Σ (j_tm Γ p (mapT B C)) ->
  derivable Σ (j_tm Γ f0 (mapT W B)) -> derivable Σ (j_tm Γ f1 (mapT J B)) ->
  derivable Σ (j_tm Γ f2 (mapT W B)) -> derivable Σ (j_tm Γ g0 (mapT W C)) ->
  derivable Σ (j_tm Γ g1 (mapT J C)) ->
  derivable Σ (j_tm Γ e0 (eqm W C (thenm W B C f0 p) g0)) ->
  derivable Σ (j_tm Γ e1 (eqm J C (thenm J B C f1 p) g1)) ->
  derivable Σ (j_tm Γ e2 (eqm W C (thenm W B C f2 p) g0)) ->
  derivable Σ (j_tm Γ nf (eqm W B (thenm W J B k f1) f0)) ->
  derivable Σ (j_tm Γ ng (eqm W C (thenm W J C k g1) g0)) ->
  derivable Σ (j_tm Γ change (if back then eqm W B f2 f0 else eqm W B f0 f2)) ->
  derivable Σ (j_tm Γ relative (relative_type W J B C k p f0 f1 g0 g1 e0 e1 nf ng)) ->
  derivable Σ (j_tm Γ adjusted (change_type W B C p f0 f2 g0 e0 e2 change back)) ->
  derivable Σ (j_tm Γ (chi_base_square_coordinate W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change back relative adjusted)
    (chi_base_square_coordinate_type W J B C k p f0 f1 f2 g0 g1 e1 e2 nf ng change back)).
Proof.
  intros Wt Jt Bt Ct kt pt f0t f1t f2t g0t g1t e0t e1t e2t nft ngt change_t relative_t adjusted_t.
  set (args := [W;J;B;C;k;p;f0;f1;f2;g0;g1;e0;e1;e2;nf;ng;change;relative;adjusted]).
  pose proof (derivable_registry_extension [] Σ _ (checked_goal back)) as formed.
  assert (coherence : side_holds (s_coherent (tel_ctx (parameters back)) (lower_ty (length (parameters back)) (goal back)))).
  { destruct back; apply (coherent_b_sound 90); vm_compute; reflexivity. }
  assert (instance :
    ((lower_ty (length (parameters back)) (goal back))[^ rev args]) =
    chi_base_square_coordinate_type W J B C k p f0 f1 f2 g0 g1 e1 e2 nf ng change back).
  { destruct back; change 19 with (length args);
      rewrite template_lower_instance; unfold goal; rewrite square_type_substitution; reflexivity. }
  rewrite <- instance. unfold chi_base_square_coordinate, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact formed|exact coherence|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct back; unfold args; cbn [rev app].
  all: repeat (apply arguments_ext_iff; split; [|assumption]).
  all: apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
