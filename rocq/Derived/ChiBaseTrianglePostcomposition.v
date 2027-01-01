(* Posting either coordinate of the inverse triangle. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping GenericTemplateInstantiation PasteSubstitution SelfPullDataSubstitution
  Presupposition ProductProjectionTyping PullbackConeBaseNaturality SubstitutionJudgment TermFormation UnaryArrowTransport
  CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition CoherenceSound InverseReadback PullbackEndpointProjectionPasting RunSound.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection ChiProjectedPullbackReturn ChiRightCoordinatePostcomposition.
Import ListNotations.
Local Abbreviation v := var.

Section Posting.
Context (W J H C X f chi projected coord old new p triangle left_beta right_beta : tm).
Local Definition source := thenm W J C f old.
Local Definition old_coord := thenm J C X old p.
Local Definition new_coord := thenm W C X new p.
Local Definition on_H := thenm H C X coord p.
Local Definition start := thenm W C X source p.
Local Definition reassociated := thenm W J X f old_coord.

Local Definition coordinate_path :=
  chi_base_triangle_pasting W J H C f chi projected coord old new triangle left_beta right_beta.
Local Definition left_post := post_chi_coordinate J H C X chi coord p old left_beta.
Local Definition right_post := post_chi_coordinate W H C X projected coord p new right_beta.
Local Definition posted_path :=
  chi_base_triangle_pasting W J H X f chi projected on_H old_coord new_coord triangle left_post right_post.

Definition chi_base_triangle_postcomposition_type :=
  eqq W X start new_coord
    (PullbackEndpointProjectionPasting.post_path W C X p source new coordinate_path)
    (cylinder_endpoint_chain W X start reassociated new_coord (assoc3 W J C X f old p) posted_path).
End Posting.

Local Definition parameters :=
  [star;star;star;star;star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 1) (v 3); mapT (v 0) (v 3); mapT (v 3) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 8)) (v 9);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 7) (v 8)) (v 10)].

Local Definition goal :=
  chi_base_triangle_postcomposition_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14).

Definition chi_base_triangle_postcomposition W J H C X f chi projected coord old new p
  triangle left_beta right_beta :=
  gencoh parameters goal [W;J;H;C;X;f;chi;projected;coord;old;new;p;triangle;left_beta;right_beta].

Local Lemma coherent_template : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 45). vm_compute. reflexivity. Qed.

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof.
  apply (run_sound [] 70 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma post_chi_coordinate_substitution ρ W U B C k q h t beta :
  sub ρ (post_chi_coordinate W U B C k q h t beta) =
  post_chi_coordinate (sub ρ W) (sub ρ U) (sub ρ B) (sub ρ C) (sub ρ k) (sub ρ q)
    (sub ρ h) (sub ρ t) (sub ρ beta).
Proof.
  unfold post_chi_coordinate, ChiRightCoordinatePostcomposition.reassociate, PullbackEndpointProjectionPasting.post_path.
  rewrite ChiProjectedPullbackReturn.chain_substitution,
    PullbackConeBaseNaturality.unary_post_path_substitution, reverse_map_equality_substitution,
    !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Local Lemma projection_type_substitution ρ W J H C X f chi projected coord old new p triangle left_beta right_beta :
  sub_ty ρ (chi_base_triangle_postcomposition_type W J H C X f chi projected coord old new p triangle left_beta right_beta) =
  chi_base_triangle_postcomposition_type (sub ρ W) (sub ρ J) (sub ρ H) (sub ρ C) (sub ρ X)
    (sub ρ f) (sub ρ chi) (sub ρ projected) (sub ρ coord) (sub ρ old) (sub ρ new) (sub ρ p)
    (sub ρ triangle) (sub ρ left_beta) (sub ρ right_beta).
Proof.
  unfold chi_base_triangle_postcomposition_type, posted_path, left_post, right_post, coordinate_path,
    PullbackEndpointProjectionPasting.post_path, start, source, new_coord, reassociated, old_coord, on_H.
  rewrite subst_eqq, ChiProjectedPullbackReturn.chain_substitution,
    PullbackConeBaseNaturality.unary_post_path_substitution, !ChiBaseTriangleProjection.chi_base_triangle_pasting_substitution,
    !post_chi_coordinate_substitution, !subst_assoc3, !subst_thenm.
  reflexivity.
Qed.

Theorem chi_base_triangle_postcomposition_typed Σ Γ W J H C X f chi projected coord old new p
  triangle left_beta right_beta :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W J)) -> derivable Σ (j_tm Γ chi (mapT J H)) ->
  derivable Σ (j_tm Γ projected (mapT W H)) -> derivable Σ (j_tm Γ coord (mapT H C)) ->
  derivable Σ (j_tm Γ old (mapT J C)) -> derivable Σ (j_tm Γ new (mapT W C)) ->
  derivable Σ (j_tm Γ p (mapT C X)) ->
  derivable Σ (j_tm Γ triangle (eqm W H (thenm W J H f chi) projected)) ->
  derivable Σ (j_tm Γ left_beta (eqm J C (thenm J H C chi coord) old)) ->
  derivable Σ (j_tm Γ right_beta (eqm W C (thenm W H C projected coord) new)) ->
  derivable Σ (j_tm Γ (chi_base_triangle_postcomposition W J H C X f chi projected coord old new p triangle left_beta right_beta)
    (chi_base_triangle_postcomposition_type W J H C X f chi projected coord old new p triangle left_beta right_beta)).
Proof.
  intros Wt Jt Ht Ct Xt ft chit projected_t coord_t old_t new_t pt triangle_t left_beta_t right_beta_t.
  set (args := [W;J;H;C;X;f;chi;projected;coord;old;new;p;triangle;left_beta;right_beta]).
  pose proof (derivable_registry_extension [] Σ _ formed) as template.
  assert (instance : (lower_ty (length parameters) goal)[^rev args] =
    chi_base_triangle_postcomposition_type W J H C X f chi projected coord old new p triangle left_beta right_beta).
  { change (length parameters) with (length args).
    rewrite template_lower_instance. unfold goal.
    rewrite projection_type_substitution. reflexivity. }
  rewrite <- instance. unfold chi_base_triangle_postcomposition, gencoh. fold args.
  apply reflexivity_apply_coherence; [exact template|exact coherent_template|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ template)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
