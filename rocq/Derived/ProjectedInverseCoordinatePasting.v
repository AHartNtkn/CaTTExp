(* Project an inverse square followed by the triangle defining its supplied coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  EndpointPathNormalForms GenericTemplateInstantiation InverseReadback LastRelativeMapEquationSyntax
  PasteSubstitution SelfPullDataSubstitution Presupposition PullbackConeBaseNaturality PullbackEndpointProjectionPasting RunSound
  SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection ChiProjectedPullbackReturn RelativeMapPathEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Pasting.
Context (W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r : tm).
Local Definition i_l := thenm W J D i l.
Local Definition l_h := thenm J D R l h.
Local Definition i_lh := thenm W J R i l_h.
Local Definition il_h := thenm W D R i_l h.
Local Definition assoc := reverse_map_equality W R il_h i_lh (assoc3 W J D R i l h).
Local Definition n_h := thenm W D R n h.
Local Definition posted := post W D R h i_l n square.
Local Definition path := cylinder_endpoint_chain W R il_h n_h right posted triangle.
Local Definition tail :=
  cylinder_endpoint_chain W R i_lh n_h right
    (cylinder_endpoint_chain W R i_lh il_h n_h assoc posted) triangle.
Local Definition start := thenm W R C i_lh p.
Local Definition called := thenm W R C il_h p.
Local Definition target := thenm W R C right p.
Local Definition reduced := thenm W D C i_l q.
Local Definition nested := thenm W D C i_l (thenm D R C h p).
Local Definition source_path :=
  cylinder_endpoint_chain W C reduced called z
    (cylinder_endpoint_chain W C reduced nested called
      (reverse_map_equality W C nested reduced (wh W D C i_l (thenm D R C h p) q beta_h))
      (reverse_map_equality W C called nested (assoc3 W D R C i_l h p)))
    (cylinder_endpoint_chain W C called target z (post W R C p il_h right path) beta_r).
Local Definition edge :=
  relative_map_equation_right J D R C l p h y q beta_h beta_l.
Local Definition canonical_middle := thenm W J C i (thenm J R C l_h p).
Local Definition canonical_end := thenm W J C i y.
Local Definition common :=
  cylinder_endpoint_chain W C start canonical_middle canonical_end
    (assoc3 W J R C i l_h p) (wh W J C i (thenm J R C l_h p) y edge).
Local Definition lengthening :=
  cylinder_endpoint_chain W C canonical_end reduced z
    (cylinder_endpoint_chain W C canonical_end (thenm W J C i (thenm J D C l q)) reduced
      (reverse_map_equality W C (thenm W J C i (thenm J D C l q)) canonical_end
        (wh W J C i (thenm J D C l q) y beta_l))
      (reverse_map_equality W C reduced (thenm W J C i (thenm J D C l q)) (assoc3 W J D C i l q))) source_path.
Definition projected_inverse_associator_type :=
  eqq W C start z
    (cylinder_endpoint_chain W C start target z (post W R C p i_lh right tail) beta_r)
    (cylinder_endpoint_chain W C start canonical_end z common lengthening).
End Pasting.

Local Definition parameters :=
  [star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3);mapT (v 3) (v 4);mapT (v 2) (v 4);
   mapT (v 0) (v 2);mapT (v 0) (v 3);mapT (v 1) (v 4);mapT (v 0) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 10);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 10) (v 7)) (v 11);
   eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 9)) (v 12);
   eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 7) (v 8)) (v 9);
   eqm (v 0) (v 4) (thenm (v 0) (v 3) (v 4) (v 11) (v 8)) (v 13)].
Local Definition goal := projected_inverse_associator_type
  (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
  (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18).
Definition projected_inverse_associator W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r :=
  gencoh parameters goal [W;J;D;R;C;i;l;h;p;q;n;right;y;z;square;triangle;beta_l;beta_h;beta_r].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma frame_formed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 80 [] _ empty). vm_compute. reflexivity. Qed.
Local Lemma goal_formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 65 85 _ _ frame_formed). vm_compute. reflexivity. Qed.
Local Lemma goal_coherent : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 125). vm_compute. reflexivity. Qed.

Theorem projected_inverse_associator_typed Σ Γ W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ i (mapT W J)) -> derivable Σ (j_tm Γ l (mapT J D)) ->
  derivable Σ (j_tm Γ h (mapT D R)) -> derivable Σ (j_tm Γ p (mapT R C)) ->
  derivable Σ (j_tm Γ q (mapT D C)) -> derivable Σ (j_tm Γ n (mapT W D)) ->
  derivable Σ (j_tm Γ right (mapT W R)) -> derivable Σ (j_tm Γ y (mapT J C)) ->
  derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ square (eqm W D (thenm W J D i l) n)) ->
  derivable Σ (j_tm Γ triangle (eqm W R (thenm W D R n h) right)) ->
  derivable Σ (j_tm Γ beta_l (eqm J C (thenm J D C l q) y)) ->
  derivable Σ (j_tm Γ beta_h (eqm D C (thenm D R C h p) q)) ->
  derivable Σ (j_tm Γ beta_r (eqm W C (thenm W R C right p) z)) ->
  derivable Σ (j_tm Γ (projected_inverse_associator W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r)
    (projected_inverse_associator_type W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r)).
Proof.
  intros Wt Jt Dt Rt Ct it lt ht pt qt nt right_t yt zt square_t triangle_t beta_lt beta_ht beta_rt.
  set (F := tel_ctx parameters).
  set (A := lower_ty (length parameters) goal).
  set (args := [W;J;D;R;C;i;l;h;p;q;n;right;y;z;square;triangle;beta_l;beta_h;beta_r]).
  assert (instance : A[^rev args] =
    projected_inverse_associator_type W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r).
  { unfold A. change (length parameters) with (length args).
    rewrite template_lower_instance.
    unfold goal, projected_inverse_associator_type, tail, assoc, posted, path, source_path, common,
      lengthening, edge, relative_map_equation_right, start, called, target, reduced, nested,
      canonical_middle, canonical_end, i_l, i_lh, il_h, n_h, l_h, three_endpoint_paths.
    rewrite subst_eqq, !ChiProjectedPullbackReturn.chain_substitution, ?subst_glue, ?subst_mH.
    cbn [sub_args map]. unfold post.
    rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !reverse_map_equality_substitution,
      !subst_wh, !subst_assoc3, !subst_thenm. reflexivity. }
  rewrite <- instance. change (derivable Σ (j_tm Γ (coh F A (rev args)) (A[^rev args]))).
  pose proof (derivable_registry_extension [] Σ _ goal_formed) as formed.
  apply reflexivity_apply_coherence; [exact formed|exact goal_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args. cbn [rev app].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

From CaTTExp.Facts Require Import InverseBaseReturnPasting PullbackConeComparison ProductProjectionTyping
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping TransportFamilyValueTyping ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ProjectedInverseCoordinateCancellation.

Local Opaque glue thenm postc wh reverse_map_equality assoc3.
Section Coordinate.
Context (W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r beta_i comparison : tm).
Local Abbreviation origin := (i_l W J D i l).
Local Abbreviation lh := (l_h J D R l h).
Local Abbreviation a := (start W J D R C i l h p).
Local Abbreviation b := (canonical_middle W J D R C i l h p).
Local Abbreviation c := (canonical_end W J C i y).
Local Abbreviation d := (thenm W J C i (thenm J D C l q)).
Local Abbreviation e := (reduced W J D C i l q).
Local Definition raw := relative_map_equation_left W J R C i p right lh z beta_r
  (tail W J D R i l h n right square triangle).
Local Definition extracted := inverse_base_return_from_projected W D R C origin n h right p q z square triangle beta_h beta_r.
Local Definition replaced := inverse_base_return_from_agreement W D R C origin n h right p q z square triangle beta_h beta_r.
Local Definition beta_origin :=
  three_endpoint_paths W C z c d e beta_i (wh W J C i (thenm J D C l q) y beta_l) (assoc3 W J D C i l q).
Local Definition beta_n := chi_base_triangle_pasting W D R C n h right p q z triangle beta_h beta_r.
Local Definition alpha := assoc3 W J R C i lh p.
Local Definition gamma := wh W J C i (thenm J R C lh p) y (edge J D R C l h p q y beta_l beta_h).
Local Definition eta := wh W J C i (thenm J D C l q) y beta_l.
Local Definition theta := assoc3 W J D C i l q.
Local Definition rebased :=
  PullbackConeComparison.square_chain W C e z extracted replaced beta_origin
    (inverse_base_return_pasting W D R C origin n h right p q z square triangle beta_h beta_r) comparison.

Definition projected_inverse_coordinate_pasting :=
  inverse_coordinate_posting W C a b c d e z alpha gamma eta theta beta_i raw extracted
    (projected_inverse_associator W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r) rebased.
Definition projected_inverse_coordinate_pasting_type :=
  relative_map_equation_naturality_type W J R C i p right lh z y beta_r
    (edge J D R C l h p q y beta_l beta_h) (tail W J D R i l h n right square triangle) beta_i.

Theorem projected_inverse_coordinate_pasting_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ i (mapT W J)) -> derivable Σ (j_tm Γ l (mapT J D)) ->
  derivable Σ (j_tm Γ h (mapT D R)) -> derivable Σ (j_tm Γ p (mapT R C)) ->
  derivable Σ (j_tm Γ q (mapT D C)) -> derivable Σ (j_tm Γ n (mapT W D)) ->
  derivable Σ (j_tm Γ right (mapT W R)) -> derivable Σ (j_tm Γ y (mapT J C)) ->
  derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ square (eqm W D origin n)) ->
  derivable Σ (j_tm Γ triangle (eqm W R (thenm W D R n h) right)) ->
  derivable Σ (j_tm Γ beta_l (eqm J C (thenm J D C l q) y)) ->
  derivable Σ (j_tm Γ beta_h (eqm D C (thenm D R C h p) q)) ->
  derivable Σ (j_tm Γ beta_r (eqm W C (thenm W R C right p) z)) ->
  derivable Σ (j_tm Γ beta_i (eqm W C c z)) ->
  derivable Σ (j_tm Γ comparison (map_path_projection_type W D C q origin n z beta_origin beta_n square)) ->
  derivable Σ (j_tm Γ projected_inverse_coordinate_pasting projected_inverse_coordinate_pasting_type).
Proof.
  intros registry Wt Jt Dt Rt Ct it lt ht pt qt nt right_t yt zt square_t triangle_t beta_lt beta_ht beta_rt beta_it compare_t.
  pose proof (projected_inverse_associator_typed Σ Γ W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r
    Wt Jt Dt Rt Ct it lt ht pt qt nt right_t yt zt square_t triangle_t beta_lt beta_ht beta_rt) as associate.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Dt it lt) as origin_t.
  pose proof (inverse_base_return_pasting_typed Σ Γ W D R C origin n h right p q z square triangle beta_h beta_r
    Wt Dt Rt Ct origin_t nt ht right_t pt qt zt square_t triangle_t beta_ht beta_rt) as reduced_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Dt Ct origin_t qt) as et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry reduced_t)) as reduced_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ reduced_type) as (_ & extracted_t & replaced_t & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare_t)) as compare_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compare_type) as (_ & _ & beta_origin_t & _).
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W C e z extracted replaced beta_origin _ _
    Wt Ct et zt extracted_t replaced_t beta_origin_t reduced_t compare_t) as reduction.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry associate)) as assoc_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ assoc_type) as (_ & raw_t & _ & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry raw_t)) as raw_type.
  apply typed_cell_endpoints in raw_type as [atype _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Dt Rt lt ht) as lh_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Rt Ct lh_t pt) as lp_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Dt Ct lt qt) as lq_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Ct it lp_t) as bt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Ct it yt) as ct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Ct it lq_t) as dt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Rt Ct it lh_t pt) as alpha_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Dt Ct it lt qt) as theta_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry Wt Jt Ct it lq_t yt beta_lt) as eta_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Jt Dt Rt Ct lt ht pt) as edge_assoc_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Rt Ct ht pt) as hp_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Dt Ct lt hp_t) as edge_middle_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry Jt Dt Ct lt hp_t qt beta_ht) as edge_wh_t.
  pose proof (three_endpoint_paths_typed Σ Γ J C y (thenm J D C l q) (thenm J D C l (thenm D R C h p))
    (thenm J R C lh p) beta_l _ _ Jt Ct yt lq_t edge_middle_t lp_t beta_lt edge_wh_t edge_assoc_t) as edge_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry Wt Jt Ct it lp_t yt edge_t) as gamma_t.
  change (derivable Σ (j_tm Γ (projected_inverse_associator W J D R C i l h p q n right y z square triangle beta_l beta_h beta_r) (inverse_coordinate_posting_input W C a b c d e z alpha gamma eta theta raw extracted))) in associate.
  change (derivable Σ (j_tm Γ rebased (inverse_coordinate_posting_reduction W C c d e z eta theta beta_i extracted))) in reduction.
  pose proof (inverse_coordinate_posting_typed Σ Γ W C a b c d e z alpha gamma eta theta beta_i raw extracted _ _
    Wt Ct atype bt ct dt et zt alpha_t gamma_t eta_t theta_t beta_it raw_t extracted_t associate reduction) as done.
  exact done.
Qed.
End Coordinate.
