(* Read coordinates after taking the inverse of a projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  DiagonalIdentitySquare ProductProjectionTyping SelfPullCellCoherences SelfPullSupportingCoherences
  SphereBridgeTyping UnaryArrowTransport.

Section Readback.
Context (Q H X proj inv coord actual section_path readback : tm).
Local Definition start := thenm H Q X inv actual.
Local Definition first := thenm H Q X inv (thenm Q H X proj coord).
Local Definition second := thenm H H X (thenm H Q H inv proj) coord.
Local Definition finish := thenm H H X (id_ob H) coord.
Local Definition h0 := wh H Q X inv actual (thenm Q H X proj coord) readback.
Local Definition h1 := reverse_map_equality H X second first (assoc3 H Q H X inv proj coord).
Local Definition h2 := term (postc (Cel (Hm H H (thenm H Q H inv proj) (id_ob H)) section_path) X coord).
Local Definition h3 := unit_l H X coord.
Local Definition chain := cylinder_endpoint_chain H X.
Definition inverse_readback :=
  chain start second coord (chain start first second h0 h1) (chain second finish coord h2 h3).

Theorem inverse_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ Q star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ proj (mapT Q H)) -> derivable Σ (j_tm Γ inv (mapT H Q)) ->
  derivable Σ (j_tm Γ coord (mapT H X)) -> derivable Σ (j_tm Γ actual (mapT Q X)) ->
  derivable Σ (j_tm Γ section_path (eqm H H (thenm H Q H inv proj) (id_ob H))) ->
  derivable Σ (j_tm Γ readback (eqm Q X actual (thenm Q H X proj coord))) ->
  derivable Σ (j_tm Γ inverse_readback (eqm H X start coord)).
Proof.
  intros reg Qt Ht Xt pt it ct atype st rt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Xt it atype) as start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Qt Ht Xt pt ct) as expected_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Xt it expected_t) as first_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Ht it pt) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Ht Xt composite_t ct) as second_t.
  pose proof (object_identity_typed _ _ _ Ht) as id_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Ht Xt id_t ct) as finish_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Ht Qt Xt it atype expected_t rt) as e0.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Ht Qt Ht Xt it pt ct) as assoc.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Ht Xt second_t first_t assoc) as e1.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Ht Ht Xt composite_t id_t st ct) as e2.
  pose proof (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ reg Ht Xt ct) as e3.
  unfold inverse_readback, chain.
  repeat (apply cylinder_endpoint_chain_typed; try assumption).
Qed.
End Readback.

Section Projected.
Context (W H Q J X f inv g j k target align target_beta : tm).
Local Definition f_inv := thenm W H Q f inv.
Local Definition q := thenm W Q J f_inv g.
Local Definition g_j := thenm Q J X g j.
Local Definition projected_start := thenm W J X q j.
Local Definition projected_first := thenm W Q X f_inv g_j.
Local Definition projected_second := thenm W H X f (thenm H Q X inv g_j).
Local Definition projected_finish := thenm W H X f k.
Local Definition projected_chain := cylinder_endpoint_chain W X.
Definition inverse_projected_readback :=
  projected_chain projected_start projected_second target
    (projected_chain projected_start projected_first projected_second (assoc3 W Q J X f_inv g j) (assoc3 W H Q X f inv g_j))
    (projected_chain projected_second projected_finish target (wh W H X f (thenm H Q X inv g_j) k align) target_beta).

Theorem inverse_projected_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ Q star) ->
  derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ inv (mapT H Q)) ->
  derivable Σ (j_tm Γ g (mapT Q J)) -> derivable Σ (j_tm Γ j (mapT J X)) ->
  derivable Σ (j_tm Γ k (mapT H X)) -> derivable Σ (j_tm Γ target (mapT W X)) ->
  derivable Σ (j_tm Γ align (eqm H X (thenm H Q X inv g_j) k)) ->
  derivable Σ (j_tm Γ target_beta (eqm W X projected_finish target)) ->
  derivable Σ (j_tm Γ inverse_projected_readback (eqm W X projected_start target)).
Proof.
  intros reg Wt Ht Qt Jt Xt ft it gt jt kt tt aln bet.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Qt ft it) as f_inv_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Qt Jt f_inv_type gt) as qt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Qt Jt Xt gt jt) as gjt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Xt it gjt) as igt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Xt qt jt) as startt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Qt Xt f_inv_type gjt) as firstt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Xt ft igt) as secondt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Xt ft kt) as finisht.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Qt Jt Xt f_inv_type gt jt) as a1.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Ht Qt Xt ft it gjt) as a2.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Ht Xt ft igt kt aln) as a3.
  unfold inverse_projected_readback, projected_chain.
  repeat (apply cylinder_endpoint_chain_typed; try assumption).
Qed.
End Projected.

Section BaseTriangle.
Context (W J H B f chi projected base at_left at_right triangle left_beta right_beta : tm).
Local Definition fchi := thenm W J H f chi.
Local Definition chi_base := thenm J H B chi base.
Local Definition projected_base := thenm W H B projected base.
Local Definition comp_base := thenm W H B fchi base.
Local Definition assoc_base := thenm W J B f chi_base.
Local Definition left := thenm W J B f at_left.
Local Definition assoc := reverse_map_equality W B comp_base assoc_base (assoc3 W J H B f chi base).
Local Definition in_left := wh W J B f chi_base at_left left_beta.
Local Definition over_triangle := term (postc (Cel (Hm W H fchi projected) triangle) B base).
Local Definition base_chain := cylinder_endpoint_chain W B.

Definition chi_base_triangle_pasting :=
  base_chain left comp_base at_right
    (base_chain left assoc_base comp_base (reverse_map_equality W B assoc_base left in_left) assoc)
    (base_chain comp_base projected_base at_right over_triangle right_beta).

Theorem chi_base_triangle_pasting_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ f (mapT W J)) -> derivable Σ (j_tm Γ chi (mapT J H)) ->
  derivable Σ (j_tm Γ projected (mapT W H)) -> derivable Σ (j_tm Γ base (mapT H B)) ->
  derivable Σ (j_tm Γ at_left (mapT J B)) -> derivable Σ (j_tm Γ at_right (mapT W B)) ->
  derivable Σ (j_tm Γ triangle (eqm W H fchi projected)) ->
  derivable Σ (j_tm Γ left_beta (eqm J B chi_base at_left)) ->
  derivable Σ (j_tm Γ right_beta (eqm W B projected_base at_right)) ->
  derivable Σ (j_tm Γ chi_base_triangle_pasting (eqm W B left at_right)).
Proof.
  intros checked Wt Jt Ht Bt ft ct pt bt lt rt tr lb rb.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Ht ft ct) as fct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Jt Ht Bt ct bt) as cbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Bt pt bt) as pbt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Bt fct bt) as comp.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Bt ft cbt) as reassoc.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Bt ft lt) as leftt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Jt Ht Bt ft ct bt) as atype.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Bt comp reassoc atype) as atype'.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked Wt Jt Bt ft cbt lt lb) as left_beta'.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Wt Bt reassoc leftt left_beta') as left_beta''.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Ht Bt fct pt tr bt) as step.
  unfold chi_base_triangle_pasting, base_chain.
  repeat (apply cylinder_endpoint_chain_typed; try assumption).
Qed.
End BaseTriangle.
