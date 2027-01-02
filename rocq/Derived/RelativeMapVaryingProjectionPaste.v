(* Follow a varying-target projection square with a fixed-target square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  PullbackConeComparison PullbackEndpointProjectionPasting ProductProjectionTyping SphereBridgeTyping UnaryPathAlgebra UnaryPostPathChain.
From CaTTExp.Derived Require Import RelativeMapPathEquations RelativeMapVaryingProjection.

Local Opaque thenm postc glue.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Section Paste.
Context (W R V p f0 f1 f2 z0 z1 e0 e1 e2 h k q s t : tm).
Local Definition a := thenm W R V f0 p.
Local Definition b := thenm W R V f1 p.
Local Definition c := thenm W R V f2 p.
Local Definition post_h := post W R V p f0 f1 h.
Local Definition post_k := post W R V p f1 f2 k.
Local Definition composed := cylinder_endpoint_chain W R f0 f1 f2 h k.
Local Definition post_composed := post W R V p f0 f2 composed.
Local Definition post_word := cylinder_endpoint_chain W V a b c post_h post_k.
Local Definition chain := cylinder_endpoint_chain W V.
Local Definition begin := chain a c z1 post_composed e2.
Local Definition grouped := chain a c z1 post_word e2.
Local Definition split := chain a b z1 post_h (chain b c z1 post_k e2).
Local Definition reduced := chain a b z1 post_h e1.
Local Definition finish := chain a z0 z1 e0 q.
Local Definition step0 := unary_path_head_congruence W V a c z1 post_composed post_word e2
  (unary_post_path_chain W R V f0 f1 f2 p h k).
Local Definition step1 := unary_path_associativity W V a b c z1 post_h post_k e2.
Local Definition step2 := unary_path_tail_congruence W V a b z1 post_h (chain b c z1 post_k e2) e1 t.
Local Definition compare := PullbackConeComparison.square_chain W V a z1.
Definition map_varying_projection_paste :=
  compare begin split finish (compare begin grouped split step0 step1) (compare split reduced finish step2 s).

Theorem map_varying_projection_paste_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ R star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ p (mapT R V)) ->
  derivable Σ (j_tm Γ f0 (mapT W R)) -> derivable Σ (j_tm Γ f1 (mapT W R)) ->
  derivable Σ (j_tm Γ f2 (mapT W R)) ->
  derivable Σ (j_tm Γ z0 (mapT W V)) -> derivable Σ (j_tm Γ z1 (mapT W V)) ->
  derivable Σ (j_tm Γ e0 (eqm W V a z0)) -> derivable Σ (j_tm Γ e1 (eqm W V b z1)) ->
  derivable Σ (j_tm Γ e2 (eqm W V c z1)) ->
  derivable Σ (j_tm Γ h (eqm W R f0 f1)) -> derivable Σ (j_tm Γ k (eqm W R f1 f2)) ->
  derivable Σ (j_tm Γ q (eqm W V z0 z1)) ->
  derivable Σ (j_tm Γ s (map_varying_projection_type W R V p f0 f1 z0 z1 e0 e1 h q)) ->
  derivable Σ (j_tm Γ t (map_path_projection_type W R V p f1 f2 z1 e1 e2 k)) ->
  derivable Σ (j_tm Γ map_varying_projection_paste
    (map_varying_projection_type W R V p f0 f2 z0 z1 e0 e2 composed q)).
Proof.
  intros reg Wt Rt Vt pt f0t f1t f2t z0t z1t e0t e1t e2t ht kt qt st tt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Rt Vt f0t pt) as atype.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Rt Vt f1t pt) as btype.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Rt Vt f2t pt) as ctype.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Rt Vt f0t f1t ht pt) as post_ht.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Rt Vt f1t f2t kt pt) as post_kt.
  pose proof (cylinder_endpoint_chain_typed _ _ W R _ _ _ _ _ Wt Rt f0t f1t f2t ht kt) as composed_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Rt Vt f0t f2t composed_t pt) as post_composed_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype btype ctype post_ht post_kt) as post_word_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype ctype z1t post_composed_t e2t) as begin_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype ctype z1t post_word_t e2t) as grouped_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt btype ctype z1t post_kt e2t) as tail_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype btype z1t post_ht tail_t) as split_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype btype z1t post_ht e1t) as reduced_t.
  pose proof (cylinder_endpoint_chain_typed _ _ W V _ _ _ _ _ Wt Vt atype z0t z1t e0t qt) as finish_t.
  pose proof (unary_post_path_chain_typed Σ Γ W R V f0 f1 f2 p h k Wt Rt Vt f0t f1t f2t pt ht kt) as post_chain_t.
  pose proof (unary_path_head_congruence_typed Σ Γ W V a c z1 post_composed post_word e2 _
    Wt Vt atype ctype z1t post_composed_t post_word_t e2t post_chain_t) as step0t.
  pose proof (unary_path_associativity_typed Σ Γ W V a b c z1 post_h post_k e2
    Wt Vt atype btype ctype z1t post_ht post_kt e2t) as step1t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W V a b z1 post_h _ e1 t
    Wt Vt atype btype z1t post_ht tail_t e1t tt) as step2t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W V a z1 _ _ _ _ _
    Wt Vt atype z1t begin_t grouped_t split_t step0t step1t) as first_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W V a z1 _ _ _ _ _
    Wt Vt atype z1t split_t reduced_t finish_t step2t st) as second_t.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W V a z1 _ _ _ _ _
    Wt Vt atype z1t begin_t split_t finish_t first_t second_t).
Qed.
End Paste.
