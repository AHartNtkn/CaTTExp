(* Match a return of a posted arrow with the post of the original moved arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  DirectedArrowEquality DirectedArrowRebasePasting DirectedEndpointTransportLaws DirectedLiftTransportComposition
  FibrationUnaryWhiskering LiftArrowTransformEquations ProductProjectionTyping PullbackLiftTotalArrow
  RestrictedLiftProjection SelfPullSupportingCoherences SphereBridgeTyping UnaryLiftPathAlgebra UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition.
Local Opaque thenm postc glue pre PullbackLiftTotalArrow.move_lift_leg.
Section Bridge.
Context (v : sign) (s : side) (W H U X f p a b A B l r below arrow comparison : tm).
Local Abbreviation pre0 := (pre_lift_cell v s W H U f a b below).
Local Abbreviation post0 := (post_lift_cell v s H U X a b below p).
Local Definition pre k := thenm W H U f k.
Local Definition on k := thenm W U X k p.
Local Definition nested k := thenm W H X f (thenm H U X k p).
Local Definition flat k := on (pre k).
Local Definition assoc k := assoc3 W H U X f k p.
Local Definition via k old beta := post_chi_coordinate W H U X f k p old beta.
Local Definition posted k old beta := term (postc (Cel (Hm W U (pre k) old) beta) X p).
Local Definition arrow1 := post_lift_cell v s W U X (pre a) (pre b) pre0 p.
Local Definition arrow2 := pre_lift_cell v s W H X f (thenm H U X a p) (thenm H U X b p) post0.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition returned_on_nested := move (on A) (on B) (nested a) (nested b) (via a A l) (via b B r)
  (post_lift_cell v s W U X A B arrow p).
Local Definition moved_tail := move (nested a) (nested b) (flat a) (flat b) (assoc a) (assoc b).
Local Definition posted_original := post_lift_cell v s W U X A B arrow p.
Local Definition left_path := cylinder_endpoint_chain W X (flat a) (nested a) (on A) (assoc a) (via a A l).
Local Definition right_path := cylinder_endpoint_chain W X (flat b) (nested b) (on B) (assoc b) (via b B r).
Local Definition normalized := move (on A) (on B) (flat a) (flat b) (posted a A l) (posted b B r) posted_original.
Local Definition chained := move (on A) (on B) (flat a) (flat b) left_path right_path posted_original.
Local Definition seq := RestrictedLiftProjection.eq_chain v s W X (flat a) (flat b).
Local Definition first := lift_arrow_whiskering_interchange v s W H U X f a b below p.
Local Definition second := lift_transport_arrow_equation v s W X (nested a) (nested b) (flat a) (flat b)
  (assoc a) (assoc b) arrow2 returned_on_nested comparison.
Local Definition third := lift_endpoint_transport_composition v s W X (on A) (on B) (nested a) (nested b)
  (flat a) (flat b) posted_original (via a A l) (via b B r) (assoc a) (assoc b).
Local Definition fourth :=
  directed_endpoint_transport_congruence v s W X (on A) (on B) (flat a) (flat b)
    left_path right_path (posted a A l) (posted b B r) posted_original posted_original
    (unary_path_cancel_head W X (flat a) (nested a) (on A) (assoc a) (posted a A l))
    (unary_path_cancel_head W X (flat b) (nested b) (on B) (assoc b) (posted b B r))
    (reflT (arrv v s W X (on A) (on B)) posted_original).
Local Definition after := post_lift_cell v s W U X (pre a) (pre b)
  (PullbackLiftTotalArrow.move_lift_leg v s W U A B (pre a) (pre b) l r arrow) p.
Local Definition fifth := lift_moved_arrow_postcomposition v s W U X A B (pre a) (pre b) l r arrow p.

Definition posted_lift_return_bridge :=
  seq arrow1 normalized after
    (seq arrow1 chained normalized (seq arrow1 (moved_tail returned_on_nested) chained
      (seq arrow1 (moved_tail arrow2) (moved_tail returned_on_nested) first second) third) fourth)
    (directed_arrow_equality_reverse v s W X (flat a) (flat b) after normalized fifth).
Definition posted_lift_return_bridge_type := eqT (arrv v s W X (flat a) (flat b)) arrow1 after.

Theorem posted_lift_return_bridge_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ p (mapT U X)) ->
  derivable Σ (j_tm Γ a (mapT H U)) -> derivable Σ (j_tm Γ b (mapT H U)) ->
  derivable Σ (j_tm Γ A (mapT W U)) -> derivable Σ (j_tm Γ B (mapT W U)) ->
  derivable Σ (j_tm Γ l (eqm W U (pre a) A)) -> derivable Σ (j_tm Γ r (eqm W U (pre b) B)) ->
  derivable Σ (j_tm Γ below (arrv v s H U a b)) -> derivable Σ (j_tm Γ arrow (arrv v s W U A B)) ->
  derivable Σ (j_tm Γ comparison (eqT (arrv v s W X (nested a) (nested b)) arrow2 returned_on_nested)) ->
  derivable Σ (j_tm Γ posted_lift_return_bridge posted_lift_return_bridge_type).
Proof.
  intros registry Wt Ht Ut Xt ft pt atype btype At Bt lt rt below_t arrow_t compare_t.
  pose proof (fun x xt => thenm_typed Σ Γ H U X x p Ht Ut Xt xt pt) as on_H.
  pose proof (fun x xt => thenm_typed Σ Γ W H U f x Wt Ht Ut ft xt) as pre_t.
  pose proof (fun x xt => thenm_typed Σ Γ W U X x p Wt Ut Xt xt pt) as on_W.
  pose proof (fun x xt => thenm_typed Σ Γ W H X f (thenm H U X x p) Wt Ht Xt ft (on_H x xt)) as nest_t.
  pose proof (fun x xt => assoc3_typed Σ Γ W H U X f x p Wt Ht Ut Xt ft xt pt) as assoc_t.
  pose proof (fun x xt old old_t beta beta_t =>
    sphere_post_equation_typed Σ Γ W U X (pre x) old beta p registry Wt Ut Xt (pre_t x xt) old_t beta_t pt) as posting_t.
  pose proof (posting_t a atype A At l lt) as pl.
  pose proof (posting_t b btype B Bt r rt) as pr.
  pose proof (on_W _ (pre_t a atype)) as flat_at.
  pose proof (on_W _ (pre_t b btype)) as flat_bt.
  pose proof (on_W A At) as on_At.
  pose proof (on_W B Bt) as on_Bt.
  pose proof (reverse_map_equality_typed Σ Γ W X (flat a) (nested a) (assoc a) Wt Xt flat_at (nest_t a atype)
    (assoc_t a atype)) as rev_a.
  pose proof (reverse_map_equality_typed Σ Γ W X (flat b) (nested b) (assoc b) Wt Xt flat_bt (nest_t b btype)
    (assoc_t b btype)) as rev_b.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X (nested a) (flat a) (on A) _ _ Wt Xt
    (nest_t a atype) flat_at on_At rev_a pl) as via_l.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X (nested b) (flat b) (on B) _ _ Wt Xt
    (nest_t b btype) flat_bt on_Bt rev_b pr) as via_r.
  pose proof (post_lift_cell_typed Σ Γ v s W U X A B arrow p registry Wt Ut Xt At Bt arrow_t pt) as poste.
  pose proof (lift_arrow_whiskering_interchange_typed Σ Γ v s W H U X f a b below p Wt Ht Ut Xt ft atype btype below_t pt) as first_t.
  rewrite lift_arrow_whiskering_interchange_shape in first_t.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X (nested a) (nested b) (flat a) (flat b)
    (assoc a) (assoc b) arrow2 returned_on_nested comparison registry Wt Xt (nest_t a atype) (nest_t b btype)
    flat_at flat_bt (assoc_t a atype) (assoc_t b btype) compare_t) as second_t.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W X (on A) (on B) (nested a) (nested b)
    (flat a) (flat b) posted_original (via a A l) (via b B r) (assoc a) (assoc b)
    Wt Xt on_At on_Bt (nest_t a atype) (nest_t b btype) flat_at flat_bt poste via_l via_r
    (assoc_t a atype) (assoc_t b btype)) as third_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X (flat a) (nested a) (on A) (assoc a) (via a A l)
    Wt Xt flat_at (nest_t a atype) on_At (assoc_t a atype) via_l) as path_l.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X (flat b) (nested b) (on B) (assoc b) (via b B r)
    Wt Xt flat_bt (nest_t b btype) on_Bt (assoc_t b btype) via_r) as path_r.
  pose proof (unary_path_cancel_head_typed Σ Γ W X (flat a) (nested a) (on A) (assoc a) (posted a A l)
    Wt Xt flat_at (nest_t a atype) on_At (assoc_t a atype) pl) as cancel_l.
  pose proof (unary_path_cancel_head_typed Σ Γ W X (flat b) (nested b) (on B) (assoc b) (posted b B r)
    Wt Xt flat_bt (nest_t b btype) on_Bt (assoc_t b btype) pr) as cancel_r.
  pose proof (directed_arrow_refl_typed Σ Γ v s W X (on A) (on B) posted_original registry poste) as keep.
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W X (on A) (on B) (flat a) (flat b)
    left_path right_path (posted a A l) (posted b B r) posted_original posted_original _ _ _
    Wt Xt on_At on_Bt flat_at flat_bt path_l path_r pl pr poste poste cancel_l cancel_r keep) as fourth_t.
  pose proof (lift_moved_arrow_postcomposition_typed Σ Γ v s W U X A B (pre a) (pre b) l r arrow p
    Wt Ut Xt At Bt (pre_t a atype) (pre_t b btype) lt rt arrow_t pt) as fifth_t.
  change (derivable Σ (j_tm Γ fifth (eqT (arrv v s W X (flat a) (flat b)) after normalized))) in fifth_t.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W X (flat a) (flat b) after normalized fifth
    registry Wt Xt flat_at flat_bt fifth_t) as last_t.
  pose proof (fun x y z p0 p1 => RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (flat a) (flat b)
    x y z p0 p1 registry Wt Xt flat_at flat_bt) as chain_t.
  pose proof (chain_t arrow1 (moved_tail arrow2) (moved_tail returned_on_nested) first second first_t second_t) as ab.
  pose proof (chain_t arrow1 (moved_tail returned_on_nested) chained _ third ab third_t) as abc.
  pose proof (chain_t arrow1 chained normalized _ fourth abc fourth_t) as abcd.
  exact (chain_t arrow1 normalized after _ _ abcd last_t).
Qed.
End Bridge.
