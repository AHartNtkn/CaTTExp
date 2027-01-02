(* Compare two posted canonical cylinders using a path of their posted arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEndpointProjection DirectedArrowEquality DirectedArrowRebasePasting
  DirectedPullbackCylinder FibrationUnaryWhiskering OrderedTensorDirectBeta ProductProjectionTyping
  Presupposition ResultTypeFormation UnaryCanonicalCylinder.
From CaTTExp.Facts Require Import CanonicalCylinderArrowPath.

Section Path.
Context (v : sign) (s : side) (W U X a b z w p h : tm).
Local Definition start := match v with Cocart => a | Cart => b end.
Local Definition finish := match v with Cocart => b | Cart => a end.
Local Definition a' := thenm W U X a p.
Local Definition b' := thenm W U X b p.
Local Definition start' := thenm W U X start p.
Local Definition finish' := thenm W U X finish p.
Local Definition post_arrow m := post_lift_cell v s W U X a b m p.
Local Definition cylinder m := unary_cylinder_part s W U start finish m 0.
Local Definition post_cylinder m := CylinderEndpointProjection.binary_post s W U X (cylinder m) p.
Local Definition canonical_post m := unary_cylinder_part s W X start' finish' (post_arrow m) 0.
Local Definition beta m := canonical_postcomposed_cylinder s W U X start finish m p.
Local Definition reversed := directed_arrow_equality_reverse v s W X a' b' (post_arrow z) (post_arrow w) h.
Local Definition middle := canonical_cylinder_arrow_path s W X start' finish' (post_arrow w) (post_arrow z) reversed.
Local Definition span := equality_span_map (cylinder_inputs s W) X.
Local Definition via := span (canonical_post w) (canonical_post z) (post_cylinder w) middle (beta w).
Definition posted_canonical_cylinder_path := span (canonical_post z) (post_cylinder z) (post_cylinder w) (beta z) via.
Definition posted_canonical_cylinder_path_type :=
  eqT (maps (cylinder_inputs s W) X) (post_cylinder z) (post_cylinder w).

Local Lemma binary_endpoints Σ Γ a0 b0 :
  derivable Σ (j_ty Γ (eqT (maps (cylinder_inputs s W) X) a0 b0)) ->
  derivable Σ (j_tm Γ a0 (maps (cylinder_inputs s W) X)) /\
  derivable Σ (j_tm Γ b0 (maps (cylinder_inputs s W) X)).
Proof. destruct s; intro typed; now apply typed_cell_endpoints in typed. Qed.

Theorem posted_canonical_cylinder_path_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ z (arrv v s W U a b)) -> derivable Σ (j_tm Γ w (arrv v s W U a b)) ->
  derivable Σ (j_tm Γ p (mapT U X)) ->
  derivable Σ (j_tm Γ h (eqT (arrv v s W X a' b') (post_arrow z) (post_arrow w))) ->
  derivable Σ (j_tm Γ posted_canonical_cylinder_path posted_canonical_cylinder_path_type).
Proof.
  intros registry Wt Ut Xt atype btype zt wt pt ht.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt atype pt) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt btype pt) as b't.
  pose proof (post_lift_cell_typed Σ Γ v s W U X a b z p registry Wt Ut Xt atype btype zt pt) as pzt.
  pose proof (post_lift_cell_typed Σ Γ v s W U X a b w p registry Wt Ut Xt atype btype wt pt) as pwt.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W X a' b' (post_arrow z) (post_arrow w) h
    registry Wt Xt a't b't ht) as revt.
  assert (st : derivable Σ (j_tm Γ start (mapT W U))) by (unfold start; destruct v; assumption).
  assert (ft : derivable Σ (j_tm Γ finish (mapT W U))) by (unfold finish; destruct v; assumption).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt st pt) as s't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Xt ft pt) as f't.
  assert (betas : forall m, derivable Σ (j_tm Γ m (arrv v s W U a b)) ->
    derivable Σ (j_tm Γ (beta m) (eqT (maps (cylinder_inputs s W) X) (canonical_post m) (post_cylinder m)))).
  { intros m mt. unfold beta, canonical_post, post_cylinder, cylinder, post_arrow, start', finish', start, finish.
    unfold start, finish in st, ft. destruct v; exact (canonical_postcomposed_cylinder_typed s W U X _ _ m p Σ Γ registry Wt Ut Xt st ft mt pt). }
  pose proof (betas _ zt) as bzt.
  pose proof (betas _ wt) as bwt.
  assert (midt : derivable Σ (j_tm Γ middle (eqT (maps (cylinder_inputs s W) X) (canonical_post w) (canonical_post z)))).
  { unfold middle, reversed, canonical_post, post_arrow, a', b', start', finish', start, finish.
    unfold start, finish in s't, f't. unfold a', b', post_arrow in revt.
    destruct v; exact (canonical_cylinder_arrow_path_typed s W X _ _ _ _ _ Σ Γ registry Wt Xt
      s't f't pwt pzt revt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry bzt)) as zshape.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry bwt)) as wshape.
  destruct (binary_endpoints _ _ _ _ zshape) as [cz pcz].
  destruct (binary_endpoints _ _ _ _ wshape) as [cw pcw].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry cz)) as shape.
  pose proof (equality_span_map_typed _ _ _ _ _ _ _ _ _ registry shape cw cz pcw midt bwt) as viat.
  exact (equality_span_map_typed _ _ _ _ _ _ _ _ _ registry shape cz pcz pcw bzt viat).
Qed.
End Path.
