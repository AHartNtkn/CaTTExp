(* The compatibility of a binary map with a square, and the two paths for a comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPostcompositionComparisons BinaryPostcompositionTyping BundledCylinderPullback
  ContractionReflexivity EqualityTelescopeFormation OrderedTensorDirectBeta ProductProjectionTyping Presupposition ResultTypeFormation TensorUnit.
Import ListNotations.

Section Square.
Context (A B U E S X e q p t sq : tm).
Local Definition T := maps [A; B] X.
Local Definition ep := thenm U E X e p.
Local Definition qt := thenm U S X q t.
Local Definition on_E m := binary_comp A B U E m e.
Local Definition on_S m := binary_comp A B U S m q.
Local Definition left m := binary_comp A B E X (on_E m) p.
Local Definition right m := binary_comp A B S X (on_S m) t.
Local Definition left_composite m := binary_comp A B U X m ep.
Local Definition right_composite m := binary_comp A B U X m qt.
Local Definition chain := BundledCylinderPullback.binary_eq_chain A B X.

Definition binary_pullback_square_path m :=
  chain (left m) (right_composite m) (right m)
    (chain (left m) (left_composite m) (right_composite m)
      (binary_assoc A B U E X m e p) (binary_whisk_equation A B U X m ep qt sq))
    (equality_span_map [A; B] X (right m) (right_composite m) (right m)
      (binary_assoc A B U S X m q t) (reflT T (right m))).
Definition binary_pullback_square_path_type m := eqT T (left m) (right m).

Theorem binary_pullback_square_path_typed Σ Γ m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X ep qt)) ->
  derivable Σ (j_tm Γ m (maps [A; B] U)) ->
  derivable Σ (j_tm Γ (binary_pullback_square_path m) (binary_pullback_square_path_type m)).
Proof.
  intros registry At Bt Ut Et St Xt et qt_t pt tt sqt mt.
  pose proof (binary_postcomposition_typed Σ Γ A B U E m e registry At Bt Ut Et mt et) as me.
  pose proof (binary_postcomposition_typed Σ Γ A B U S m q registry At Bt Ut St mt qt_t) as mq.
  pose proof (binary_postcomposition_typed Σ Γ A B E X (on_E m) p registry At Bt Et Xt me pt) as mp.
  pose proof (binary_postcomposition_typed Σ Γ A B S X (on_S m) t registry At Bt St Xt mq tt) as mt'.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Et Xt et pt) as ept.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut St Xt qt_t tt) as qtt.
  pose proof (binary_postcomposition_typed Σ Γ A B U X m ep registry At Bt Ut Xt mt ept) as mep.
  pose proof (binary_postcomposition_typed Σ Γ A B U X m qt registry At Bt Ut Xt mt qtt) as mqt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mp)) as shape.
  pose proof (binary_assoc_typed Σ Γ A B U E X m e p registry At Bt Ut Et Xt mt et pt) as l.
  pose proof (binary_assoc_typed Σ Γ A B U S X m q t registry At Bt Ut St Xt mt qt_t tt) as r.
  pose proof (binary_whisk_equation_typed Σ Γ A B U X m ep qt sq registry At Bt Ut Xt mt ept qtt sqt) as mid.
  pose proof (BundledCylinderPullback.binary_eq_chain_typed Σ Γ A B X (left m) (left_composite m) (right_composite m)
    _ _ registry shape mp mep mqt l mid) as first.
  assert (idt : derivable Σ (j_tm Γ (reflT T (right m)) (eqT T (right m) (right m)))).
  { unfold T, reflT. apply (ContractionReflexivity.refl_at_typed Σ Γ 2 _ _ (right m)).
    exact (EqualityTelescopeFormation.equality_type_formation_at_last_gap _ _ _ _ _ shape mt' mt'). }
  pose proof (equality_span_map_typed Σ Γ [A; B] X (right m) (right_composite m) (right m) _ _
    registry shape mt' mqt mt' r idt) as last.
  exact (BundledCylinderPullback.binary_eq_chain_typed Σ Γ A B X (left m) (right_composite m) (right m)
    _ _ registry shape mp mqt mt' first last).
Qed.

Context (m n pe pq : tm).
Local Definition posted_E := binary_post_equation A B E X (on_E m) (on_E n) pe p.
Local Definition posted_S := binary_post_equation A B S X (on_S m) (on_S n) pq t.

Definition binary_pullback_square_path_route (first : bool) :=
  if first then chain (left m) (left n) (right n) posted_E (binary_pullback_square_path n)
  else chain (left m) (right m) (right n) (binary_pullback_square_path m) posted_S.
Definition binary_pullback_square_path_route_type := eqT T (left m) (right n).

Theorem binary_pullback_square_path_route_typed Σ Γ first :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X ep qt)) ->
  derivable Σ (j_tm Γ m (maps [A; B] U)) -> derivable Σ (j_tm Γ n (maps [A; B] U)) ->
  derivable Σ (j_tm Γ pe (eqT (maps [A; B] E) (on_E m) (on_E n))) ->
  derivable Σ (j_tm Γ pq (eqT (maps [A; B] S) (on_S m) (on_S n))) ->
  derivable Σ (j_tm Γ (binary_pullback_square_path_route first) binary_pullback_square_path_route_type).
Proof.
  intros registry At Bt Ut Et St Xt et qt_t pt tt sqt mt nt pet pqt.
  pose proof (fun x xt => binary_postcomposition_typed Σ Γ A B U E x e registry At Bt Ut Et xt et) as onet.
  pose proof (fun x xt => binary_postcomposition_typed Σ Γ A B U S x q registry At Bt Ut St xt qt_t) as onst.
  pose proof (fun x xt => binary_postcomposition_typed Σ Γ A B E X (on_E x) p registry At Bt Et Xt (onet x xt) pt) as lt.
  pose proof (fun x xt => binary_postcomposition_typed Σ Γ A B S X (on_S x) t registry At Bt St Xt (onst x xt) tt) as rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (lt m mt))) as shape.
  pose proof (binary_post_equation_typed Σ Γ A B E X (on_E m) (on_E n) pe p
    registry At Bt Et Xt (onet m mt) (onet n nt) pet pt) as posted_E_t.
  pose proof (binary_post_equation_typed Σ Γ A B S X (on_S m) (on_S n) pq t
    registry At Bt St Xt (onst m mt) (onst n nt) pqt tt) as posted_S_t.
  pose proof (fun x xt => binary_pullback_square_path_typed Σ Γ x registry At Bt Ut Et St Xt et qt_t pt tt sqt xt) as sq'.
  destruct first.
  - exact (BundledCylinderPullback.binary_eq_chain_typed Σ Γ A B X (left m) (left n) (right n)
      _ _ registry shape (lt m mt) (lt n nt) (rt n nt) posted_E_t (sq' n nt)).
  - exact (BundledCylinderPullback.binary_eq_chain_typed Σ Γ A B X (left m) (right m) (right n)
      _ _ registry shape (lt m mt) (rt m mt) (rt n nt) (sq' m mt) posted_S_t).
Qed.
End Square.
