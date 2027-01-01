(* The reflexive comparison of a transported projected pair at any unary equality depth. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair DiagonalComparedFields EqualityPathTransport EqualityPointElimination Presupposition ResultTypeFormation
  RelativeTruncationComparisonStep UnaryComparedFieldsCenter UnaryPostWhiskSyntax.
Import ListNotations.

Section Center.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r b : tm).
Context (A C R : ty) (x e s : tm).
Local Definition H := with_face (Hom (Some ([W],X)) 1 fs) Eq l r.
Local Definition Q := UnaryComparedFieldsCenter.Q W X B p fs l r.
Local Definition image := UnaryComparedFieldsCenter.image W X B p fs l r.
Local Definition id := refl (inverse_hom 1 A) x.
Local Definition moved := dependent_point_pair 1 A C R x e s x id.
Local Definition e' := fst moved.
Local Definition s' := snd moved.
Local Definition first := dependent_point_pair_beta 1 A C x e.
Local Definition over_beta := dependent_point_pair_over_beta 1 A C R x e s.
Definition projected_pair_reflexive_center :=
  (first, unary_compared_fields_center W X B p fs l r b e' e s' s first
    over_beta).

Theorem projected_pair_reflexive_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b Q) ->
  C[^ [x]] = UnaryComparedFieldsCenter.A W X fs l r ->
  sub_ty (up_sub 1 (at_ [x])) R = UnaryComparedFieldsCenter.family W X B p fs l r b ->
  (forall t, R[^ [t;x]] = cell Eq 1 Q (image t) b) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma s (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma e' (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma s' (R[^ [e';x]])) ->
  let pair := projected_pair_reflexive_center in
  let J := relative_comparison_hom H e' e in
  let base := relative_comparison_base B p H b e' e s' s in
  derivable Sigma (j_tm Gamma (fst pair) (ty_of J)) /\
  derivable Sigma (j_tm Gamma (snd pair) (diagonal_compared_over B p J base (fst pair))).
Proof.
  intros checked all Wt Xt Bt pt bt C_at R_at R_value et st e't s't pair J base.
  destruct (dependent_point_pair_beta_typed 1 A C R x e s Sigma Gamma e't s't) as [first_t over_t].
  fold first over_beta e' s' in first_t,over_t.
  change (derivable Sigma (j_tm Gamma over_beta (eqT (R[^ [e';x]]) s'
    (equality_point_transport false 1 (C[^ [x]]) e e' first (sub_ty (up_sub 1 (at_ [x])) R) s)))) in over_t.
  rewrite C_at, R_at, R_value in over_t.
  rewrite C_at in et,e't,first_t.
  rewrite R_value in st,s't.
  assert (first_shape : eqT (UnaryComparedFieldsCenter.A W X fs l r) e' e =
    cell Eq 1 (UnaryComparedFieldsCenter.A W X fs l r) e' e).
  { exact (formed_higher_equality_type _ _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked et))). }
  change (derivable Sigma (j_tm Gamma first (eqT (UnaryComparedFieldsCenter.A W X fs l r) e' e))) in first_t.
  rewrite first_shape in first_t.
  split.
  - unfold pair,J,relative_comparison_hom,H. rewrite !ReflexivityTemplate.reflexivity_type_add_face. change (derivable Sigma (j_tm Gamma first (cell Eq 1 (UnaryComparedFieldsCenter.A W X fs l r) e' e))). exact first_t.
  - exact (unary_compared_fields_center_typed W X B p fs l r b e' e s' s first _ Sigma Gamma
      checked all Wt Xt Bt pt bt e't et s't st first_t over_t).
Qed.
End Center.
