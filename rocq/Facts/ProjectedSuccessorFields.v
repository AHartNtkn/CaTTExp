(* Pointwise successor of a unary projected comparison family. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair DiagonalComparedFields
  Presupposition RelativeTruncationComparisonStep UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Successor.
Context (B p : tm) (A C R : ty) (x y e0 r0 e1 r1 q : tm).
Context (H : hom) (base : tm).
Local Definition moved := dependent_point_pair 1 A C R x e0 r0 y q.
Definition projected_successor_hom := relative_comparison_hom H (fst moved) e1.
Definition projected_successor_base := relative_comparison_base B p H base (fst moved) e1 (snd moved) r1.

Theorem projected_successor_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma q (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm Gamma e0 (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r0 (R[^ [e0;x]])) ->
  derivable Sigma (j_tm Gamma e1 (C[^ [y]])) ->
  derivable Sigma (j_tm Gamma r1 (R[^ [e1;y]])) ->
  C[^ [y]] = ty_of H ->
  (forall t, R[^ [t;y]] = diagonal_compared_over B p H base t) ->
  derivable Sigma (j_side (s_gap Eq (gap_of H) (ty_of H))) ->
  (forall u v, eqT (ty_of (unary_post_result_hom B p H)) u v =
    cell Eq (unary_post_gap H) (ty_of (unary_post_result_hom B p H)) u v) ->
  derivable Sigma (j_side (s_gap Eq 1 A)) ->
  derivable Sigma (j_side (s_gap Eq 1 (C[^ [x]]))) ->
  (forall u v, eqT (C[^ [x]]) u v = cell Eq 1 (C[^ [x]]) u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_ty Gamma (ty_of projected_successor_hom)) /\
  derivable Sigma (j_tm Gamma projected_successor_base
    (ty_of (unary_post_result_hom B p projected_successor_hom))).
Proof.
  intros checked At Ct Rt xt yt qt e0t r0t e1t r1t C_at R_at gap post_shape gap_A gap_C C_shape C_cells R_cells.
  destruct (dependent_point_pair_typed 1 A C R x e0 r0 Sigma Gamma y q
    checked At Ct Rt xt e0t r0t yt qt gap_A gap_C C_shape C_cells R_cells) as [em rm].
  fold moved in em,rm. rewrite C_at in em,e1t. rewrite R_at in rm,r1t.
  unfold diagonal_compared_over in rm,r1t.
  rewrite post_shape in rm,r1t.
  unfold projected_successor_hom,projected_successor_base.
  exact (relative_comparison_fields_typed Sigma Gamma B p H base (fst moved) e1 (snd moved) r1
    checked em e1t rm r1t gap).
Qed.
End Successor.

Lemma projected_successor_hom_substitution rho A C R x y e0 r0 e1 q H :
  sub_hom rho (projected_successor_hom A C R x y e0 r0 e1 q H) =
  projected_successor_hom (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R)
    (sub rho x) (sub rho y) (sub rho e0) (sub rho r0) (sub rho e1) (sub rho q) (sub_hom rho H).
Proof.
  unfold projected_successor_hom, moved.
  rewrite relative_comparison_hom_substitution.
  pose proof (f_equal fst (dependent_point_pair_substitution rho 1 A C R x e0 r0 y q)) as action.
  exact (f_equal (fun t => relative_comparison_hom (sub_hom rho H) t (sub rho e1)) action).
Qed.

Lemma projected_successor_base_substitution rho W X fs B p A C R x y e0 r0 e1 r1 q b :
  fs <> [] ->
  let H := Hom (Some ([W],X)) 1 fs in
  sub rho (projected_successor_base B p A C R x y e0 r0 e1 r1 q H b) =
  projected_successor_base (sub rho B) (sub rho p)
    (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R)
    (sub rho x) (sub rho y) (sub rho e0) (sub rho r0) (sub rho e1) (sub rho r1) (sub rho q)
    (sub_hom rho H) (sub rho b).
Proof.
  intros positive H. unfold projected_successor_base, moved.
  rewrite (relative_comparison_base_substitution rho W X 1 fs) by exact positive.
  pose proof (f_equal fst (dependent_point_pair_substitution rho 1 A C R x e0 r0 y q)) as first.
  pose proof (f_equal snd (dependent_point_pair_substitution rho 1 A C R x e0 r0 y q)) as over.
  cbn [fst snd] in first,over. now rewrite first,over.
Qed.
