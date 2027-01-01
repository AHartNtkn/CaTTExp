(* Transfer a reflexive pair to the exact native post of reflexivity. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentPointPair EqualityPathTransport
  Presupposition ResultTypeFormation UnaryPostReflexivity UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Section Center.
Context (W X B p : tm) (faces0 : list (kind * tm * tm)) (m : tm).
Context (C R : ty) (first over : tm).
Local Definition H := Hom (Some ([W],X)) 1 faces0.
Local Definition raw := ty_of H.
Local Definition posted := ty_of (unary_post_result_hom B p H).
Local Definition image := term (postc (Cel H m) B p).
Local Definition A := cell Eq 1 posted image image.
Local Definition id := reflT posted image.
Local Definition native :=
  term (postc (Cel (with_face H Eq m m) (reflT raw m)) B p).
Local Definition cap := unary_post_reflexivity W X B p faces0 m.
Local Definition inverted :=
  equality_path_rebase false 1 A id id native (reflT A id) cap.

Definition projected_native_pair_center :=
  dependent_point_pair 1 A C R id first over native inverted.

Theorem projected_native_pair_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) faces0 ->
  faces0 <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma m raw) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma first (C[^ [id]])) ->
  derivable Sigma (j_tm Gamma over (R[^ [first;id]])) ->
  derivable Sigma (j_side (s_gap Eq 1 (C[^ [id]]))) ->
  (forall u v, eqT (C[^ [id]]) u v = cell Eq 1 (C[^ [id]]) u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_tm Gamma (fst projected_native_pair_center) (C[^ [native]])) /\
  derivable Sigma (j_tm Gamma (snd projected_native_pair_center) (R[^ [fst projected_native_pair_center;native]])).
Proof.
  intros checked all positive Wt Xt Bt pt mt Ct Rt ft ot gap_C C_shape C_cells R_cells.
  pose proof (unary_post_reflexivity_typed Sigma Gamma W X B p faces0 m
    checked all positive Wt Xt Bt pt mt) as beta_t.
  change (derivable Sigma (j_tm Gamma cap (cell Eq 1 A native id))) in beta_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked beta_t))) as [native_t id_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked id_t)) as At.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ At id_t) as id_path.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ At) in id_path.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 A id id native (reflT A id) cap
    checked At gap id_t id_t native_t id_path beta_t) as inverse_t.
  exact (dependent_point_pair_typed 1 A C R id first over Sigma Gamma native inverted checked At Ct Rt
    id_t ft ot native_t inverse_t gap gap_C C_shape C_cells R_cells).
Qed.
End Center.
