(* Reflect an exact successor path by evaluating the previous open comparison. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivityTyping
  DependentPairApplication DependentPairEvaluation DependentPointPair DependentPointPairOpen DiagonalComparedFields
  EqualityPathTransport EqualityPointElimination PointMotiveNaturality ProjectedComparisonEvaluation ProjectedPairPathReflection
  RelativeTruncationComparisonStep RenamingInduction ResultTypeFormation SourceSubstitution Substitution SquareResultCongruence UnaryComparedFieldsCenter.
Import ListNotations.

Section Reflection.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r base : tm).
Context (A0 C R : ty) (a b M x y e0 r0 e1 r1 eta native q cap fn rn fq rq : tm).
Local Definition A := cell Eq 1 A0 a b.
Local Definition C_y := C[^ [y]].
Local Definition R_y := dependent_pair_over_at_point R y.
Local Definition output := eqT (wk_ty 1 A) (var 0) M.
Local Definition K := cell Eq 1 A y (M[! [y]]).
Local Definition path := cell Eq 1 A x y.
Local Definition H := with_face (Hom (Some ([W],X)) 1 fs) Eq l r.
Local Definition Cv := UnaryComparedFieldsCenter.A W X fs l r.
Local Definition Rv := UnaryComparedFieldsCenter.family W X B p fs l r base.
Local Definition body := dependent_pair_at_point eta y.
Local Definition eta0 := eta[! [r0;e0;x]].
Local Definition open_pair := dependent_point_pair_open 1 A C R x e0 r0.
Local Definition eta_E := (sub (up_sub 2 (fun i => var (1+i))) eta)[! [snd open_pair;fst open_pair]].
Local Definition eta_terminal := eta[! [r1;e1;y]].
Local Definition moved := dependent_point_pair 1 A C R x e0 r0 y.
Local Definition e t := fst (moved t).
Local Definition r' t := snd (moved t).
Local Definition eval t f over :=
  projected_comparison_evaluation W X B p fs l r base (e t) e1 (r' t) r1 f over A y (M[! [y]]) body.
Local Definition payload t f over Sigma Gamma :=
  let J := relative_comparison_hom H (e t) e1 in
  let prior := relative_comparison_base B p H base (e t) e1 (r' t) r1 in
  derivable Sigma (j_tm Gamma f (cell Eq 1 Cv (e t) e1)) /\
  derivable Sigma (j_tm Gamma over (diagonal_compared_over B p J prior f)).
Local Definition nat := dependent_point_pair_open_naturality 1 A0 C R a b M x e0 r0 eta y.
Definition projected_successor_reflection :=
  projected_pair_path_reflection 1 A0 a b M x eta0 eta_E y native q cap eta_terminal
    (eval native fn rn) (eval q fq rq) (nat native) (nat q).

Local Lemma eta_E_at t : eta_E[! [t;y]] = eta[! [r' t;e t;y]].
Proof.
  unfold eta_E. rewrite subst_instantiated_source. cbn [sub_args map length].
  assert (drop : sub (up_sub 2 (at_ [t;y])) (sub (up_sub 2 (fun i => var (1+i))) eta)
    = dependent_pair_at_point eta y).
  { unfold dependent_pair_at_point. apply sub_tm_comp, up_sub_comp. intros [|i]; reflexivity. }
  rewrite drop.
  pose proof (dependent_point_pair_open_at 1 A C R x e0 r0 y t) as exact_pair.
  fold open_pair moved in exact_pair.
  pose proof (f_equal fst exact_pair) as first. pose proof (f_equal snd exact_pair) as over.
  cbn [fst snd] in first,over. rewrite first,over,dependent_pair_at_point_term. reflexivity.
Qed.

Theorem projected_successor_reflection_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma base (UnaryComparedFieldsCenter.Q W X B p fs l r)) ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm (A :: Gamma) M (wk_ty 1 A)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 output)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma native path) ->
  derivable Sigma (j_tm Gamma q path) ->
  derivable Sigma (j_tm Gamma e0 (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r0 (R[^ [e0;x]])) ->
  derivable Sigma (j_tm Gamma e1 C_y) ->
  derivable Sigma (j_tm Gamma r1 (R_y[^ [e1]])) ->
  C_y = Cv ->
  R_y = Rv ->
  (exists T u v, C[^ [x]] = cell Eq 1 T u v) ->
  (forall t, exists T u v, R[^ [t;x]] = cell Eq 1 T u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_tm Gamma cap (eqT (cell Eq 1 A (M[! [x]]) (M[! [y]]))
      (square_result_congruence 1 A A M x y native) (square_result_congruence 1 A A M x y q))) ->
  payload native fn rn Sigma Gamma ->
  payload q fq rq Sigma Gamma ->
  derivable Sigma (j_tm Gamma projected_successor_reflection (eqT path native q)).
Proof.
  intros checked all Wt Xt Bt pt bt At Ct Rt Mt eta_t xt yt nt qt e0t r0t e1t r1t C_at R_at
    C_shape R_shape C_cells R_cells cap_t native_payload exact_payload.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [x]])))).
  { destruct C_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_eq : forall u v, eqT (C[^ [x]]) u v = cell Eq 1 (C[^ [x]]) u v).
  { destruct C_shape as (T & u & v & same). rewrite same in e0t |- *.
    intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked e0t))). }
  assert (out_at : forall t, output[^ [t]] = cell Eq 1 A t (M[! [t]])).
  { intro t. unfold output. rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  pose proof (dependent_pair_at_point_typed A C R output eta y Sigma Gamma checked eta_t yt) as body_t.
  rewrite out_at in body_t. fold body C_y R_y K in body_t.
  pose proof (dependent_pair_over_at_point_formed Sigma Gamma A C R y checked Rt yt) as R_y_t.
  change (derivable Sigma (j_ty (C_y :: Gamma) R_y)) in R_y_t.
  rewrite C_at,R_at in body_t.
  assert (Rv_t : derivable Sigma (j_ty (Cv :: Gamma) Rv)) by (rewrite <- C_at, <- R_at; exact R_y_t).
  rewrite C_at in e1t. rewrite R_at in r1t.
  assert (Kt : derivable Sigma (j_ty Gamma K)).
  { pose proof (constant_body_instance Sigma Gamma A A M y checked Mt yt) as it.
    apply reflexivity_cell_formation; try assumption.
    exact (derivable_side_holds _ _ A_gap). }
  assert (eval_t : forall t f over, derivable Sigma (j_tm Gamma t path) -> payload t f over Sigma Gamma ->
    derivable Sigma (j_tm Gamma (eval t f over) (eqT K (eta_E[! [t;y]]) eta_terminal))).
  { intros t f over typed comparison. destruct comparison as [ft over_t].
    destruct (dependent_point_pair_typed 1 A C R x e0 r0 Sigma Gamma y t checked At Ct Rt xt e0t r0t yt typed
      A_gap C_gap C_eq C_cells R_cells) as [et rt].
    fold moved e r' C_y in et,rt.
    rewrite <- dependent_pair_over_at_point_type in rt. fold R_y in rt.
    rewrite C_at in et. rewrite R_at in rt.
    pose proof (projected_comparison_evaluation_typed W X B p fs l r base (e t) e1 (r' t) r1 f over
      A y (M[! [y]]) body Sigma Gamma checked all Wt Xt Bt pt bt et e1t rt r1t ft over_t Rv_t Kt body_t) as result.
    unfold body in result. rewrite !dependent_pair_at_point_term in result. rewrite eta_E_at. exact result. }
  assert (eta0_t : derivable Sigma (j_tm Gamma eta0 (cell Eq 1 A x (M[! [x]])))).
  { pose proof (dependent_pair_at_point_typed A C R output eta x Sigma Gamma checked eta_t xt) as seed_t.
    rewrite out_at in seed_t. pose proof r0t as r_x.
    rewrite <- dependent_pair_over_at_point_type in r_x.
    pose proof (dependent_pair_apply_typed (C[^ [x]]) (dependent_pair_over_at_point R x) (dependent_pair_at_point eta x)
      Sigma Gamma (cell Eq 1 A x (M[! [x]])) e0 r0 checked seed_t e0t r_x) as typed.
    now rewrite dependent_pair_at_point_term in typed. }
  assert (naturality_t : forall t, derivable Sigma (j_tm Gamma t path) ->
    derivable Sigma (j_tm Gamma (nat t) (point_motive_naturality_type 1 A0 a b M x eta0 eta_E y t))).
  { intros t tt. exact (dependent_point_pair_open_naturality_typed 1 A0 C R a b M x e0 r0 eta Sigma Gamma y t
      checked At Ct Rt Mt eta_t xt e0t r0t yt tt C_shape R_shape C_cells R_cells). }
  exact (projected_pair_path_reflection_typed 1 A0 a b M x eta0 eta_E y native q cap eta_terminal
    (eval native fn rn) (eval q fq rq) (nat native) (nat q) Sigma Gamma
    checked At xt yt nt qt Mt eta0_t cap_t (eval_t native fn rn nt native_payload)
    (eval_t q fq rq qt exact_payload) (naturality_t native nt) (naturality_t q qt)).
Qed.
End Reflection.
