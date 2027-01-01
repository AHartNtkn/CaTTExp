(* Reading the coherent transport paths as a dependent family pair (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms
  FamilyPairEqualityReadback FamilyPostedSquareTyping LastRelativeMapEquationSyntax ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackPairProjection PullbackSquarePastingLaws ResultTypeFormation
  SelfPullCellCoherences SelfPullSupportingCoherences PullbackConeComparison TransportEquationChange TransportSourcePair.
Import ListNotations.

Lemma transport_relative_equation_shape N M E X k p e old_f x y c old_c nf ng :
  let f := thenm N M E k old_f in
  let before := thenm N E X f p in let after := thenm N E X e p in
  let yk := thenm N M X k y in
  let old_base := thenm M E X old_f p in
  relative_map_equation_naturality_type N M E X k p e old_f x y c old_c nf ng =
  eqq N X before x
    (PullbackSquarePastingLaws.chain N X before after x (FamilyPairEqualityReadback.posted N E X p f e nf) c)
    (three_endpoint_paths N X x yk (thenm N M X k old_base) before ng
      (wh N M X k old_base y old_c) (assoc3 N M E X k old_f p)).
Proof. reflexivity. Qed.

Theorem transport_source_pair_from_paths_typed Σ Γ N M E X k p y x endpoint nf ng γ equation
    (old : pair) e c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ N star) -> derivable Σ (j_tm Γ M star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT N M)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ y (mapT M X)) -> derivable Σ (j_tm Γ x (mapT N X)) ->
  let old_f := fst_ old in let old_c := snd_ old in
  let f := thenm N M E k old_f in
  let A := mapT N E in let B := PullbackPairProjection.family_condition N E X x p in
  derivable Σ (j_tm Γ old_f (mapT M E)) -> derivable Σ (j_tm Γ e A) -> derivable Σ (j_tm Γ f A) ->
  let before := thenm N E X f p in let after := thenm N E X e p in
  let yk := thenm N M X k y in
  derivable Σ (j_tm Γ old_c (eqm M X (thenm M E X old_f p) y)) ->
  derivable Σ (j_tm Γ c (eqm N X after x)) ->
  let q := three_endpoint_paths N X x yk (thenm N M X k (thenm M E X old_f p)) before endpoint
    (wh N M X k (thenm M E X old_f p) y old_c) (assoc3 N M E X k old_f p) in
  derivable Σ (j_tm Γ q (eqm N X before x)) ->
  derivable Σ (j_tm Γ nf (eqm N E f e)) ->
  derivable Σ (j_tm Γ ng (eqm N X yk x)) ->
  derivable Σ (j_tm Γ endpoint (eqm N X yk x)) ->
  derivable Σ (j_tm Γ γ (eqq N X yk x ng endpoint)) ->
  let center := PullbackSquarePastingLaws.chain N X before after x (FamilyPairEqualityReadback.posted N E X p f e nf) c in
  let natural := three_endpoint_paths N X x yk (thenm N M X k (thenm M E X old_f p)) before ng
    (wh N M X k (thenm M E X old_f p) y old_c) (assoc3 N M E X k old_f p) in
  derivable Σ (j_tm Γ equation (eqq N X before x center natural)) ->
  let current := Pair A B e c in let restricted := Pair A B f q in
  let comparison := transport_source_pair_from_paths N M E X k p y x endpoint nf ng γ equation old current restricted in
  derivable Σ (j_tm Γ (fst comparison) (eq_fst current restricted)) /\
  derivable Σ (j_tm Γ (snd comparison) (eq_snd current restricted (fst comparison))).
Proof.
  intros checked N_type M_type E_type X_type k_type p_type y_type x_type old_f old_c f A B
    old_type e_type f_type before after yk old_eq c_type q q_type nf_type ng_type endpoint_type gamma_type
    center natural equation_type current restricted comparison.
  set (old_base := thenm M E X old_f p).
  set (mid := thenm N M X k old_base).
  set (paste := wh N M X k old_base y old_c).
  set (assoc := assoc3 N M E X k old_f p).
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type E_type X_type old_type p_type) as old_base_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type old_base_type) as mid_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type E_type X_type f_type p_type) as before_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type M_type X_type k_type y_type) as yk_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked N_type M_type X_type k_type old_base_type y_type old_eq)
    as paste_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ N_type M_type E_type X_type k_type old_type p_type) as assoc_type.
  pose proof (transport_endpoint_change_typed Σ Γ N X x yk mid before ng endpoint paste assoc γ
    checked N_type X_type x_type yk_type mid_type before_type ng_type endpoint_type paste_type assoc_type gamma_type)
    as corrected.
  cbv zeta in corrected.
  fold natural in corrected.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked equation_type))) as (_ & center_type & natural_type & _).
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ N X before x center natural q equation _
    N_type X_type before_type x_type center_type natural_type q_type equation_type corrected) as square_type.
  exact (family_pair_from_posted_square_typed Σ Γ true N E X p x f e q c nf _
    checked N_type E_type X_type p_type x_type f_type e_type q_type c_type nf_type square_type).
Qed.
