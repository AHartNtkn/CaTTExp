(* Formation of the arrow classifier over ⋆ (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution
  FibrationPremiseTyping FibrationSubstitution FullStarArrowValue FullStarClassifierPlacement FullStarClassifierTyping
  Presupposition ProductProjectionTyping PullbackFormation
  RenamingSound ResidualFormation SourceSubstitution TypedRenaming.
Import ListNotations.

Local Definition arrow_context X := [maps [var 1] (wk 2 X); maps [var 0] (wk 1 X); star].

Local Lemma extend_formed Σ Γ A :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ctx (A :: Γ)).
Proof. intro A_type. eapply derive; [apply r_ext|now constructor]. Qed.

Local Lemma arrow_context_formed Σ Γ X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_ctx (arrow_context X ++ Γ)).
Proof.
  intros checked X_type.
  assert (one : derivable Σ (j_ctx (star :: Γ))).
  { apply extend_formed. eapply derive; [apply r_star|].
    constructor; [exact (term_context _ _ _ _ X_type)|constructor]. }
  assert (two : derivable Σ (j_ctx (maps [var 0] (wk 1 X) :: star :: Γ))).
  { apply extend_formed, maps_formation_iff. split; [exact one|].
    constructor.
    - exact (weaken_typed_term_aligned Σ Γ [star] X star checked one X_type).
    - constructor; [exact (variable_derivable _ _ 0 star one eq_refl)|constructor]. }
  apply extend_formed, maps_formation_iff. split; [exact two|].
  constructor.
  - exact (weaken_typed_term_aligned Σ Γ [maps [var 0] (wk 1 X); star] X star checked two X_type).
  - constructor; [exact (variable_derivable _ _ 1 star two eq_refl)|constructor].
Qed.

Local Lemma arrow_family_parameter_weakening Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_ctx (arrow_context X ++ Γ)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  Forall (derivable Σ) (families_ok (arrow_context X ++ Γ)
    [Fibration (wk 3 X) v s (map (wk 3) G)]).
Proof.
  intros checked width context family.
  unfold families_ok at 1. cbn [flat_map]. rewrite app_nil_r, Forall_map, Forall_forall.
  intros i inside. apply in_seq in inside as [_ inside].
  cbn [variance its_side base data].
  pose proof (fibration_part_typed Σ Γ X v s G i family inside) as typed.
  pose proof (weaken_typed_term_aligned Σ Γ (arrow_context X) _ _ checked context typed) as weaker.
  change (derivable Σ (j_tm (arrow_context X ++ Γ) (wk 3 (part_of G i))
    (wk_ty 3 (fib_ty_at v s X G i)))) in weaker.
  unfold wk_ty in weaker. rewrite ren_ty_as_sub, fib_ty_at_substitution in weaker by exact width.
  rewrite <- (wk_as_sub 3 X) in weaker.
  assert (data_map : sub_args (fun n => var (3 + n)) G = map (wk 3) G).
  { unfold sub_args. apply map_ext. intro t. symmetry. apply wk_as_sub. }
  rewrite data_map in weaker.
  rewrite <- data_map, SourceSubstitution.subst_part_of by (unfold fib_size in *; lia).
  now rewrite <- wk_as_sub, data_map.
Qed.

Local Definition arrow_map_type E W X p a b :=
  maps [pull E W X p a] (pull E W X p b).
Local Definition arrow_equation_type E W X p a b :=
  let P := pull_sg E W X p a in let Q := pull_sg E W X p b in
  eqm (wk 1 (gen P 0)) (wk 1 W)
    (thenm (wk 1 (gen P 0)) (wk 1 (gen Q 0)) (wk 1 W) (var 0) (wk 1 (gen Q 2)))
    (wk 1 (gen P 2)).

Local Lemma arrow_boundary_context_typed Σ Δ E W X p a b :
  definitions_ok Σ ->
  derivable Σ (j_tm Δ E star) -> derivable Σ (j_tm Δ W star) ->
  derivable Σ (j_tm Δ X star) -> derivable Σ (j_tm Δ p (maps [E] X)) ->
  derivable Σ (j_tm Δ a (maps [W] X)) -> derivable Σ (j_tm Δ b (maps [W] X)) ->
  derivable Σ (j_ctx (arrow_equation_type E W X p a b :: arrow_map_type E W X p a b :: Δ)).
Proof.
  intros checked E_type W_type X_type p_type a_type b_type.
  set (P := pull_sg E W X p a). set (Q := pull_sg E W X p b).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type a_type) as P_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type) as Q_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type a_type) as [P_leg _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type b_type) as [Q_leg _].
  set (A := arrow_map_type E W X p a b).
  assert (map_context : derivable Σ (j_ctx (A :: Δ))).
  { apply extend_formed, maps_formation_iff.
    split; [exact (term_context _ _ _ _ W_type)|].
    split; [exact Q_type|now constructor]. }
  assert (g : derivable Σ (j_tm (A :: Δ) (var 0) (maps [wk 1 (gen P 0)] (wk 1 (gen Q 0))))).
  { exact (variable_derivable _ _ 0 A map_context eq_refl). }
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked map_context P_type) as P_shift.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked map_context Q_type) as Q_shift.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked map_context W_type) as W_shift.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked map_context P_leg) as P_projection.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked map_context Q_leg) as Q_projection.
  pose proof (thenm_typed _ _ _ _ _ _ _ P_shift Q_shift W_shift g Q_projection) as composite.
  apply extend_formed. unfold arrow_equation_type, eqm, mapT, eqT.
  change (derivable Σ (j_ty (A :: Δ) (cell Eq 1 (maps [wk 1 (gen P 0)] (wk 1 W))
    (thenm (wk 1 (gen P 0)) (wk 1 (gen Q 0)) (wk 1 W) (var 0) (wk 1 (gen Q 2))) (wk 1 (gen P 2))))).
  eapply derive; [apply r_cell|].
  constructor.
  - apply maps_formation_iff. split; [exact map_context|].
    split; [exact W_shift|now constructor].
  - constructor; [exact composite|]. constructor; [exact P_projection|].
    constructor; [eapply derive; [apply r_side; cbn; auto|constructor]|constructor].
Qed.

Local Lemma wk_pull_part n E W X p a i :
  wk n (gen (pull_sg E W X p a) i) =
  gen (pull_sg (wk n E) (wk n W) (wk n X) (wk n p) (wk n a)) i.
Proof. now rewrite !wk_as_sub, subst_pull_part. Qed.

Local Lemma family_projection_shift G i :
  length G = fib_size -> i < 2 ->
  part_of (map (wk 1) G) i = wk 1 (part_of G i).
Proof.
  intros width index. unfold part_of.
  rewrite (@nth_indep tm _ _ (var 0) (wk 1 (var 0))) by (rewrite length_map, width; unfold fib_size; lia).
  apply map_nth.
Qed.

Theorem full_star_classifier_formed Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let H := full_star_arrows X (Fam v s G) in
  derivable Σ (j_tm Γ (gen H 0) star).
Proof.
  intros checked width X_type family H.
  apply (derive Σ _ (j_side (s_signature H) :: sg_ok Γ H)); [apply r_tm; reflexivity|].
  unfold H.
  constructor.
  { eapply derive; [apply r_side; exact (full_star_classifier_placed X v s G width)|constructor]. }
  pose proof (arrow_context_formed Σ Γ X checked X_type) as prefix.
  pose proof (arrow_family_parameter_weakening Σ Γ X v s G checked width prefix family) as weakened.
  assert (E_type := fibration_part_typed _ _ _ _ _ _ 0 weakened ltac:(unfold fib_size; lia)).
  assert (p_type := fibration_part_typed _ _ _ _ _ _ 1 weakened ltac:(unfold fib_size; lia)).
  assert (W_type := variable_derivable Σ _ 2 star prefix eq_refl).
  pose proof (weaken_typed_term_aligned Σ Γ (arrow_context X) X star checked prefix X_type) as X_shift.
  pose proof (variable_derivable Σ _ 1 (maps [var 0] (wk 1 X)) prefix eq_refl) as a_type.
  pose proof (variable_derivable Σ _ 0 (maps [var 1] (wk 2 X)) prefix eq_refl) as b_type.
  change (derivable Σ (j_tm (arrow_context X ++ Γ) (var 1) (maps [var 2] (wk 2 (wk 1 X))))) in a_type.
  change (derivable Σ (j_tm (arrow_context X ++ Γ) (var 0) (maps [var 2] (wk 1 (wk 2 X))))) in b_type.
  rewrite wk_add in a_type, b_type.
  set (F := map (wk 3) G).
  set (E := part_of F 0).
  set (p := part_of F 1).
  assert (F_width : length F = fib_size) by (unfold F; now rewrite length_map).
  assert (boundary : forall a b,
    derivable Σ (j_tm (arrow_context X ++ Γ) a (maps [var 2] (wk 3 X))) ->
    derivable Σ (j_tm (arrow_context X ++ Γ) b (maps [var 2] (wk 3 X))) ->
    derivable Σ (j_ctx (arrow_equation_type E (var 2) (wk 3 X) p a b ::
      arrow_map_type E (var 2) (wk 3 X) p a b :: arrow_context X ++ Γ))).
  { intros a b a_typed b_typed.
    exact (arrow_boundary_context_typed _ _ _ _ _ _ _ _ checked E_type W_type X_shift p_type a_typed b_typed). }
  constructor.
  - destruct v.
    + pose proof (boundary (var 1) (var 0) a_type b_type) as formed.
      unfold arrow_equation_type in formed. rewrite !wk_pull_part in formed.
      unfold E, p in formed.
      rewrite <- !(family_projection_shift F 0 F_width ltac:(lia)),
        <- !(family_projection_shift F 1 F_width ltac:(lia)) in formed.
      exact formed.
    + pose proof (boundary (var 0) (var 1) b_type a_type) as formed.
      unfold arrow_equation_type in formed. rewrite !wk_pull_part in formed.
      unfold E, p in formed.
      rewrite <- !(family_projection_shift F 0 F_width ltac:(lia)),
        <- !(family_projection_shift F 1 F_width ltac:(lia)) in formed.
      exact formed.
  - change (Forall (derivable Σ) (families_ok (arrow_context X ++ Γ)
      [Fibration (wk 3 X) v s F; Fibration (wk 3 X) v s F])).
    apply Forall_app. now split.
Qed.

Theorem full_star_classifier_value_typed Σ Γ X v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let F := Fam v s G in let H := full_star_arrows X F in
  let E := fam_total F in let p := fam_map F in
  let '(a, b) := match v with
    | Cart => (gen H 1, gen H 2) | Cocart => (gen H 2, gen H 1) end in
  let P := pull_sg E (gen H 0) X p b in
  let value := full_star_classifier_value H X F in
  derivable Σ (j_tm Γ (fst value) (maps [gen P 0] E)) /\
  derivable Σ (j_tm Γ (snd value)
    (eqm (gen P 0) X (thenm (gen P 0) E X (fst value) p) (thenm (gen P 0) (gen H 0) X (gen P 2) a))).
Proof.
  intros checked width X_type family F H E p.
  pose proof (full_star_classifier_formed _ _ _ _ _ _ checked width X_type family) as H_type.
  destruct (full_star_classifier_legs_typed _ _ _ _ H_type) as [a_type b_type].
  pose proof (full_star_classifier_cell_typed Σ Γ X v s G) as cell_parts.
  pose proof (fibration_part_typed _ _ _ _ _ _ 0 family ltac:(unfold fib_size; lia)) as E_type.
  pose proof (fibration_part_typed _ _ _ _ _ _ 1 family ltac:(unfold fib_size; lia)) as p_type.
  destruct v; cbn beta iota zeta in cell_parts |- *; destruct (cell_parts width H_type) as [map_type square].
  - exact (full_star_arrow_value_typed Σ Γ F X (gen H 0) (gen H 2) (gen H 1) (gen H 3) (gen H 4) checked H_type E_type X_type p_type b_type a_type map_type square).
  - exact (full_star_arrow_value_typed Σ Γ F X (gen H 0) (gen H 1) (gen H 2) (gen H 3) (gen H 4) checked H_type E_type X_type p_type a_type b_type map_type square).
Qed.
