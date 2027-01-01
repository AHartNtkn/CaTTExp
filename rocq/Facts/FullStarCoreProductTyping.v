(* Formation of the displayed product and the family arrow classifier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierProjectionStep ConeSubstitution ElFamilyVariableTyping EqualityTelescopeFormation
  FibrationPremiseTyping FullStarClassifierFormation FullStarClassifierTyping
  FullStarCoreProduct InverseResidualSubstitution JudgmentPresentations PasteSubstitution Presupposition ProductProjectionTyping PullConeSubstitution RenamingSound ResidualFormation SourceMap SourceSubstitution TermFormation TypedRenaming TypedSliceProjectionSources.
Import ListNotations.

Local Lemma full_star_core_leg_context_formed Σ Γ C X p n es :
  definitions_ok Σ ->
  let Δ := sg_ctx es ++ Γ in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (var (S n)) star) ->
  derivable Σ (j_tm Δ (wk (2+n) X) star) ->
  derivable Σ (j_tm Δ (wk (2+n) C) star) ->
  derivable Σ (j_tm Δ (var n) (maps [var (S n)] (wk (2+n) C))) ->
  derivable Σ (j_tm Δ (wk (2+n) p) (maps [wk (2+n) X] (wk (2+n) C))) ->
  derivable Σ (j_ctx (sg_ctx (full_star_core_leg C X p n es) ++ Γ)).
Proof.
  intros checked Δ context W_type X_type C_type q_type p_type.
  set (A := maps [var (S n)] (wk (2+n) X)).
  assert (A_type : derivable Σ (j_ty Δ A)).
  { apply maps_formation_iff. split; [exact context|].
    constructor; [exact X_type|]. constructor; [exact W_type|constructor]. }
  assert (with_map : derivable Σ (j_ctx (A :: Δ))).
  { exact (FullStarClassifierFormation.extend_formed _ _ _ A_type). }
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked with_map p_type) as p'.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked with_map q_type) as q'.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked with_map W_type) as W'.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked with_map X_type) as X'.
  pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked with_map C_type) as C'.
  set (B := maps [wk 1 (var (S n))] (wk 1 (wk (2+n) C))).
  change (derivable Σ (j_tm (A :: Δ) (var (S n)) B)) in q'.
  assert (composed : derivable Σ (j_tm (A :: Δ)
    (thenm (wk 1 (var (S n))) (wk 1 (wk (2+n) X)) (wk 1 (wk (2+n) C))
      (var 0) (wk 1 (wk (2+n) p))) B)).
  {
    apply thenm_typed; [exact W'|exact X'|exact C'| |exact p'].
    exact (variable_derivable _ _ 0 A with_map eq_refl). }
  change (derivable Σ (j_ctx (eqT B
    (thenm (wk 1 (var (S n))) (wk 1 (wk (2+n) X)) (wk 1 (wk (2+n) C))
      (var 0) (wk 1 (wk (2+n) p))) (var (S n)) :: A :: Δ))).
  apply FullStarClassifierFormation.extend_formed.
  apply equality_type_formation_at_last_gap; [|exact composed|exact q'].
  apply maps_formation_iff. split; [exact with_map|].
  constructor; [exact C'|]. constructor; [exact W'|constructor].
Qed.

Local Lemma full_star_core_carrier_context_formed Σ Γ C :
  definitions_ok Σ -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_ctx (sg_ctx (full_star_core_carrier C) ++ Γ)).
Proof.
  intros checked C_type.
  assert (with_carrier : derivable Σ (j_ctx (star :: Γ))).
  { apply FullStarClassifierFormation.extend_formed. eapply derive; [apply r_star|].
    constructor; [exact (term_context _ _ _ _ C_type)|constructor]. }
  apply FullStarClassifierFormation.extend_formed, maps_formation_iff. split; [exact with_carrier|].
  constructor; [exact (weaken_typed_term_aligned Σ Γ [star] _ _ checked with_carrier C_type)|].
  constructor; [exact (variable_derivable _ _ 0 star with_carrier eq_refl)|constructor].
Qed.

Theorem full_star_core_product_context_formed Σ Γ C X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [X] C)) ->
  derivable Σ (j_ctx (sg_ctx (full_star_core_product C X p) ++ Γ)).
Proof.
  intros checked C_type X_type p_type.
  set (P := full_star_core_carrier C).
  pose proof (full_star_core_carrier_context_formed Σ Γ C checked C_type) as P_context.
  assert (P_with_a : derivable Σ (j_ctx (sg_ctx (full_star_core_leg C X p 0 P) ++ Γ))).
  { apply full_star_core_leg_context_formed; [exact checked|exact P_context| | | | |].
    - exact (variable_derivable _ _ 1 star P_context eq_refl).
    - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked P_context X_type).
    - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked P_context C_type).
    - pose proof (variable_derivable _ _ 0 _ P_context eq_refl) as q.
      change (derivable Σ (j_tm (sg_ctx P ++ Γ) (var 0) (maps [var 1] (wk 1 (wk 1 C))))) in q.
      now rewrite wk_add in q.
    - exact (weaken_typed_term_aligned Σ Γ (sg_ctx P) _ _ checked P_context p_type). }
  apply full_star_core_leg_context_formed; [exact checked|exact P_with_a| | | | |].
  - exact (variable_derivable _ _ 3 star P_with_a eq_refl).
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx (full_star_core_leg C X p 0 P)) _ _ checked P_with_a X_type).
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx (full_star_core_leg C X p 0 P)) _ _ checked P_with_a C_type).
  - pose proof (variable_derivable _ _ 2 _ P_with_a eq_refl) as q.
    change (derivable Σ (j_tm (sg_ctx (full_star_core_leg C X p 0 P) ++ Γ)
      (var 2) (maps [var 3] (wk 3 (wk 1 C))))) in q.
    now rewrite wk_add in q.
  - exact (weaken_typed_term_aligned Σ Γ (sg_ctx (full_star_core_leg C X p 0 P)) _ _ checked P_with_a p_type).
Qed.

Theorem full_star_core_arrows_formed Σ Γ C X p v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [X] C)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (gen (full_star_core_arrows C X p (Fam v s G)) 0) star).
Proof.
  intros checked width C_type X_type p_type family.
  set (P := full_star_core_product C X p).
  set (D := sg_ctx P).
  set (Δ := D ++ Γ).
  pose proof (full_star_core_product_context_formed Σ Γ C X p checked C_type X_type p_type) as prefix.
  change (derivable Σ (j_ctx Δ)) in prefix.
  assert (weakened := full_star_family_weakening Σ Γ D X v s G checked width prefix family).
  set (F := map (wk 6) G).
  change (Forall (derivable Σ) (families_ok Δ [Fibration (wk 6 X) v s F])) in weakened.
  assert (E_type := fibration_part_typed _ _ _ _ _ _ 0 weakened ltac:(unfold fib_size; lia)).
  assert (projection := fibration_part_typed _ _ _ _ _ _ 1 weakened ltac:(unfold fib_size; lia)).
  assert (W_type := variable_derivable Σ _ 5 star prefix eq_refl).
  assert (X_shift := weaken_typed_term_aligned Σ Γ D X star checked prefix X_type).
  change (derivable Σ (j_tm Δ (wk 6 X) star)) in X_shift.
  pose proof (variable_derivable Σ _ 3 (maps [var 1] (wk 2 X)) prefix eq_refl) as a_type.
  pose proof (variable_derivable Σ _ 1 (maps [var 3] (wk 4 X)) prefix eq_refl) as b_type.
  change (derivable Σ (j_tm Δ (var 3) (maps [var 5] (wk 4 (wk 2 X))))) in a_type.
  change (derivable Σ (j_tm Δ (var 1) (maps [var 5] (wk 2 (wk 4 X))))) in b_type.
  rewrite wk_add in a_type, b_type.
  set (E := part_of F 0).
  set (q := part_of F 1).
  assert (F_width : length F = fib_size) by (unfold F; now rewrite length_map).
  assert (boundary : forall a b,
    derivable Σ (j_tm Δ a (maps [var 5] (wk 6 X))) ->
    derivable Σ (j_tm Δ b (maps [var 5] (wk 6 X))) ->
    derivable Σ (j_ctx (FullStarClassifierFormation.arrow_equation_type E (var 5) (wk 6 X) q a b ::
      FullStarClassifierFormation.arrow_map_type E (var 5) (wk 6 X) q a b :: Δ))).
  { intros a b a_typed b_typed.
    exact (FullStarClassifierFormation.arrow_boundary_context_typed _ _ _ _ _ _ _ _
      checked E_type W_type X_shift projection a_typed b_typed). }
  set (H := full_star_core_arrows C X p (Fam v s G)).
  apply (derive Σ _ (j_side (s_signature H) :: sg_ok Γ H)); [apply r_tm; reflexivity|].
  constructor.
  { eapply derive; [apply r_side; exact (full_star_core_arrows_standalone C X p v s G width)|constructor]. }
  constructor.
  - destruct v;
      [pose proof (boundary (var 3) (var 1) a_type b_type) as formed
      |pose proof (boundary (var 1) (var 3) b_type a_type) as formed];
      unfold FullStarClassifierFormation.arrow_equation_type in formed;
      rewrite !FullStarClassifierFormation.wk_pull_part in formed;
      unfold E, q in formed;
      rewrite <- !(FullStarClassifierFormation.family_projection_shift F 0 F_width ltac:(lia)),
        <- !(FullStarClassifierFormation.family_projection_shift F 1 F_width ltac:(lia)) in formed;
      exact formed.
  - change (Forall (derivable Σ) (families_ok Δ [Fibration (wk 6 X) v s F; Fibration (wk 6 X) v s F])).
    apply Forall_app. now split.
Qed.

Theorem full_star_core_arrows_base_generators Σ Γ C X p v s G :
  let H := full_star_core_arrows C X p (Fam v s G) in
  let W := gen H 0 in let q := gen H 1 in let a := gen H 2 in let b := gen H 4 in
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ q (maps [W] C)) /\
  derivable Σ (j_tm Γ a (maps [W] X)) /\
  derivable Σ (j_tm Γ b (maps [W] X)) /\
  derivable Σ (j_tm Γ (gen H 3) (eqm W C (thenm W X C a p) q)) /\
  derivable Σ (j_tm Γ (gen H 5) (eqm W C (thenm W X C b p) q)).
Proof.
  intros H W q a b object.
  repeat split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object.
  - change (1 < 8). lia.
  - change (maps [W] ((wk (length [W]) C)[! [W]]) = maps [W] C).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change (2 < 8). lia.
  - change (maps [W] ((wk (length [q;W]) X)[! [q;W]]) = maps [W] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change (4 < 8). lia.
  - change (maps [W] ((wk (length [gen H 3;a;q;W]) X)[! [gen H 3;a;q;W]]) = maps [W] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk.
  - change (3 < 8). lia.
  - change ((eqm (var 2) (wk 1 (wk 2 C))
      (thenm (var 2) (wk 1 (wk 2 X)) (wk 1 (wk 2 C)) (var 0) (wk 1 (wk 2 p))) (var 1))
        [^ [a;q;W]] = eqm W C (thenm W X C a p) q).
    unfold eqm, mapT. rewrite !wk_add, subst_eqT, InverseResidualSubstitution.subst_maps, subst_thenm.
    change (eqT (maps [W] ((wk (length [a;q;W]) C)[! [a;q;W]]))
      (thenm W ((wk (length [a;q;W]) X)[! [a;q;W]])
        ((wk (length [a;q;W]) C)[! [a;q;W]]) a ((wk (length [a;q;W]) p)[! [a;q;W]])) q = eqT (maps [W] C) (thenm W X C a p) q).
    now rewrite !SourceSubstitution.subst_args_cancel_wk.
  - change (5 < 8). lia.
  - change ((eqm (var 4) (wk 1 (wk 4 C))
      (thenm (var 4) (wk 1 (wk 4 X)) (wk 1 (wk 4 C)) (var 0) (wk 1 (wk 4 p))) (var 3))
        [^ [b;gen H 3;a;q;W]] = eqm W C (thenm W X C b p) q).
    unfold eqm, mapT. rewrite !wk_add, subst_eqT, InverseResidualSubstitution.subst_maps, subst_thenm.
    change (eqT (maps [W] ((wk (length [b;gen H 3;a;q;W]) C)[! [b;gen H 3;a;q;W]]))
      (thenm W ((wk (length [b;gen H 3;a;q;W]) X)[! [b;gen H 3;a;q;W]])
        ((wk (length [b;gen H 3;a;q;W]) C)[! [b;gen H 3;a;q;W]]) b
        ((wk (length [b;gen H 3;a;q;W]) p)[! [b;gen H 3;a;q;W]])) q = eqT (maps [W] C) (thenm W X C b p) q).
    now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem full_star_core_classifier_from_prefix Σ Γ Z es i v s G p C :
  definitions_ok Σ -> sliced [] Z [] es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  let H := full_star_core_arrows C (var i) p (Fam v s G) in
  derivable Σ (j_tm (sg_ctx es ++ Γ) (gen H 0) star) /\
  lies_over [] Z es (gen H 0) (gen H 1).
Proof.
  intros checked slice context projection lookup H.
  destruct (projected_el_family_typed Σ Γ es i v s G p C context projection lookup)
    as (bound & width & X_type & family & p_type).
  assert (projection_base : p = var (i-1) /\ C = core_at es Z).
  { rewrite <- (app_nil_r es) in projection, lookup |- *.
    exact (projected_el_core_projection [] Z [] es i (Fam v s G) p C slice projection lookup bound). }
  destruct projection_base as [p_eq C_eq].
  assert (C_type : derivable Σ (j_tm (sg_ctx es ++ Γ) C star)).
  { rewrite p_eq in p_type.
    apply term_derivation_iff in p_type as (ps & rule & premises).
    pose proof (variable_rule_formation _ _ _ _ _ checked rule premises) as p_formed.
    apply maps_formation_iff in p_formed as [_ objects]. exact (Logic.proj1 objects). }
  split.
  - exact (full_star_core_arrows_formed Σ _ C (var i) p v s G checked width C_type X_type p_type family).
  - pose proof (Logic.proj2 (is_carrier_iff es i) bound) as located.
    pose proof (sliced_carrier_declaration [] Z [] es slice i located) as declared.
    rewrite app_nil_r in declared.
    destruct declared as (j & A & position & slot & projection_type).
    assert (declaration : CarrierProjectionStep.carrier_declaration Z es i)
      by (exists j,A; now repeat split).
    unfold H. rewrite p_eq, C_eq. replace (i-1) with j by lia.
    apply full_star_core_arrows_lies_over; assumption.
Qed.

Theorem full_star_core_arrows_family_generators Σ Γ C X p0 v s G :
  let F := Fam v s G in
  let H := full_star_core_arrows C X p0 F in
  let E := fam_total F in let p := fam_map F in
  let '(a, b) := match v with
    | Cart => (gen H 2, gen H 4) | Cocart => (gen H 4, gen H 2) end in
  let P := pull_sg E (gen H 0) X p b in let Q := pull_sg E (gen H 0) X p a in
  length G = fib_size ->
  derivable Σ (j_tm Γ (gen H 0) star) ->
  derivable Σ (j_tm Γ (gen H 6) (maps [gen P 0] (gen Q 0))) /\
  derivable Σ (j_tm Γ (gen H 7)
    (eqm (gen P 0) (gen H 0) (thenm (gen P 0) (gen Q 0) (gen H 0) (gen H 6) (gen Q 2)) (gen P 2))).
Proof.
  intros F H E p.
  destruct v; cbn beta iota; intros P Q width object.
  all: split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact object.
  all: try (change (6 < 8); lia); try (change (7 < 8); lia).
  all: unfold Q, P.
  all: let source := constr:(fun i => pull
    (part_of (map (wk 6) G) 0) (var 5) (wk 6 X)
    (part_of (map (wk 6) G) 1) (var i)) in
    let displayed := constr:(fun i j => maps [source i] (source j)) in
    match goal with
    | |- _ = ?A =>
      first [change ((displayed 3 1)[^ [gen H 5; gen H 4; gen H 3; gen H 2; gen H 1; gen H 0]] = A)
            |change ((displayed 1 3)[^ [gen H 5; gen H 4; gen H 3; gen H 2; gen H 1; gen H 0]] = A)
            |idtac]
    end.
  all: cbn beta zeta.
  all: try solve [clearbody H; apply FullStarClassifierTyping.pulled_arrow_map_instance; exact width].
  all: let source := constr:(fun i => pull_sg
    (part_of (map (wk 1) (map (wk 6) G)) 0) (var 6) (wk 1 (wk 6 X))
    (part_of (map (wk 1) (map (wk 6) G)) 1) (var i)) in
    let displayed := constr:(fun i j =>
      let A := source i in let B := source j in
      eqm (gen A 0) (var 6) (thenm (gen A 0) (gen B 0) (var 6) (var 0) (gen B 2)) (gen A 2)) in
    match goal with
    | |- _ = ?T =>
      first [change ((displayed 4 2)[^ [gen H 6; gen H 5; gen H 4; gen H 3; gen H 2; gen H 1; gen H 0]] = T)
            |change ((displayed 2 4)[^ [gen H 6; gen H 5; gen H 4; gen H 3; gen H 2; gen H 1; gen H 0]] = T)]
    end.
  all: cbn beta zeta.
  all: assert (composed : map (wk 1) (map (wk 6) G) = map (wk 7) G)
    by (rewrite map_map; apply map_ext; apply wk_add).
  all: rewrite composed, wk_add.
  all: clearbody H.
  all: apply FullStarClassifierTyping.pulled_arrow_square_instance; exact width.
Qed.
