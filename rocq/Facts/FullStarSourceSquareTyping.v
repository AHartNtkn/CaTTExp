(* Projection equations of the directed source change (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping Def19FamilyBoundaryActions
  InverseResidualSubstitution PasteSubstitution Presupposition RunSound SubstitutionJudgment
  ContractionReflexivity EqualityTelescopeFormation PullbackPairProjection SquareResultCongruence
  NamedTermSubstitution SelfPullDataSubstitution SelfPullSupportingCoherences SourceSubstitution TypedRenaming RenamingSound ProductProjectionTyping ResultTypeFormation ResidualFormation TermFormation TransportSourceSquare PullbackSquarePastingLaws UnaryArrowTransport.
Import ListNotations.

Local Definition total_parameters :=
  [star; star; star; star; mapT (var 0) (var 1); mapT (var 1) (var 2);
    mapT (var 0) (var 2); mapT (var 2) (var 3);
    eqm (var 0) (var 2) (thenm (var 0) (var 1) (var 2) (var 4) (var 5)) (var 6)].

Local Definition total_comparison_type W P E X k e e' p :=
  eqm W X (thenm W P X k (thenm P E X e p)) (thenm W E X e' p).

Local Lemma total_template_typed Σ :
  let i := var in
  derivable Σ (j_tm (tel_ctx total_parameters)
   (source_square_total_beta (i 8) (i 7) (i 6) (i 5) (i 4) (i 3) (i 2) (i 1) (i 0))
   (total_comparison_type (i 8) (i 7) (i 6) (i 5) (i 4) (i 3) (i 2) (i 1))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma source_square_total_beta_substitution f W P E X k e e' p beta :
  sub f (source_square_total_beta W P E X k e e' p beta) =
  source_square_total_beta (sub f W) (sub f P) (sub f E) (sub f X)
    (sub f k) (sub f e) (sub f e') (sub f p) (sub f beta).
Proof.
  unfold source_square_total_beta, TransportSourceSquare.post, eqm, mapT. cbn zeta.
  rewrite subst_glue, filler_h1_substitution. cbn [sub_args map].
  now rewrite filler_post_eqT_substitution, filler_assoc_substitution, !subst_thenm.
Qed.

Theorem full_star_source_square_total_typed Σ Γ W P E X k e e' p beta :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W P)) -> derivable Σ (j_tm Γ e (mapT P E)) ->
  derivable Σ (j_tm Γ e' (mapT W E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ beta (eqm W E (thenm W P E k e) e')) ->
  derivable Σ (j_tm Γ (source_square_total_beta W P E X k e e' p beta)
    (total_comparison_type W P E X k e e' p)).
Proof.
  intros checked W_type P_type E_type X_type k_type e_type e'_type p_type beta_type.
  set (args := [beta; p; e'; e; k; X; E; P; W]).
  pose proof (total_template_typed Σ) as template. cbn zeta in template.
  assert (arguments : derivable Σ (j_sub Γ args (tel_ctx total_parameters))).
  { apply substitution_iff. split.
    - exact (term_context _ _ _ _ template).
    - unfold args, total_parameters.
      repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ arguments template) as instance.
  unfold total_comparison_type, eqm, mapT in instance.
  rewrite source_square_total_beta_substitution, subst_eqT, InverseResidualSubstitution.subst_maps,
    !subst_thenm in instance.
  exact instance.
Qed.

(* The projection squares in the comma comparison are unary equalities,
   so their congruence uses the last gap. *)
Lemma full_star_square_congruence_typed Σ Γ W X a b U Y c d body x y e :
  definitions_ok Σ ->
  let A := eqm W X a b in let B := eqm U Y c d in
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Γ B) ->
  derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B)) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ e (eqT A x y)) ->
  derivable Σ (j_tm Γ (projected_congruence A B x body y e)
    (eqT B (body[! [x]]) (body[! [y]]))).
Proof.
  intros checked A B A_type B_type body_type x_type y_type e_type.
  change (derivable Σ (j_tm Γ (square_result_congruence 1 A B body x y e)
    (eqT B (body[! [x]]) (body[! [y]])))).
  apply constant_result_congruence_typed; try assumption.
  - eapply derive; [apply r_side; cbn; auto|constructor].
  - intros z z_type. apply (refl_at_typed Σ Γ 1 B z z).
    exact (equality_type_formation_at_last_gap Σ Γ B z z B_type z_type z_type).
Qed.

Local Definition cancel_parameters :=
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
    eqm (var 0) (var 1) (var 2) (var 3); eqm (var 0) (var 1) (var 3) (var 4)].

Local Definition cancel_type W X a b c l z :=
  let back := reverse_map_equality W X a b l in
  let out := PullbackSquarePastingLaws.chain W X a b c l z in
  eqq W X b c (PullbackSquarePastingLaws.chain W X b a c back out) z.

Local Lemma cancel_type_substitution f W X a b c l z :
  sub_ty f (cancel_type W X a b c l z) =
  cancel_type (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f l) (sub f z).
Proof.
  unfold cancel_type, eqq, eqm, mapT, PullbackSquarePastingLaws.chain. cbn zeta.
  rewrite !subst_eqT, !subst_glue, !subst_mH; cbn [sub_args map].
  now rewrite reverse_map_equality_substitution.
Qed.

Lemma full_star_cancel_concatenation_typed Σ Γ W X a b c l z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a b)) -> derivable Σ (j_tm Γ z (eqm W X b c)) ->
  derivable Σ (j_tm Γ (TransportSourceSquare.cancel_whisker W X a b c l z)
    (cancel_type W X a b c l z)).
Proof.
  intros W_type X_type a_type b_type c_type l_type z_type.
  set (A := cancel_type (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [z; l; c; b; a; X; W]).
  assert (result : A[^args] = cancel_type W X a b c l z).
  { unfold A. now rewrite cancel_type_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh (tel_ctx cancel_parameters) A args) (A[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 28).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, cancel_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition association_parameters :=
  [star; star; star; star; mapT (var 0) (var 1); mapT (var 1) (var 2); mapT (var 2) (var 3)].

Local Definition association_type W P E X k e p :=
  let flat := thenm W E X (thenm W P E k e) p in
  let nested := thenm W P X k (thenm P E X e p) in
  eqq W X nested flat (assoc W P E X k e p)
    (reverse_map_equality W X flat nested (assoc3 W P E X k e p)).

Local Lemma association_type_substitution f W P E X k e p :
  sub_ty f (association_type W P E X k e p) =
  association_type (sub f W) (sub f P) (sub f E) (sub f X) (sub f k) (sub f e) (sub f p).
Proof.
  unfold association_type, eqq, eqm, mapT. cbn zeta.
  rewrite !subst_eqT, filler_assoc_substitution, reverse_map_equality_substitution, subst_assoc3.
  now rewrite !subst_thenm.
Qed.

Lemma full_star_association_directions_typed Σ Γ W P E X k e p :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W P)) -> derivable Σ (j_tm Γ e (mapT P E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (TransportSourceSquare.assoc_orientation W P E X k e p)
    (association_type W P E X k e p)).
Proof.
  intros W_type P_type E_type X_type k_type e_type p_type.
  set (A := association_type (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [p; e; k; X; E; P; W]).
  assert (result : A[^args] = association_type W P E X k e p).
  { unfold A. now rewrite association_type_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh (tel_ctx association_parameters) A args) (A[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 28).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, association_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition normalize_start_parameters :=
  let i := var in
  [star; star; mapT (i 0) (i 1); mapT (i 0) (i 1); mapT (i 0) (i 1);
    mapT (i 0) (i 1); mapT (i 0) (i 1); mapT (i 0) (i 1);
    eqm (i 0) (i 1) (i 2) (i 3); eqm (i 0) (i 1) (i 5) (i 4);
    eqm (i 0) (i 1) (i 2) (i 6); eqm (i 0) (i 1) (i 5) (i 7);
    eqm (i 0) (i 1) (i 3) (i 4); eqm (i 0) (i 1) (i 4) (i 5);
    eqq (i 0) (i 1) (i 4) (i 5) (i 13)
      (reverse_map_equality (i 0) (i 1) (i 5) (i 4) (i 9))].

Local Lemma normalize_start_substitution f W X L A B R C D ka kb l r w kb_inv :
  sub_ty f (TransportSourceSquare.start_shape W X L A B R C D ka kb l r w kb_inv) =
  TransportSourceSquare.start_shape (sub f W) (sub f X) (sub f L) (sub f A) (sub f B) (sub f R)
    (sub f C) (sub f D) (sub f ka) (sub f kb) (sub f l) (sub f r) (sub f w) (sub f kb_inv).
Proof.
  unfold TransportSourceSquare.start_shape, TransportSourceSquare.chain, PullbackSquarePastingLaws.chain, eqq, eqm, mapT.
  cbn zeta. rewrite !subst_eqT.
  repeat (rewrite subst_glue, subst_mH; cbn [sub_args map]).
  rewrite !reverse_map_equality_substitution, subst_three, subst_mH.
  repeat (rewrite subst_glue, subst_mH; cbn [sub_args map]).
  reflexivity.
Qed.

Lemma full_star_normalize_square_start_typed Σ Γ W X L A B R C D ka kb l r w kb_inv comparison :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ L (mapT W X)) -> derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ R (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ ka (eqm W X L A)) -> derivable Σ (j_tm Γ kb (eqm W X R B)) ->
  derivable Σ (j_tm Γ l (eqm W X L C)) -> derivable Σ (j_tm Γ r (eqm W X R D)) ->
  derivable Σ (j_tm Γ w (eqm W X A B)) -> derivable Σ (j_tm Γ kb_inv (eqm W X B R)) ->
  derivable Σ (j_tm Γ comparison (eqq W X B R kb_inv (reverse_map_equality W X R B kb))) ->
  derivable Σ (j_tm Γ (TransportSourceSquare.start_normalize W X L A B R C D ka kb l r w kb_inv comparison)
    (TransportSourceSquare.start_shape W X L A B R C D ka kb l r w kb_inv)).
Proof.
  intros W_type X_type L_type A_type B_type R_type C_type D_type ka_type kb_type l_type r_type
    w_type kb_inv_type comparison_type.
  set (T := TransportSourceSquare.start_shape (var 14) (var 13) (var 12) (var 11) (var 10)
    (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1)).
  set (args := [comparison; kb_inv; w; r; l; kb; ka; D; C; R; B; A; L; X; W]).
  assert (result : T[^args] = TransportSourceSquare.start_shape W X L A B R C D ka kb l r w kb_inv).
  { unfold T. now rewrite normalize_start_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh (tel_ctx normalize_start_parameters) T args) (T[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 40 30).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, normalize_start_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition chain_parameters :=
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
    eqm (var 0) (var 1) (var 2) (var 3); eqm (var 0) (var 1) (var 3) (var 4)].

Lemma full_star_map_chain_typed Σ Γ W X a b c h k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) -> derivable Σ (j_tm Γ k (eqm W X b c)) ->
  derivable Σ (j_tm Γ (PullbackSquarePastingLaws.chain W X a b c h k) (eqm W X a c)).
Proof.
  intros W_type X_type a_type b_type c_type h_type k_type.
  set (A := eqm (var 6) (var 5) (var 4) (var 2)).
  set (args := [k; h; c; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh (tel_ctx chain_parameters) A args) (A[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 23 18).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, chain_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma chain_substitution f W X a b c h k :
  sub f (PullbackSquarePastingLaws.chain W X a b c h k) =
  PullbackSquarePastingLaws.chain (sub f W) (sub f X) (sub f a) (sub f b) (sub f c)
    (sub f h) (sub f k).
Proof. unfold PullbackSquarePastingLaws.chain. now rewrite subst_glue, subst_mH. Qed.

Lemma full_star_reverse_association_typed Σ Γ W P E X k e p z' l :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W P)) -> derivable Σ (j_tm Γ e (mapT P E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z' (mapT W X)) ->
  let nested := thenm W P X k (thenm P E X e p) in
  let flat := thenm W E X (thenm W P E k e) p in
  let forward := assoc W P E X k e p in
  let backward := reverse_map_equality W X flat nested (assoc3 W P E X k e p) in
  derivable Σ (j_tm Γ l (eqm W X flat z')) ->
  derivable Σ (j_tm Γ (TransportSourceSquare.reverse_assoc_compare W P E X k e p z' l)
    (eqq W X nested z' (PullbackSquarePastingLaws.chain W X nested flat z' forward l)
      (PullbackSquarePastingLaws.chain W X nested flat z' backward l))).
Proof.
  intros checked W_type P_type E_type X_type k_type e_type p_type z'_type nested flat forward backward l_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ P_type E_type X_type e_type p_type) as ep_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type P_type X_type k_type ep_type) as nested_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type P_type E_type k_type e_type) as ke_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type E_type X_type ke_type p_type) as flat_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ W_type P_type E_type X_type k_type e_type p_type) as assoc3_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type X_type flat_type nested_type assoc3_type) as backward_type.
  pose proof (full_star_association_directions_typed _ _ _ _ _ _ _ _ _ W_type P_type E_type X_type
    k_type e_type p_type) as compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked compare)) as compare_type.
  set (A := eqm W X nested flat).
  set (B := eqm W X nested z').
  assert (B_type : derivable Σ (j_ty Γ B)).
  { unfold B, eqm. apply EqualityTelescopeFormation.equality_type_formation_at_last_gap;
      [|exact nested_type|exact z'_type].
    apply ResidualFormation.maps_formation_iff. split; [exact (term_context _ _ _ _ W_type)|].
    split; [exact X_type|now constructor]. }
  assert (A_type : derivable Σ (j_ty Γ A)).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked backward_type)). }
  assert (context : derivable Σ (j_ctx (A :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (forward_type : derivable Σ (j_tm Γ forward A)).
  { destruct (reflexivity_cell_premises _ _ _ _ _ _ _ compare_type) as [_ [first _]]. exact first. }
  set (body := PullbackSquarePastingLaws.chain (wk 1 W) (wk 1 X) (wk 1 nested)
    (wk 1 flat) (wk 1 z') (var 0) (wk 1 l)).
  assert (body_type : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B))).
  { pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context W_type) as W'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context X_type) as X'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context nested_type) as nested'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context flat_type) as flat'.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context z'_type) as z''.
    pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked context l_type) as l'.
    pose proof (variable_derivable Σ _ 0 A context eq_refl) as input.
    exact (full_star_map_chain_typed _ _ _ _ _ _ _ _ _ W' X' nested' flat' z'' input l'). }
  pose proof (full_star_square_congruence_typed Σ Γ W X nested flat W X nested z' body
    forward backward _ checked A_type B_type body_type forward_type backward_type compare) as image.
  unfold body in image. rewrite !chain_substitution in image.
  pose proof (fun t => SourceSubstitution.subst_args_cancel_wk [forward] t) as cancel_forward.
  pose proof (fun t => SourceSubstitution.subst_args_cancel_wk [backward] t) as cancel_backward.
  cbn [length] in cancel_forward, cancel_backward.
  rewrite !cancel_forward, !cancel_backward in image.
  exact image.
Qed.
