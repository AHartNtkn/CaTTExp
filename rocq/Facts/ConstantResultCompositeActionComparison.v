(* Equality of actions persists after composition with a further open body. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping SimultaneousWhiskDiskTyping ConstantResultComposition ConstantResultCongruenceComposition ConstantResultPathChange ConstantResultNaturality EqualityDifferenceReadback EqualityPathTransport
  EqualityTargetTransportLaws EqualityTransportPrefixCancellation Presupposition ResultTypeFormation RenamingSound RenamingSyntax SourceSubstitution
  SquareResultCongruence.
Import ListNotations.

Section Compose.
Context (g : nat) (A0 B0 C0 : ty) (a a' b b' c c' H G x y p q e : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition C := cell Eq g C0 c c'.
Local Definition HG := compose_open_terms H G.
Local Definition image t := G[! [t]].
Local Definition gh t := H[! [image t]].
Local Definition B_path := cell Eq g B (image x) (image y).
Local Definition C_path := eqT C (gh x) (gh y).
Local Definition action_g := square_result_congruence g A B G x y.
Local Definition action_h := square_result_congruence g B C H (image x) (image y).
Local Definition both := square_result_congruence g A C HG x y.
Local Definition compared t := constant_result_congruence_composition g A0 B0 C0 a a' b b' c c' H G x y t.
Local Definition inside :=
  constant_result_path_change g B C (image x) (image y) H (action_g p) (action_g q) e.
Local Definition inside_final :=
  equality_path_rebase true g C_path (both p) (action_h (action_g p)) (action_h (action_g q))
    (compared p) inside.
Definition constant_result_composite_action_comparison :=
  equality_path_rebase false g C_path (both p) (action_h (action_g q)) (both q)
    inside_final (compared q).

Theorem constant_result_composite_action_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_ty Gamma C) ->
  derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) H (wk_ty 1 C)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma e (eqT (eqT B (image x) (image y)) (action_g p) (action_g q))) ->
  derivable Sigma (j_tm Gamma constant_result_composite_action_comparison
    (eqT (eqT C (HG[! [x]]) (HG[! [y]])) (both p) (both q))).
Proof.
  intros checked At Bt Ct Gt Ht xt yt pt qt et.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Gt xt) as imx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked Gt yt) as imy.
  assert (gap_A : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_B : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (B_shape : eqT B (image x) (image y) = B_path).
  { exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt). }
  assert (action_g_t : forall t, derivable Sigma (j_tm Gamma t (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (action_g t) B_path)).
  { intros t tt. rewrite <- B_shape. exact (constant_result_congruence_typed Sigma Gamma g A B G x y t
      checked At Bt gap_A (fun r => formed_higher_reflexivity_typed _ _ _ _ _ _ r Bt) Gt xt yt tt). }
  assert (action_h_t : forall t, derivable Sigma (j_tm Gamma t B_path) ->
    derivable Sigma (j_tm Gamma (action_h t) C_path)).
  { intros t tt. exact (constant_result_congruence_typed Sigma Gamma g B C H (image x) (image y) t
      checked Bt Ct gap_B (fun r => formed_higher_reflexivity_typed _ _ _ _ _ _ r Ct) Ht imx imy tt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (action_g_t _ pt))) as B_path_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (action_h_t _ (action_g_t _ pt)))) as C_path_t.
  pose proof (reflexivity_context_extend _ _ _ B_path_t) as frame.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [B_path] C checked frame Ct) as Ct'.
  assert (C_weak : wk_ty 1 C = cell Eq g (wk_ty 1 C0) (wk 1 c) (wk 1 c')).
  { unfold C, wk_ty. rewrite !ren_ty_as_sub, !wk_as_sub. reflexivity. }
  change (derivable Sigma (j_ty (B_path :: Gamma) (wk_ty 1 C))) in Ct'.
  rewrite C_weak in Ct'.
  assert (C_path_shape : C_path = cell Eq g C (gh x) (gh y)).
  { exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct). }
  assert (path_refl : forall t, derivable Sigma (j_tm Gamma t C_path) ->
    derivable Sigma (j_tm Gamma (reflT C_path t) (eqT C_path t t))).
  { rewrite C_path_shape in *. intros t tt. exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t C_path_t tt). }
  rewrite B_shape in et.
  pose proof (constant_result_path_change_typed g B C (image x) (image y) H Sigma Gamma
    (action_g p) (action_g q) e checked Bt Ct gap_B
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Ct)
    ltac:(rewrite C_weak; intros t tt;
      exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t Ct' tt))
    path_refl Ht imx imy (action_g_t _ pt) (action_g_t _ qt) et) as inside_t.
  assert (compared_t : forall t, derivable Sigma (j_tm Gamma t (cell Eq g A x y)) ->
    derivable Sigma (j_tm Gamma (compared t) (eqT C_path (both t) (action_h (action_g t))))).
  { intros t tt. pose proof (constant_result_congruence_composition_typed g A0 B0 C0 a a' b b' c c' H G x
      Sigma Gamma y t checked At Bt Ct xt yt tt Gt Ht) as typed.
    unfold ConstantResultCongruenceComposition.comparison_at in typed. exact typed. }
  assert (next_shape : forall t u, eqT C_path t u = cell Eq g C_path t u).
  { rewrite C_path_shape in *. intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ C_path_t). }
  assert (next_gap : derivable Sigma (j_side (s_gap Eq g C_path))).
  { rewrite C_path_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  pose proof (compared_t _ pt) as cmp_p.
  pose proof (compared_t _ qt) as cmp_q.
  fold inside action_h C_path in inside_t.
  rewrite next_shape in cmp_p, cmp_q, inside_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked cmp_p))) as [both_p _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked cmp_q))) as [both_q _].
  pose proof (equality_path_rebase_typed Sigma Gamma true g C_path (both p) (action_h (action_g p))
    (action_h (action_g q)) (compared p) inside checked C_path_t next_gap both_p
    (action_h_t _ (action_g_t _ pt)) (action_h_t _ (action_g_t _ qt)) cmp_p inside_t) as step.
  unfold HG at 1 2. rewrite !compose_open_terms_instance. fold gh C_path. rewrite next_shape.
  exact (equality_path_rebase_typed Sigma Gamma false g C_path (both p) (action_h (action_g q)) (both q)
    inside_final (compared q) checked C_path_t next_gap both_p (action_h_t _ (action_g_t _ qt)) both_q step cmp_q).
Qed.
End Compose.
