(* Pasting the original and rebased source squares (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.

Local Definition square_path_parameters :=
  let i := var in
  let square := eqm (i 0) (i 1) (i 2) (i 3) in
  [star; star; mapT (i 0) (i 1); mapT (i 0) (i 1);
   square; square; square; square; square;
   eqT square (i 4) (i 5); eqT square (i 5) (i 6);
   eqT square (i 7) (i 6); eqT square (i 7) (i 8)].

Lemma full_star_square_path_typed Σ Γ W X a b x0 x1 x2 x3 x4 e01 e12 e32 e34 :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  let T := eqm W X a b in
  derivable Σ (j_tm Γ x0 T) -> derivable Σ (j_tm Γ x1 T) ->
  derivable Σ (j_tm Γ x2 T) -> derivable Σ (j_tm Γ x3 T) -> derivable Σ (j_tm Γ x4 T) ->
  derivable Σ (j_tm Γ e01 (eqT T x0 x1)) -> derivable Σ (j_tm Γ e12 (eqT T x1 x2)) ->
  derivable Σ (j_tm Γ e32 (eqT T x3 x2)) -> derivable Σ (j_tm Γ e34 (eqT T x3 x4)) ->
  derivable Σ (j_tm Γ (glue (view T) [x0;x1;x2;x3;x4] [(0,1,e01);(1,2,e12);(3,2,e32);(3,4,e34)] 0 4)
    (eqT T x0 x4)).
Proof.
  intros W_type X_type a_type b_type T x0_type x1_type x2_type x3_type x4_type
    e01_type e12_type e32_type e34_type.
  set (A := eqq (var 12) (var 11) (var 10) (var 9) (var 8) (var 4)).
  set (args := [e34;e32;e12;e01;x4;x3;x2;x1;x0;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh (tel_ctx square_path_parameters) A args) (A[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 32 24).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, square_path_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition rebased_path_parameters :=
  let i := var in
  [star; star; mapT (i 0) (i 1); mapT (i 0) (i 1); mapT (i 0) (i 1); mapT (i 0) (i 1);
   eqm (i 0) (i 1) (i 3) (i 2); eqm (i 0) (i 1) (i 3) (i 4); eqm (i 0) (i 1) (i 4) (i 5)].

Lemma full_star_rebased_path_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X b a)) -> derivable Σ (j_tm Γ q (eqm W X b c)) ->
  derivable Σ (j_tm Γ r (eqm W X c d)) ->
  derivable Σ (j_tm Γ (glue (H1 W X) [a;b;c;d] [(1,0,p);(1,2,q);(2,3,r)] 0 3) (eqm W X a d)).
Proof.
  intros W_type X_type a_type b_type c_type d_type p_type q_type r_type.
  set (A := eqm (var 8) (var 7) (var 6) (var 3)).
  set (args := [r;q;p;d;c;b;a;X;W]).
  change (derivable Σ (j_tm Γ (coh (tel_ctx rebased_path_parameters) A args) (A[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 26 22).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, rebased_path_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions PullbackPairProjection FullStarSourceSquareTyping PasteSubstitution
  RenamingSound ResultTypeFormation SourceSubstitution TypedRenaming.

Local Lemma chain_substitutes f W X a b c h k :
  sub f (PullbackSquarePastingLaws.chain W X a b c h k) =
  PullbackSquarePastingLaws.chain (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f h) (sub f k).
Proof. unfold PullbackSquarePastingLaws.chain. now rewrite subst_glue, subst_mH. Qed.

Lemma full_star_chain_congruence_typed Σ Γ W X a b c p q q' e :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) -> derivable Σ (j_tm Γ q' (eqm W X b c)) ->
  derivable Σ (j_tm Γ e (eqq W X b c q q')) ->
  let chain := PullbackSquarePastingLaws.chain in
  let body := chain (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 c) (wk 1 p) (var 0) in
  derivable Σ (j_tm Γ (projected_congruence (eqm W X b c) (eqm W X a c) q body q' e)
    (eqq W X a c (chain W X a b c p q) (chain W X a b c p q'))).
Proof.
  intros checked W_type X_type a_type b_type c_type p_type q_type q'_type e_type chain body.
  set (T := eqm W X b c).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked q_type)) as T_type.
  pose proof (full_star_map_chain_typed _ _ _ _ _ _ _ _ _ W_type X_type a_type b_type c_type p_type q_type) as chain_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked chain_type)) as B_type.
  assert (ctx : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 (eqm W X a c)))).
  { pose proof (variable_derivable Σ _ 0 T ctx eq_refl) as variable.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx W_type) as W'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx X_type) as X'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx a_type) as a'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx b_type) as b'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx c_type) as c'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx p_type) as p'.
    exact (full_star_map_chain_typed _ _ _ _ _ _ _ _ _ W' X' a' b' c' p' variable). }
  pose proof (full_star_square_congruence_typed Σ Γ W X b c W X a c body q q' e checked
    T_type B_type body_type q_type q'_type e_type) as result.
  unfold body, chain in result. rewrite !chain_substitutes in result.
  pose proof (SourceSubstitution.subst_args_cancel_wk [q]) as at_q.
  pose proof (SourceSubstitution.subst_args_cancel_wk [q']) as at_q'.
  cbn [length] in at_q, at_q'. now rewrite !at_q, !at_q' in result.
Qed.

Lemma full_star_rebased_congruence_typed Σ Γ W X a b c d p p' q r e :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X b a)) -> derivable Σ (j_tm Γ p' (eqm W X b a)) ->
  derivable Σ (j_tm Γ q (eqm W X b c)) -> derivable Σ (j_tm Γ r (eqm W X c d)) ->
  derivable Σ (j_tm Γ e (eqq W X b a p p')) ->
  let path := fun p => glue (H1 W X) [a;b;c;d] [(1,0,p);(1,2,q);(2,3,r)] 0 3 in
  let body := glue (H1 (wk 1 W) (wk 1 X)) [wk 1 a;wk 1 b;wk 1 c;wk 1 d]
    [(1,0,var 0);(1,2,wk 1 q);(2,3,wk 1 r)] 0 3 in
  derivable Σ (j_tm Γ (projected_congruence (eqm W X b a) (eqm W X a d) p body p' e)
    (eqq W X a d (path p) (path p'))).
Proof.
  intros checked W_type X_type a_type b_type c_type d_type p_type p'_type q_type r_type e_type path body.
  set (T := eqm W X b a).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as T_type.
  pose proof (full_star_rebased_path_typed _ _ _ _ _ _ _ _ _ _ _ W_type X_type a_type b_type c_type d_type
    p_type q_type r_type) as path_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked path_type)) as B_type.
  assert (ctx : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 (eqm W X a d)))).
  { pose proof (variable_derivable Σ _ 0 T ctx eq_refl) as variable.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx W_type) as W'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx X_type) as X'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx a_type) as a'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx b_type) as b'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx c_type) as c'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx d_type) as d'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx q_type) as q'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx r_type) as r'.
    exact (full_star_rebased_path_typed _ _ _ _ _ _ _ _ _ _ _ W' X' a' b' c' d' variable q' r'). }
  pose proof (full_star_square_congruence_typed Σ Γ W X b a W X a d body p p' e checked
    T_type B_type body_type p_type p'_type e_type) as result.
  unfold body in result. rewrite !subst_glue, !filler_h1_substitution in result.
  cbn [sub_args map] in result.
  pose proof (SourceSubstitution.subst_args_cancel_wk [p]) as at_p.
  pose proof (SourceSubstitution.subst_args_cancel_wk [p']) as at_p'.
  cbn [length] in at_p, at_p'. now rewrite !at_p, !at_p' in result.
Qed.
