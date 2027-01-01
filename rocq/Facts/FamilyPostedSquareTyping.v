(* The dependent family comparison read off a compatible posted square (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping Def19FamilyBoundaryActions
  DependentPairPathTyping DependentPairPaths EqualityTelescopeFormation FamilyMapPastingTyping
  FamilyPairEqualityReadback PasteSubstitution Presupposition ProductProjectionTyping PullbackConeComparison
  PullbackPairProjection PullbackSquarePastingLaws RenamingSound ResultTypeFormation SourceSubstitution SphereBridgeTyping
  SquareResultCongruence SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Facts Require Import TypedRenaming.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation posted := FamilyPairEqualityReadback.posted.

Local Lemma posted_reversal_typed Σ Γ W E X p f e ε :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ f (mapT W E)) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ ε (eqm W E f e)) ->
  let l := thenm W E X f p in let r := thenm W E X e p in
  derivable Σ (j_tm Γ (FamilyPairEqualityReadback.posted_reversal W E X p f e ε)
    (eqq W X r l
      (posted W E X p e f (reverse_map_equality W E f e ε))
      (reverse_map_equality W X l r (posted W E X p f e ε)))).
Proof.
  intros W_type E_type X_type p_type f_type e_type ε_type l r.
  set (template := FamilyPairEqualityReadback.posted_reversal (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
  set (D := match template with coh D _ _ => D | _ => [] end).
  set (C := match template with coh _ C _ => C | _ => star end).
  set (args := [ε;e;f;p;X;E;W]).
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 33 26).
  1,2: vm_compute; reflexivity.
  unfold D, template, args, FamilyPairEqualityReadback.posted_reversal.
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma cancel_posted_square_typed Σ Γ backwards W X a b z p c d same :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) ->
  derivable Σ (j_tm Γ c (eqm W X b z)) -> derivable Σ (j_tm Γ d (eqm W X a z)) ->
  derivable Σ (j_tm Γ same (eqq W X a z (PullbackSquarePastingLaws.chain W X a b z p c) d)) ->
  derivable Σ (j_tm Γ (FamilyPairEqualityReadback.beta_square_cancel backwards W X a b z p c d same)
    (if backwards then
       eqq W X a z (glue (H1 W X) [a;b;z] [(1,0,reverse_map_equality W X a b p);(1,2,c)] 0 2) d
     else
       eqq W X b z (glue (H1 W X) [b;a;z] [(1,0,p);(1,2,d)] 0 2) c)).
Proof.
  intros W_type X_type a_type b_type z_type p_type c_type d_type same_type.
  set (template := FamilyPairEqualityReadback.beta_square_cancel backwards
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
  set (D := match template with coh D _ _ => D | _ => [] end).
  set (C := match template with coh _ C _ => C | _ => star end).
  set (args := [same;d;c;p;z;b;a;X;W]).
  destruct backwards.
  all: change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  all: apply (checked_pasting_coherence _ _ _ _ _ 36 26).
  1,2,4,5: vm_compute; reflexivity.
  all: unfold D, template, args, FamilyPairEqualityReadback.beta_square_cancel;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma backwards_pasted_path_congruence Σ Γ W X a b z u u' c h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ u (eqm W X b a)) -> derivable Σ (j_tm Γ u' (eqm W X b a)) ->
  derivable Σ (j_tm Γ c (eqm W X b z)) -> derivable Σ (j_tm Γ h (eqq W X b a u u')) ->
  let A := eqm W X b a in let B := eqm W X a z in
  let body := glue (H1 (wk 1 W) (wk 1 X)) [wk 1 a;wk 1 b;wk 1 z]
    [(1,0,var 0);(1,2,wk 1 c)] 0 2 in
  derivable Σ (j_tm Γ (projected_congruence A B u body u' h)
    (eqq W X a z (glue (H1 W X) [a;b;z] [(1,0,u);(1,2,c)] 0 2)
      (glue (H1 W X) [a;b;z] [(1,0,u');(1,2,c)] 0 2))).
Proof.
  intros checked W_type X_type a_type b_type z_type u_type u'_type c_type h_type A B body.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u_type)) as A_type.
  pose proof (FamilyMapPastingTyping.backwards_paste_typed Σ Γ W X a b z u c
    W_type X_type a_type b_type z_type u_type c_type) as first.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked first)) as B_type.
  pose proof (reflexivity_context_extend Σ Γ A A_type) as frame.
  pose proof (fun t C typed => weaken_typed_term_aligned Σ Γ [A] t C checked frame typed) as weaken.
  pose proof (weaken _ _ W_type) as W'.
  pose proof (weaken _ _ X_type) as X'.
  pose proof (weaken _ _ a_type) as a'.
  pose proof (weaken _ _ b_type) as b'.
  pose proof (weaken _ _ z_type) as z'.
  pose proof (weaken _ _ c_type) as c'.
  pose proof (variable_derivable Σ (A :: Γ) 0 A frame eq_refl) as path.
  assert (body_type : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 B))).
  { exact (FamilyMapPastingTyping.backwards_paste_typed _ _ _ _ _ _ _ _ _ W' X' a' b' z' path c'). }
  assert (gap : derivable Σ (j_side (s_gap Eq 1 A))) by (eapply derive; [apply r_side; cbn; auto|constructor]).
  assert (reflect : forall t, derivable Σ (j_tm Γ t B) -> derivable Σ (j_tm Γ (reflT B t) (eqT B t t))).
  { intros t t_type. apply (refl_at_typed _ _ 1 B t t).
    exact (equality_type_formation_at_last_gap Σ Γ B t t B_type t_type t_type). }
  pose proof (constant_result_congruence_typed Σ Γ 1 A B body u u' h checked A_type B_type gap
    reflect body_type u_type u'_type h_type) as path_congruence.
  unfold body in path_congruence. rewrite !subst_glue, !filler_h1_substitution in path_congruence.
  cbn [sub_args map] in path_congruence.
  pose proof (SourceSubstitution.subst_args_cancel_wk [u]) as erase.
  pose proof (SourceSubstitution.subst_args_cancel_wk [u']) as erase'.
  cbn [length] in erase, erase'. now rewrite !erase, !erase' in path_congruence.
Qed.

Local Lemma pasted_equation_chain_typed Σ Γ W X a z s t u v' p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ s (eqm W X a z)) -> derivable Σ (j_tm Γ t (eqm W X a z)) ->
  derivable Σ (j_tm Γ u (eqm W X a z)) -> derivable Σ (j_tm Γ v' (eqm W X a z)) ->
  derivable Σ (j_tm Γ p (eqq W X a z s t)) -> derivable Σ (j_tm Γ q (eqq W X a z t u)) ->
  derivable Σ (j_tm Γ r (eqq W X a z u v')) ->
  derivable Σ (j_tm Γ
    (glue (view (eqm W X a z)) [s;t;u;v'] [(0,1,p);(1,2,q);(2,3,r)] 0 3) (eqq W X a z s v')).
Proof.
  intros W_type X_type a_type z_type s_type t_type u_type v_type p_type q_type r_type.
  set (D := tel_ctx [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 3);
    eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
    eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
    eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)]).
  set (A := eqq (v 10) (v 9) (v 8) (v 7) (v 6) (v 3)).
  set (args := [r;q;p;v';u;t;s;z;a;X;W]).
  change (derivable Σ (j_tm Γ (coh D A args) (A[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 35 25).
  1,2: vm_compute; reflexivity.
  unfold D,args. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem family_pair_from_posted_square_typed Σ Γ (backwards : bool) W E X p z f e q c ε square :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ f (mapT W E)) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ q (eqm W X (thenm W E X f p) z)) ->
  derivable Σ (j_tm Γ c (eqm W X (thenm W E X e p) z)) ->
  derivable Σ (j_tm Γ ε (eqm W E f e)) ->
  let l := thenm W E X f p in let r := thenm W E X e p in
  derivable Σ (j_tm Γ square (eqq W X l z (PullbackSquarePastingLaws.chain W X l r z
    (posted W E X p f e ε) c) q)) ->
  let A := mapT W E in let B := PullbackPairProjection.family_condition W E X z p in
  let u := Pair A B f q in let v' := Pair A B e c in
  let '(source,target) := if backwards then (v',u) else (u,v') in
  let comparison := family_pair_from_posted_square backwards A B W E X p z f e q c ε square in
  derivable Σ (j_tm Γ (fst comparison) (eq_fst source target)) /\
  derivable Σ (j_tm Γ (snd comparison) (eq_snd source target (fst comparison))).
Proof.
  intros checked W_type E_type X_type p_type z_type f_type e_type q_type c_type ε_type l r square_type A B u v'.
  destruct backwards; intros comparison.
  - pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type E_type f_type e_type ε_type) as reversed.
    pose proof (sphere_post_equation_typed Σ Γ W E X e f _ p checked W_type E_type X_type e_type f_type
      reversed p_type) as posted_reverse.
    pose proof (sphere_post_equation_typed Σ Γ W E X f e ε p checked W_type E_type X_type f_type e_type
      ε_type p_type) as posted_forward.
    pose proof (thenm_typed Σ Γ W E X f p W_type E_type X_type f_type p_type) as l_type.
    pose proof (thenm_typed Σ Γ W E X e p W_type E_type X_type e_type p_type) as r_type.
    pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type X_type l_type r_type posted_forward) as flipped.
    pose proof (posted_reversal_typed Σ Γ W E X p f e ε
      W_type E_type X_type p_type f_type e_type ε_type) as commutes.
    pose proof (backwards_pasted_path_congruence Σ Γ W X l r z _ _ c _
      checked W_type X_type l_type r_type z_type posted_reverse flipped c_type commutes) as exchange.
    pose proof (moved_square_projection_typed Σ Γ W E X p z e f c _ checked W_type E_type X_type
      p_type z_type e_type f_type c_type reversed) as move.
    cbv zeta in move. rewrite family_condition_instance in move.
    pose proof (cancel_posted_square_typed Σ Γ true W X l r z _ c q square W_type X_type
      l_type r_type z_type posted_forward c_type q_type square_type) as cancel.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked move))) as (_ & moved_type & pasted_type & _).
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked cancel))) as (_ & short_type & _ & _).
    pose proof (pasted_equation_chain_typed Σ Γ W X l z _ _ _ q _ _ _
      W_type X_type l_type z_type moved_type pasted_type short_type q_type move exchange cancel) as comparison_type.
    split; [exact reversed|]. unfold eq_snd, u, v'. cbn [fst_ snd_ pS pT].
    unfold B. rewrite family_condition_instance. exact comparison_type.
  - pose proof (sphere_post_equation_typed Σ Γ W E X f e ε p checked W_type E_type X_type f_type e_type
      ε_type p_type) as posted_forward.
    pose proof (thenm_typed Σ Γ W E X f p W_type E_type X_type f_type p_type) as l_type.
    pose proof (thenm_typed Σ Γ W E X e p W_type E_type X_type e_type p_type) as r_type.
    pose proof (moved_square_projection_typed Σ Γ W E X p z f e q ε checked W_type E_type X_type
      p_type z_type f_type e_type q_type ε_type) as move.
    cbv zeta in move. rewrite family_condition_instance in move.
    pose proof (cancel_posted_square_typed Σ Γ false W X l r z _ c q square W_type X_type
      l_type r_type z_type posted_forward c_type q_type square_type) as cancel.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked move))) as (_ & moved_type & pasted_type & _).
    pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X r z _ _ c _ _
      W_type X_type r_type z_type moved_type pasted_type c_type move cancel) as comparison_type.
    split; [exact ε_type|]. unfold eq_snd, u, v'. cbn [fst_ snd_ pS pT].
    unfold B. rewrite family_condition_instance. exact comparison_type.
Qed.
