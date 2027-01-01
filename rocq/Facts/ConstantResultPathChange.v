(* Congruence of constant-result application under a change of equality witness. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivityTyping
  EqualityPathTransport
  EqualityActionComputation EqualityCongruenceTyping EqualityPointElimination EqualityTelescopeFormation
  Presupposition RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation
  SourceSubstitution SquareResultCongruence SubstitutionJudgment TypedRenaming.
Import ListNotations.

Section Body.
Context (g : nat) (A B : ty) (u v F : tm).
Local Definition T := cell Eq g A u v.
Local Definition R := eqT B (F[! [u]]) (F[! [v]]).
Local Definition symbol := fun i => var (1+i).
Local Definition lifted := sub (up_sub 1 symbol) F.
Local Definition point_action := square_result_congruence g A B F u v.
Local Definition body :=
  square_result_congruence g (wk_ty 1 A) (wk_ty 1 B) lifted (wk 1 u) (wk 1 v) (var 0).

Definition constant_result_path_change p q c :=
  square_result_congruence g T R body p q c.

Local Lemma lifted_at t : sub (up_sub 1 (at_ [t])) lifted = F.
Proof.
  unfold lifted,symbol. transitivity (sub (up_sub 1 var) F).
  - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [t] (var i)).
  - apply sub_tm_identity,up_sub_identity. intros i; reflexivity.
Qed.
Local Lemma body_at t : body[! [t]] = point_action t.
Proof.
  unfold body,point_action. rewrite constant_result_congruence_substitution, lifted_at,
    !EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.
Theorem constant_result_path_change_typed Sigma Gamma p q c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  (forall t, derivable Sigma (j_tm Gamma t B) -> derivable Sigma (j_tm Gamma (reflT B t) (eqT B t t))) ->
  (forall t, derivable Sigma (j_tm (T :: Gamma) t (wk_ty 1 B)) ->
    derivable Sigma (j_tm (T :: Gamma) (reflT (wk_ty 1 B) t) (eqT (wk_ty 1 B) t t))) ->
  (forall t, derivable Sigma (j_tm Gamma t R) -> derivable Sigma (j_tm Gamma (reflT R t) (eqT R t t))) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma p T) ->
  derivable Sigma (j_tm Gamma q T) ->
  derivable Sigma (j_tm Gamma c (eqT T p q)) ->
  derivable Sigma (j_tm Gamma (constant_result_path_change p q c) (eqT R (point_action p) (point_action q))).
Proof.
  intros checked A_type B_type A_gap B_refl B_refl' R_refl F_type u_type v_type p_type q_type c_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as T_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F u v p
    checked A_type B_type A_gap B_refl F_type u_type v_type p_type) as action_p.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked action_p)) as R_type.
  assert (T_gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (T :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [T] _ _ checked frame v_type) as v'.
  pose proof (variable_derivable Sigma (T :: Gamma) 0 T frame eq_refl) as edge.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as A_type'.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [T] B checked frame B_type) as B_type'.
  assert (A_gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in A_gap. }
  pose proof (constant_body_weaken_under_input Sigma Gamma [T] A B F checked frame F_type) as F'.
  pose proof (constant_result_congruence_typed Sigma (T :: Gamma) g (wk_ty 1 A) (wk_ty 1 B) lifted
    (wk 1 u) (wk 1 v) (var 0) checked A_type' B_type' A_gap' B_refl' F' u' v' edge) as lifted_action.
  assert (shape : forall t, lifted[! [wk 1 t]] = wk 1 (F[! [t]])).
  { intro t. unfold lifted,symbol.
    rewrite (wk_as_sub 1 (F[! [t]])).
    transitivity (sub (fun i => sub (at_ [wk 1 t]) (up_sub 1 (fun j => var (1+j)) i)) F).
    - apply sub_tm_comp. reflexivity.
    - symmetry. apply sub_tm_comp. intros [|i]; [symmetry; exact (wk_as_sub 1 t)|].
      rewrite up_sub_shift. unfold at_ at 1. cbn [nth length]. replace (S i - 1) with i by lia. destruct i; symmetry; apply (SourceSubstitution.subst_args_cancel_wk [wk 1 t]). }
  assert (body_type : derivable Sigma (j_tm (T :: Gamma) body (wk_ty 1 R))).
  { unfold wk_ty,R. rewrite ren_ty_as_sub,subst_eqT, <- !wk_as_sub.
    rewrite !shape in lifted_action. unfold wk_ty in lifted_action. rewrite (ren_ty_as_sub (Nat.add 1) B) in lifted_action. unfold body,wk_ty. rewrite (ren_ty_as_sub (Nat.add 1) B). exact lifted_action. }
  rewrite (formed_higher_equality_type Sigma Gamma g A u v _ _ T_type) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g T R body p q c
    checked T_type R_type T_gap R_refl body_type p_type q_type c_type) as result.
  now rewrite !body_at in result.
Qed.
End Body.
