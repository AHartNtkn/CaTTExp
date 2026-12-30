(* Instantiating the natural pasting comparison at typed cone data. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution PasteSubstitution Presupposition SelfPullDataSubstitution
  SelfPullNatPasteTemplate SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma first_type_substitution f E X p W a b i U t k :
  sub_ty f (self_pull_first_type E X p W a b i U t k) =
  self_pull_first_type (sub f E) (sub f X) (sub f p) (sub f W) (sub f a)
    (sub f b) (sub f i) (sub f U) (sub f t) (sub f k).
Proof.
  unfold self_pull_first_type, self_pull_part.
  rewrite subst_eqm, subst_thenm, subst_self_carried by (cbn [length]; repeat constructor).
  reflexivity.
Qed.

Local Lemma second_type_substitution f E X p W a b i U t s k h1 :
  sub_ty f (self_pull_second_type E X p W a b i U t s k h1) =
  self_pull_second_type (sub f E) (sub f X) (sub f p) (sub f W) (sub f a)
    (sub f b) (sub f i) (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1).
Proof.
  unfold self_pull_second_type, self_pull_part.
  rewrite subst_eqm, subst_thenm, subst_self_carried by (cbn [length]; repeat constructor).
  reflexivity.
Qed.

Local Lemma paste_type_substitution f E X p W a b i U t s k h1 h2 :
  sub_ty f (self_pull_paste_type E X p W a b i U t s k h1 h2) =
  self_pull_paste_type (sub f E) (sub f X) (sub f p) (sub f W) (sub f a)
    (sub f b) (sub f i) (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  unfold self_pull_paste_type, self_pull_part. cbv zeta.
  rewrite subst_eqq, subst_self_carried, paste_substitution by (cbn [length]; repeat constructor).
  repeat rewrite subst_thenm. now rewrite subst_identity.
Qed.

Theorem nat_paste_typed Σ Γ E X p W a b i U t s k h1 h2 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (eqm W X (thenm W E X a p) (thenm W X X b (id_ob X)))) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ t (mapT U E)) ->
  derivable Σ (j_tm Γ s (mapT U X)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  let P := pull_sg E X X p (id_ob X) in let source := [i; b; a; W] in
  derivable Σ (j_tm Γ h1 (eqm W E (carried_ (part_at P source 1) [k; U]) (thenm W U E k t))) ->
  derivable Σ (j_tm Γ h2 (eqm W X (carried_ (part_at P source 2) [h1; k; t; U]) (thenm W U X k s))) ->
  derivable Σ (j_tm Γ (nat_paste E X p [i; b; a; W] [h2; h1; k; s; t; U])
    (self_pull_paste_type E X p W a b i U t s k h1 h2)).
Proof.
  intros registry E_typed X_typed p_typed W_typed a_typed b_typed i_typed U_typed t_typed s_typed
    k_typed P source h1_typed h2_typed.
  pose proof (self_pull_paste_template_typed Σ) as template.
  set (args := [h2; h1; k; s; t; U; i; b; a; W; p; X; E]).
  assert (input : derivable Σ (j_sub Γ args self_pull_paste_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - apply arguments_ext_iff. split; [|rewrite second_type_substitution; exact h2_typed].
      apply arguments_ext_iff. split; [|rewrite first_type_substitution; exact h1_typed].
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_ext_iff. split.
      + do 6 (apply arguments_ext_iff; split; [|assumption]).
        apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed).
      + rewrite subst_eqm. repeat rewrite subst_thenm. rewrite subst_identity. exact i_typed. }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ input template) as instance.
  rewrite nat_paste_substitution in instance by reflexivity.
  now rewrite paste_type_substitution in instance.
Qed.

Local Lemma contraction_endpoints Σ Γ t k gap A a b :
  definitions_ok Σ -> (match t with con _ _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ t (cell k gap A a b)) ->
  derivable Σ (j_tm Γ a A) /\ derivable Σ (j_tm Γ b A).
Proof.
  intros registry shape typed. destruct t; try contradiction.
  apply term_derivation_iff in typed as (ps & row & premises).
  eapply typed_cell_endpoints. exact (contraction_rule_formation _ _ _ _ _ _ _ _ registry row premises).
Qed.

Lemma nat_paste_endpoints_typed Σ Γ E X p W a b i U t s k h1 h2 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (nat_paste E X p [i; b; a; W] [h2; h1; k; s; t; U])
    (self_pull_paste_type E X p W a b i U t s k h1 h2)) ->
  let P := pull_sg E X X p (id_ob X) in
  let source := [i; b; a; W] in let morphism := [h2; h1; k; s; t; U] in
  let A := eqm W X (thenm W U X k (thenm U E X t p)) (thenm W U X k (thenm U X X s (id_ob X))) in
  derivable Σ (j_tm Γ (carried_ (part_at P source 3) morphism) A) /\
  derivable Σ (j_tm Γ (paste E X p source morphism) A).
Proof.
  intros registry comparison P source morphism A.
  exact (contraction_endpoints Σ Γ (nat_paste E X p source morphism) Eq 1 A _ _ registry I comparison).
Qed.
