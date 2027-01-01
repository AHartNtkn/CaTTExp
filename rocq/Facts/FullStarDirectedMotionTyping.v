(* Typing precomposition and endpoint motion in the two transport orientations (Def 19, §8). *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate FullStarDirectedSource
  CompleteSubstitution ConeSubstitution ContractionReflexivity DirectedArrowEquality FibrationSubstitution EqualityTelescopeFormation PullbackPairProjection
  PasteSubstitution Presupposition PullbackSquarePastingLaws RenamingSound ResidualFormation ResultTypeFormation RunSound
  SourceSubstitution SquareResultCongruence SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport.
Import ListNotations.

Lemma full_star_move_oriented_typed Σ Γ v s W X a b A B l r z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ (move_oriented v s W X a b A B l r z) (arrv v s W X A B)).
Proof.
  intros W_type X_type a_type b_type A_type B_type l_type r_type z_type.
  destruct v; cbn [move_oriented arrv] in *.
  all: apply move_unary_arrow_typed; try assumption; destruct s; cbn; lia.
Qed.

Local Definition prefix_parameters v s :=
  let i := var in
  [star; star; star; mapT (i 0) (i 1); mapT (i 1) (i 2); mapT (i 1) (i 2);
    oriented_map_cell To v s (i 1) (i 2) (i 4) (i 5)].

Local Lemma prefix_template Σ v s :
  derivable Σ (j_tm (tel_ctx (prefix_parameters v s))
    (prefix_oriented v s (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))
    (arrv v s (var 6) (var 4) (thenm (var 6) (var 5) (var 4) (var 3) (var 2))
      (thenm (var 6) (var 5) (var 4) (var 3) (var 1)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 35 [] _ empty).
  destruct v, s; vm_compute; reflexivity.
Qed.

Lemma full_star_prefix_oriented_typed Σ Γ v s W M X k a b r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ M star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ k (mapT W M)) ->
  derivable Σ (j_tm Γ a (mapT M X)) -> derivable Σ (j_tm Γ b (mapT M X)) ->
  derivable Σ (j_tm Γ r (arrv v s M X a b)) ->
  derivable Σ (j_tm Γ (prefix_oriented v s W M X k a b r)
    (arrv v s W X (thenm W M X k a) (thenm W M X k b))).
Proof.
  intros checked W_type M_type X_type k_type a_type b_type r_type.
  set (args := [r;b;a;k;X;M;W]).
  assert (typed : derivable Σ (j_sub Γ args (tel_ctx (prefix_parameters v s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ (prefix_template Σ v s))|].
    unfold args, prefix_parameters. destruct v;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ typed (prefix_template Σ v s)) as image.
  unfold prefix_oriented in image.
  change (derivable Σ (j_tm Γ
    (term (sub_cel (at_ args) (pre (var 6) (var 3) (celv v s (var 5) (var 4) (var 2) (var 1) (var 0)))))
    ((arrv v s (var 6) (var 4) (thenm (var 6) (var 5) (var 4) (var 3) (var 2))
      (thenm (var 6) (var 5) (var 4) (var 3) (var 1)))[^args]))) in image.
  rewrite pre_celv_substitution in image.
  destruct v; exact image.
Qed.

Lemma full_star_motion_congruence_typed Σ Γ v s W X z a b l t u e :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X b a)) ->
  derivable Σ (j_tm Γ t (arrv v s W X z a)) -> derivable Σ (j_tm Γ u (arrv v s W X z a)) ->
  derivable Σ (j_tm Γ e (eqT (arrv v s W X z a) t u)) ->
  let refl := reflT (maps [W] X) z in
  let change_ := move_oriented v s W X z a z b refl l in
  let body := move_oriented v s (wk 1 W) (wk 1 X) (wk 1 z) (wk 1 a) (wk 1 z) (wk 1 b)
    (wk 1 refl) (wk 1 l) (var 0) in
  derivable Σ (j_tm Γ (projected_congruence (arrv v s W X z a) (arrv v s W X z b) t body u e)
    (eqT (arrv v s W X z b) (change_ t) (change_ u))).
Proof.
  intros checked W_type X_type z_type a_type b_type l_type t_type u_type e_type refl_ change_ body.
  set (T := arrv v s W X z a). set (B := arrv v s W X z b).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked t_type)) as T_type.
  assert (refl_type : derivable Σ (j_tm Γ refl_ (eqm W X z z))).
  { apply (refl_at_typed Σ Γ 1 (maps [W] X) z z).
    change (derivable Σ (j_ty Γ (eqT (maps [W] X) z z))).
    apply equality_type_formation_at_last_gap; try exact z_type.
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_type)|].
    split; [exact X_type|now constructor]. }
  pose proof (full_star_move_oriented_typed _ _ v s _ _ _ _ _ _ _ _ _ W_type X_type
    z_type a_type z_type b_type refl_type l_type t_type) as moved_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_t)) as B_type.
  assert (ctx : derivable Σ (j_ctx (T :: Γ))) by (eapply derive; [apply r_ext|now constructor]).
  assert (body_type : derivable Σ (j_tm (T :: Γ) body (wk_ty 1 B))).
  { pose proof (variable_derivable Σ _ 0 T ctx eq_refl) as input.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx W_type) as W'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx X_type) as X'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx z_type) as z'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx a_type) as a'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx b_type) as b'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx refl_type) as refl'.
    pose proof (weaken_typed_term_aligned Σ Γ [T] _ _ checked ctx l_type) as l'.
    destruct v.
    - exact (full_star_move_oriented_typed Σ (T :: Γ) Cocart s _ _ _ _ _ _ _ _ _
        W' X' z' a' z' b' refl' l' input).
    - exact (full_star_move_oriented_typed Σ (T :: Γ) Cart s _ _ _ _ _ _ _ _ _
        W' X' z' a' z' b' refl' l' input). }
  assert (gap : derivable Σ (j_side (s_gap Eq (gap_at s) T)))
    by (eapply derive; [apply r_side; destruct v; cbn; auto|constructor]).
  assert (reflexive : forall t, derivable Σ (j_tm Γ t B) -> derivable Σ (j_tm Γ (reflT B t) (eqT B t t))).
  { intros term term_type. exact (directed_arrow_refl_typed Σ Γ v s W X z b term checked term_type). }
  assert (e' : derivable Σ (j_tm Γ e (cell Eq (gap_at s) T t u))) by (destruct v; exact e_type).
  pose proof (constant_result_congruence_typed Σ Γ (gap_at s) T B body t u e checked
    T_type B_type gap reflexive body_type t_type u_type e') as image.
  unfold body, move_oriented in image.
  destruct v; rewrite !move_unary_arrow_substitution in image;
    pose proof (SourceSubstitution.subst_args_cancel_wk [t]) as at_t;
    pose proof (SourceSubstitution.subst_args_cancel_wk [u]) as at_u;
    cbn [length] in at_t, at_u; rewrite !at_t, !at_u in image; exact image.
Qed.

Local Definition arrow_chain_parameters v s :=
  let i := var in
  let T := arrv v s (i 0) (i 1) (i 2) (i 3) in
  [star; star; mapT (i 0) (i 1); mapT (i 0) (i 1);
   T; T; T; T; T;
   eqT T (i 4) (i 5); eqT T (i 5) (i 6); eqT T (i 6) (i 7); eqT T (i 7) (i 8)].

Local Lemma directed_chain_template Σ v s :
  let T := arrv v s (var 12) (var 11) (var 10) (var 9) in
  derivable Σ (j_tm (tel_ctx (arrow_chain_parameters v s))
    (glue (view T) [var 8;var 7;var 6;var 5;var 4]
      [(0,1,var 3);(1,2,var 2);(2,3,var 1);(3,4,var 0)] 0 4)
    (eqT T (var 8) (var 4))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). destruct v, s; vm_compute; reflexivity.
Qed.

Lemma full_star_directed_chain_typed Σ Γ v s W X a b x0 x1 x2 x3 x4 e01 e12 e23 e34 :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  let T := arrv v s W X a b in
  derivable Σ (j_tm Γ x0 T) -> derivable Σ (j_tm Γ x1 T) ->
  derivable Σ (j_tm Γ x2 T) -> derivable Σ (j_tm Γ x3 T) -> derivable Σ (j_tm Γ x4 T) ->
  derivable Σ (j_tm Γ e01 (eqT T x0 x1)) -> derivable Σ (j_tm Γ e12 (eqT T x1 x2)) ->
  derivable Σ (j_tm Γ e23 (eqT T x2 x3)) -> derivable Σ (j_tm Γ e34 (eqT T x3 x4)) ->
  derivable Σ (j_tm Γ (glue (view T) [x0;x1;x2;x3;x4] [(0,1,e01);(1,2,e12);(2,3,e23);(3,4,e34)] 0 4)
    (eqT T x0 x4)).
Proof.
  intros checked W_type X_type a_type b_type T x0_type x1_type x2_type x3_type x4_type
    e01_type e12_type e23_type e34_type.
  set (args := [e34;e23;e12;e01;x4;x3;x2;x1;x0;b;a;X;W]).
  pose proof (directed_chain_template Σ v s) as template. cbn zeta in template.
  assert (typed : derivable Σ (j_sub Γ args (tel_ctx (arrow_chain_parameters v s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, arrow_chain_parameters. destruct v, s;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ typed template) as image.
  rewrite subst_glue, <- view_substitution, subst_eqT in image.
  cbn [sub_args map] in image.
  destruct v; exact image.
Qed.
