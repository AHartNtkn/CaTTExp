(* The two projections determine a map into the binary product. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation CompleteSubstitution ConeSubstitution
  PasteSubstitution Presupposition ProductPairingBeta RunSound SubstitutionJudgment TerminalArrows TermFormation TypingScope ProductProjectionTyping UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Definition product_leg_map (first : bool) A B W h :=
  thenm W (times A B) (if first then A else B) h (product_leg first A B).

Local Definition product_leg_component_type (first : bool) A B W a b h u :=
  let P := times_sg A B in let Q := times A B in
  let X := if first then A else B in
  let D := part_at P (pairing_arguments A B W a b) (if first then 1 else 2) in
  let args := if first then [h; Q] else [u; h; product_leg true A B; Q] in
  eqT (maps [W] X) (carried_ D args) (product_leg_map first A B W h).

Local Definition product_first_input_leg A B W a b h :=
  let P := times_sg A B in
  let σ := pairing_arguments A B W a b in
  let Q := times A B in
  let D := part_at P σ 1 in
  let α := [h; Q] in
  fun e => glue (last_gap (view (maps [W] A))) [carried_ D α; a; product_leg_map true A B W h]
    [(0, 1, drop_ D α); (1, 2, e)] 0 2.

Local Definition product_second_input_leg A B W a b h u e :=
  let P := times_sg A B in
  let σ := pairing_arguments A B W a b in
  let Q := times A B in
  let D := part_at P σ 2 in
  let α := [u; h; product_leg true A B; Q] in
  glue (last_gap (view (maps [W] B))) [carried_ D α; b; product_leg_map false A B W h]
    [(0, 1, drop_ D α); (1, 2, e)] 0 2.

Local Definition product_last_lift_source A B W h :=
  thenm W (times A B) top h (thenm (times A B) A top (product_leg true A B) (bang A)).

Local Definition product_last_lift_target A B W h :=
  thenm W (times A B) top h (thenm (times A B) B top (product_leg false A B) (bang B)).

Local Definition product_last_lift_left A B W a b h u w :=
  let P := times_sg A B in let Q := times A B in
  let σ := pairing_arguments A B W a b in
  carried_ (part_at P σ 3) [w; u; h; product_leg false A B; product_leg true A B; Q].

Local Definition product_last_lift_right A B W h :=
  let P := times_sg A B in let Q := times A B in
  let a := thenm Q A top (product_leg true A B) (bang A) in
  let b := thenm Q B top (product_leg false A B) (bang B) in
  term (pre W h (Hc Q top a b (gen P 3))).

Local Definition product_last_lift_type A B W a b h u w :=
  eqT (unary_top_arrow_type W (product_last_lift_source A B W h) (product_last_lift_target A B W h))
    (product_last_lift_left A B W a b h u w) (product_last_lift_right A B W h).

Local Definition product_unit_context :=
  [eqT (maps [v 4] (v 5)) (v 2) (product_leg_map false (v 6) (v 5) (v 4) (v 1));
   eqT (maps [v 3] (v 5)) (v 2) (product_leg_map true (v 5) (v 4) (v 3) (v 0));
   maps [v 2] (times (v 4) (v 3)); maps [v 1] (v 2); maps [v 0] (v 2); star; star; star].

Local Definition product_unit_template_term A B W a b h u w e :=
  let P := times_sg A B in let Q := times A B in let σ := pairing_arguments A B W a b in
  let l := pairing A B W a b in
  con (ordinary_motive (eLift P σ))
    (eqT (maps [wk 4 W] (wk 4 Q)) (wk 4 l) (v 3))
    (reflT (maps [W] Q) l) [e; w; u; h].

Local Definition product_unit_final_context :=
  product_last_lift_type (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) ::
  product_leg_component_type false (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) ::
  product_leg_component_type true (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) (v 0) ::
  skipn 2 product_unit_context.

Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma product_unit_context_formed : derivable [] (j_ctx product_unit_context).
Proof. apply (run_sound [] 35 [] _ empty_ctx). vm_compute. reflexivity. Qed.

Local Lemma product_unit_final_context_formed : derivable [] (j_ctx product_unit_final_context).
Proof. apply (run_sound [] 45 [] _ empty_ctx). vm_compute. reflexivity. Qed.

Local Lemma product_unit_last_type_template :
  let A := v 7 in let B := v 6 in let W := v 5 in let a := v 4 in let b := v 3 in
  let h := v 2 in let e1 := v 1 in let e2 := v 0 in
  let u := product_first_input_leg A B W a b h e1 in
  let w := product_second_input_leg A B W a b h u e2 in
  derivable [] (j_ty product_unit_context (product_last_lift_type A B W a b h u w)).
Proof. cbn zeta. apply (run_sound [] 65 product_unit_context _ product_unit_context_formed). vm_compute. reflexivity. Qed.

Local Lemma product_unit_template :
  let A := v 8 in let B := v 7 in let W := v 6 in let a := v 5 in let b := v 4 in
  let h := v 3 in let u := v 2 in let w := v 1 in let e := v 0 in
  derivable [] (j_tm product_unit_final_context (product_unit_template_term A B W a b h u w e)
    (eqT (maps [W] (times A B)) (pairing A B W a b) h)).
Proof. cbn zeta. apply (run_sound [] 45 product_unit_final_context _ product_unit_final_context_formed). vm_compute. reflexivity. Qed.

Local Lemma product_unit_components :
  let A := v 7 in let B := v 6 in let W := v 5 in let a := v 4 in let b := v 3 in
  let h := v 2 in let e1 := v 1 in let e2 := v 0 in
  let u := product_first_input_leg A B W a b h e1 in
  let w := product_second_input_leg A B W a b h u e2 in
  derivable [] (j_tm product_unit_context u (product_leg_component_type true A B W a b h (v 0))) /\
  derivable [] (j_tm product_unit_context w (product_leg_component_type false A B W a b h u)).
Proof. cbn zeta. split; apply (run_sound [] 45 product_unit_context _ product_unit_context_formed); vm_compute; reflexivity. Qed.

Local Lemma cell_base_typed Σ Γ k g T a b :
  derivable Σ (j_ty Γ (cell k g T a b)) -> derivable Σ (j_ty Γ T).
Proof.
  inversion 1 as [J ps row checked]; subst.
  inversion row; subst. exact (Forall_inv checked).
Qed.

Local Definition product_unit_generic_term :=
  let A := v 7 in let B := v 6 in let W := v 5 in let a := v 4 in let b := v 3 in
  let h := v 2 in let e1 := v 1 in let e2 := v 0 in
  let u := product_first_input_leg A B W a b h e1 in
  let w := product_second_input_leg A B W a b h u e2 in
  let last := terminal_arrow_equation W (product_last_lift_source A B W h) (product_last_lift_target A B W h)
    (product_last_lift_left A B W a b h u w) (product_last_lift_right A B W h) in
  (product_unit_template_term (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [! [last; w; u] ++ vs 2 6].

(* These are closed calculations of the component types after substitution. *)
Local Ltac apply_computed_component typed :=
  lazymatch type of typed with
  | derivable _ (j_tm _ _ ?actual) =>
      lazymatch goal with
      | |- derivable _ (j_tm _ _ ?expected) =>
          replace expected with actual by (vm_compute; reflexivity); exact typed
      end
  end.

Local Lemma product_unit_generic :
  let A := v 7 in let B := v 6 in let W := v 5 in let a := v 4 in let b := v 3 in let h := v 2 in
  derivable [] (j_tm product_unit_context product_unit_generic_term
    (eqT (maps [W] (times A B)) (pairing A B W a b) h)).
Proof.
  cbn zeta. set (Γ := product_unit_context).
  pose proof product_unit_last_type_template as final_formed.
  cbn zeta in final_formed.
  pose proof (typed_cell_endpoints _ _ _ _ _ _ _ final_formed) as [r_typed s_typed].
  pose proof (cell_base_typed _ _ _ _ _ _ _ final_formed) as arrow_formed.
  pose proof (typed_cell_endpoints _ _ _ _ _ _ _ arrow_formed) as [p_typed q_typed].
  assert (W_typed : derivable [] (j_tm Γ (v 5) star)).
  { apply (run_sound [] 50 [] _ empty_ctx). vm_compute. reflexivity. }
  pose proof (terminal_arrow_equation_typed [] Γ _ _ _ _ _ no_definitions W_typed
    p_typed q_typed r_typed s_typed) as e_typed.
  set (e := terminal_arrow_equation _ _ _ _ _) in e_typed.
  pose proof product_unit_template as template. cbn zeta in template.
  destruct product_unit_components as [u_typed w_typed].
  set (u := product_first_input_leg _ _ _ _ _ _ _) in u_typed.
  set (w := product_second_input_leg _ _ _ _ _ _ _ _) in w_typed.
  assert (args : derivable [] (j_sub Γ ([e; w; u] ++ vs 2 6) product_unit_final_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    unfold product_unit_final_context.
    apply arguments_ext_iff. split; [|apply_computed_component e_typed].
    apply arguments_ext_iff. split; [|apply_computed_component w_typed].
    apply arguments_ext_iff. split; [|apply_computed_component u_typed].
    pose proof (type_context _ _ _ final_formed) as formed.
    pose proof (substitution_identity [] Γ formed (checked_context_scope [] no_definitions Γ formed)) as identity.
    apply substitution_iff in identity as [_ arguments].
    do 2 (apply arguments_ext_iff in arguments as [arguments _]).
    exact arguments. }
  exact (substitute_complete_term [] no_definitions _ _ _ _ _ args template).
Qed.

Definition product_pairing_unit A B W a b h e1 e2 :=
  product_unit_generic_term[! [e2; e1; h; b; a; W; B; A]].

Theorem product_pairing_unit_typed Σ Γ A B W a b h e1 e2 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (maps [W] A)) -> derivable Σ (j_tm Γ b (maps [W] B)) ->
  derivable Σ (j_tm Γ h (maps [W] (times A B))) ->
  derivable Σ (j_tm Γ e1 (eqT (maps [W] A) a (product_leg_map true A B W h))) ->
  derivable Σ (j_tm Γ e2 (eqT (maps [W] B) b (product_leg_map false A B W h))) ->
  derivable Σ (j_tm Γ (product_pairing_unit A B W a b h e1 e2)
    (eqT (maps [W] (times A B)) (pairing A B W a b) h)).
Proof.
  intros checked A_typed B_typed W_typed a_typed b_typed h_typed e1_typed e2_typed.
  pose proof (derivable_registry_extension [] Σ _ product_unit_generic) as template.
  assert (args : derivable Σ (j_sub Γ [e2; e1; h; b; a; W; B; A] product_unit_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    unfold product_unit_context. apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_ext_iff. split.
        * do 5 (apply arguments_ext_iff; split; [|assumption]).
          apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed).
        * change (derivable Σ (j_tm Γ h (maps [W]
            (sub (at_ [b; a; W; B; A]) (times (v 4) (v 3)))))).
          now rewrite times_substitution.
      + unfold product_leg_map in *.
        now rewrite subst_eqT, subst_thenm, times_substitution, product_leg_substitution.
    - unfold product_leg_map in *.
      now rewrite subst_eqT, subst_thenm, times_substitution, product_leg_substitution. }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as instance.
  rewrite subst_eqT, pairing_substitution in instance.
  change (derivable Σ (j_tm Γ (product_pairing_unit A B W a b h e1 e2)
    (eqT (maps [W] (sub (at_ [e2; e1; h; b; a; W; B; A]) (times (v 7) (v 6))))
      (pairing A B W a b) h))) in instance.
  now rewrite times_substitution in instance.
Qed.

Definition unary_product_comparison A B W h k e1 e2 :=
  let Q := times A B in let a := product_leg_map true A B W h in let b := product_leg_map false A B W h in
  let pair := pairing A B W a b in
  let u := product_pairing_unit A B W a b h (reflT (maps [W] A) a) (reflT (maps [W] B) b) in
  let w := product_pairing_unit A B W a b k e1 e2 in
  unary_map_span W Q pair h k u w.

Theorem unary_product_comparison_typed Σ Γ A B W h k e1 e2 :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (maps [W] (times A B))) ->
  derivable Σ (j_tm Γ k (maps [W] (times A B))) ->
  derivable Σ (j_tm Γ e1 (eqT (maps [W] A) (product_leg_map true A B W h) (product_leg_map true A B W k))) ->
  derivable Σ (j_tm Γ e2 (eqT (maps [W] B) (product_leg_map false A B W h) (product_leg_map false A B W k))) ->
  derivable Σ (j_tm Γ (unary_product_comparison A B W h k e1 e2) (eqT (maps [W] (times A B)) h k)).
Proof.
  intros checked A_typed B_typed W_typed h_typed k_typed e1_typed e2_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (product_leg_typed Σ Γ true A B checked A_typed B_typed) as π1_typed.
  pose proof (product_leg_typed Σ Γ false A B checked A_typed B_typed) as π2_typed.
  pose proof (thenm_typed Σ Γ W (times A B) A _ _ W_typed Q_typed A_typed h_typed π1_typed) as a_typed.
  pose proof (thenm_typed Σ Γ W (times A B) B _ _ W_typed Q_typed B_typed h_typed π2_typed) as b_typed.
  set (a := product_leg_map true A B W h). set (b := product_leg_map false A B W h).
  pose proof (pairing_typed Σ Γ A B W a b checked A_typed B_typed W_typed a_typed b_typed) as pair_typed.
  pose proof (product_pairing_unit_typed Σ Γ A B W a b h _ _ checked A_typed B_typed W_typed
    a_typed b_typed h_typed (unary_map_refl_typed Σ Γ W A a W_typed A_typed a_typed)
    (unary_map_refl_typed Σ Γ W B b W_typed B_typed b_typed)) as left.
  pose proof (product_pairing_unit_typed Σ Γ A B W a b k e1 e2 checked A_typed B_typed W_typed
    a_typed b_typed k_typed e1_typed e2_typed) as right.
  exact (unary_map_span_typed Σ Γ W (times A B) _ h k _ _ checked W_typed Q_typed pair_typed h_typed k_typed left right).
Qed.
