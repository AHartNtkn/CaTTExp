(* Normalizing arrows into the terminal object along equalities of their cylinders. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionComparisons BinaryPostcompositionTyping
  CompleteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation
  ConeSubstitution NullaryProductFormation ResidualFormation SourceSubstitution TensorFormation TensorUnit.
Import ListNotations.

Local Abbreviation v := var.

Local Definition top_path_at_refl W f :=
  let H := last_gap (view (maps [v 0] (v 1))) in
  gencoh [star; star; ty_of H; ty_of H; eq_ H (v 2) (v 3)]
    (eqT (eq_ H (v 3) (v 3)) (refl H (v 3))
      (glue H [v 2; v 3; v 3] [(0, 1, v 4); (0, 2, v 4)] 1 2))
    [W; top; bang W; f; to_bang W f].

Local Definition top_path_comparison W f g k :=
  let T := maps [W] top in let T' := wk_ty 2 T in
  con (ordinary_motive (ePt true 1 T f))
    (eqT (eqT T' (wk 2 f) (v 1)) (v 0) (top_eq (wk 2 W) (wk 2 f) (v 1)))
    (top_path_at_refl W f) [k; g].

Local Definition arrow_move_paths W Z a b p q k0 l0 k1 l1 r e0 e1 :=
  let H := last_gap (view (maps [v 0] (v 1))) in
  let T := ty_of H in
  let E0 := eq_ H (v 2) (v 4) in let E1 := eq_ H (v 3) (v 5) in
  let left := mv 1 H (v 2) (v 3) (v 4) (v 5) (v 10) (v 6) (v 8) in
  let right := mv 1 H (v 2) (v 3) (v 4) (v 5) (v 10) (v 7) (v 9) in
  gencoh [star; star; T; T; T; T; E0; E0; E1; E1; to_ H (v 2) (v 3);
    eqT E0 (v 6) (v 7); eqT E1 (v 8) (v 9)]
    (eqT (to_ H (v 4) (v 5)) left right)
    [W; Z; a; b; p; q; k0; l0; k1; l1; r; e0; e1].

Definition unary_top_arrow_type W p q := cell To 1 (maps [W] top) p q.

Local Definition terminal_cylinder W p q r := arr [W] [] top [] p q r 0.

Local Definition terminal_cylinder_cell W c := Cel (arr_hom [W] [] top []) c.

Local Definition terminal_cylinder_end W c b := term (at_end (the_I 1) b (terminal_cylinder_cell W c)).

Local Definition terminal_cylinder_arrow W c := term (at_arrow (the_I 1) (terminal_cylinder_cell W c)).

Local Definition terminal_arrow_normalized W p q c :=
  let a := terminal_cylinder_end W c false in let b := terminal_cylinder_end W c true in
  arrow_move (the_I 1) (terminal_cylinder_cell W c) p (top_eq W a p) q (top_eq W b q).

Local Definition normalize_terminal_arrow_beta W p q r :=
  let c := terminal_cylinder W p q r in
  let a := terminal_cylinder_end W c false in let b := terminal_cylinder_end W c true in
  let k0 := arr [W] [] top [] p q r 1 in let k1 := arr [W] [] top [] p q r 2 in
  let moved := arrow_move (the_I 1) (terminal_cylinder_cell W c) p k0 q k1 in
  let normal := terminal_arrow_normalized W p q c in
  let paths := arrow_move_paths W top a b p q k0 (top_eq W a p) k1 (top_eq W b q)
    (terminal_cylinder_arrow W c) (top_path_comparison W a p k0) (top_path_comparison W b q k1) in
  glue (view (unary_top_arrow_type W p q)) [normal; moved; r]
    [(1, 0, paths); (1, 2, arr [W] [] top [] p q r 3)] 0 2.

Local Definition normalize_terminal_arrow_congruence W p q c d e :=
  let C := eqT (wk_ty 2 (unary_top_arrow_type W p q)) (wk 2 (terminal_arrow_normalized W p q c))
    (terminal_arrow_normalized (wk 2 W) (wk 2 p) (wk 2 q) (v 1)) in
  con (ordinary_motive (ePt true 2 (maps [W; I_] top) c)) C
    (reflT (unary_top_arrow_type W p q) (terminal_arrow_normalized W p q c)) [e; d].

Local Definition terminal_arrow_comparison W p q r s e :=
  let c := terminal_cylinder W p q r in let d := terminal_cylinder W p q s in
  let r' := terminal_arrow_normalized W p q c in let s' := terminal_arrow_normalized W p q d in
  glue (view (unary_top_arrow_type W p q)) [r; r'; s'; s]
    [(1, 0, normalize_terminal_arrow_beta W p q r);
     (1, 2, normalize_terminal_arrow_congruence W p q c d e);
     (2, 3, normalize_terminal_arrow_beta W p q s)] 0 3.

Local Definition terminal_arrows_context :=
  [eqT (maps [v 4; I_] top) (terminal_cylinder (v 4) (v 3) (v 2) (v 1))
      (terminal_cylinder (v 4) (v 3) (v 2) (v 0));
   unary_top_arrow_type (v 3) (v 2) (v 1);
   unary_top_arrow_type (v 2) (v 1) (v 0);
   maps [v 1] top; maps [v 0] top; star].

Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma terminal_arrows_context_typed : derivable [] (j_ctx terminal_arrows_context).
Proof. apply (run_sound [] 35 [] _ empty_ctx). vm_compute. reflexivity. Qed.

Local Lemma terminal_arrow_comparison_template :
  let W := v 5 in let p := v 4 in let q := v 3 in let r := v 2 in let s := v 1 in let e := v 0 in
  derivable [] (j_tm terminal_arrows_context (terminal_arrow_comparison W p q r s e)
    (eqT (unary_top_arrow_type W p q) r s)).
Proof.
  cbn zeta.
  apply (run_sound [] 65 _ _ terminal_arrows_context_typed).
  vm_compute. reflexivity.
Qed.

Local Lemma to_bang_template :
  let W := v 1 in let f := v 0 in
  derivable [] (j_tm [maps [v 0] top; star] (to_bang W f)
    (eqT (maps [W] top) (bang W) f)).
Proof. cbn zeta. apply (run_sound [] 30 [] _ empty_ctx). vm_compute. reflexivity. Qed.

Local Lemma to_bang_substitution f W h :
  sub f (to_bang W h) = to_bang (sub f W) (sub f h).
Proof.
  change (con (ordinary_motive (eLift top_sg [sub f W]))
    (eqT (maps [sub (up_sub 1 f) (wk 1 W)] top)
      (bang (sub (up_sub 1 f) (wk 1 W))) (var 0))
    (reflT (maps [sub f W] top) (bang (sub f W))) [sub f h] = to_bang (sub f W) (sub f h)).
  now rewrite sub_wk_ambient.
Qed.

Lemma to_bang_typed Σ Γ W h :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ h (maps [W] top)) ->
  derivable Σ (j_tm Γ (to_bang W h) (eqT (maps [W] top) (bang W) h)).
Proof.
  intros checked W_typed h_typed.
  pose proof (derivable_registry_extension [] Σ _ to_bang_template) as template.
  assert (args : derivable Σ (j_sub Γ [h; W] [maps [v 0] top; star])).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as instance.
  now rewrite to_bang_substitution in instance.
Qed.

Local Definition binary_top_path W U f g :=
  let T := tensor W U in let n := tensor_m W U in let b := bang T in
  let hf := tensor_lift_map W U top f in let hg := tensor_lift_map W U top g in
  let center := binary_comp W U T top n b in
  let kf := binary_comp W U T top n hf in let kg := binary_comp W U T top n hg in
  let bf := binary_whisk_equation W U T top n b hf (to_bang T hf) in
  let bg := binary_whisk_equation W U T top n b hg (to_bang T hg) in
  let pf := binary_chain false W U top center kf f bf (tensor_beta_witness W U top f) in
  let pg := binary_chain false W U top center kg g bg (tensor_beta_witness W U top g) in
  binary_chain true W U top f center g pf pg.

Local Lemma binary_top_path_typed Σ Γ W U f g :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ f (maps [W; U] top)) -> derivable Σ (j_tm Γ g (maps [W; U] top)) ->
  derivable Σ (j_tm Γ (binary_top_path W U f g) (eqT (maps [W; U] top) f g)).
Proof.
  intros checked W_typed U_typed f_typed g_typed.
  set (T := tensor W U). set (n := tensor_m W U). set (b := bang T).
  set (hf := tensor_lift_map W U top f). set (hg := tensor_lift_map W U top g).
  pose proof (tensor_typed Σ Γ W U checked W_typed U_typed) as T_typed.
  pose proof (tensor_generator_typed Σ Γ W U checked W_typed U_typed) as n_typed.
  pose proof (top_typed Σ Γ (term_context _ _ _ _ W_typed)) as top_typed.
  pose proof (bang_typed Σ Γ T T_typed) as b_typed.
  pose proof (tensor_lift_typed Σ Γ W U top f checked W_typed U_typed top_typed f_typed) as hf_typed.
  pose proof (tensor_lift_typed Σ Γ W U top g checked W_typed U_typed top_typed g_typed) as hg_typed.
  pose proof (binary_postcomposition_typed Σ Γ W U T top n b checked W_typed U_typed
    T_typed top_typed n_typed b_typed) as center_typed.
  pose proof (binary_postcomposition_typed Σ Γ W U T top n hf checked W_typed U_typed
    T_typed top_typed n_typed hf_typed) as kf_typed.
  pose proof (binary_postcomposition_typed Σ Γ W U T top n hg checked W_typed U_typed
    T_typed top_typed n_typed hg_typed) as kg_typed.
  pose proof (binary_whisk_equation_typed Σ Γ W U T top n b hf (to_bang T hf)
    checked W_typed U_typed T_typed top_typed n_typed b_typed hf_typed
    (to_bang_typed Σ Γ T hf checked T_typed hf_typed)) as bf_typed.
  pose proof (binary_whisk_equation_typed Σ Γ W U T top n b hg (to_bang T hg)
    checked W_typed U_typed T_typed top_typed n_typed b_typed hg_typed
    (to_bang_typed Σ Γ T hg checked T_typed hg_typed)) as bg_typed.
  pose proof (tensor_lift_beta_typed Σ Γ W U top f checked W_typed U_typed top_typed f_typed) as f_beta.
  pose proof (tensor_lift_beta_typed Σ Γ W U top g checked W_typed U_typed top_typed g_typed) as g_beta.
  pose proof (binary_chain_typed Σ Γ false W U top _ _ _ _ _ checked W_typed U_typed top_typed
    center_typed kf_typed f_typed bf_typed f_beta) as pf_typed.
  pose proof (binary_chain_typed Σ Γ false W U top _ _ _ _ _ checked W_typed U_typed top_typed
    center_typed kg_typed g_typed bg_typed g_beta) as pg_typed.
  exact (binary_chain_typed Σ Γ true W U top _ _ _ _ _ checked W_typed U_typed top_typed
    f_typed center_typed g_typed pf_typed pg_typed).
Qed.

Local Lemma terminal_cylinder_typed Σ Γ W p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (maps [W] top)) ->
  derivable Σ (j_tm Γ q (maps [W] top)) ->
  derivable Σ (j_tm Γ r (unary_top_arrow_type W p q)) ->
  derivable Σ (j_tm Γ (terminal_cylinder W p q r) (maps [W; I_] top)).
Proof.
  intros W_typed p_typed q_typed r_typed.
  pose proof (term_context _ _ _ _ W_typed) as context.
  destruct (free_arrow_typed Σ Γ context) as [I_typed _].
  eapply derive; [apply r_tm; reflexivity|].
  change (Forall (derivable Σ) [j_ty Γ (maps [W; I_] top); j_tm Γ p (maps [W] top);
    j_tm Γ q (maps [W] top); j_tm Γ r (unary_top_arrow_type W p q)]).
  enough (derivable Σ (j_ty Γ (maps [W; I_] top))) by now repeat constructor.
  apply maps_formation_iff. split; [exact context|]. split; [now apply top_typed|].
  now repeat constructor.
Qed.

Definition terminal_arrow_equation W p q r s :=
  (terminal_arrow_comparison (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [! [binary_top_path W I_ (terminal_cylinder W p q r) (terminal_cylinder W p q s); s; r; q; p; W]].

Theorem terminal_arrow_equation_typed Σ Γ W p q r s :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ p (maps [W] top)) ->
  derivable Σ (j_tm Γ q (maps [W] top)) ->
  derivable Σ (j_tm Γ r (unary_top_arrow_type W p q)) ->
  derivable Σ (j_tm Γ s (unary_top_arrow_type W p q)) ->
  derivable Σ (j_tm Γ (terminal_arrow_equation W p q r s) (eqT (unary_top_arrow_type W p q) r s)).
Proof.
  intros checked W_typed p_typed q_typed r_typed s_typed.
  pose proof (derivable_registry_extension [] Σ _ terminal_arrow_comparison_template) as template.
  set (e := binary_top_path W I_ (terminal_cylinder W p q r) (terminal_cylinder W p q s)).
  assert (args : derivable Σ (j_sub Γ [e; s; r; q; p; W] terminal_arrows_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    unfold terminal_arrows_context.
    apply arguments_ext_iff. split.
    - do 5 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
    - change (derivable Σ (j_tm Γ e
        (eqT (maps [W; I_] top) (terminal_cylinder W p q r) (terminal_cylinder W p q s)))).
      apply binary_top_path_typed; try assumption.
      + destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ W_typed)) as [I_typed _]. exact I_typed.
      + now apply terminal_cylinder_typed.
      + now apply terminal_cylinder_typed. }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as instance.
  rewrite subst_eqT in instance.
  unfold terminal_arrow_equation. fold e. exact instance.
Qed.
