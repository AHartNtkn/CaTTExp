(* Typing for the four generators of the ordinary filler signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowsOverFormation CompleteSubstitution CompositeScope
  ConeSubstitution FibrationSubstitution FillersOverFormation NamedTermSubstitution
  PasteSubstitution PostcompositionSubstitution Presupposition RunSound SubstitutionJudgment
  TermFormation WhiskSubstitution.
Import ListNotations.

Definition fillers_over_comparison X L H W p a b g h r : ty :=
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hg := pre W h (Hc H L (thenm H X L a p) (thenm H X L b p) g) in
  let rp := postc (Hc W X ha hb r) L p in
  eqc hg (reassoc move_in W H X L h a b p rp).

Local Lemma filler_cell_substitution f W Z x y t :
  sub_cel f (Hc W Z x y t) = Hc (sub f W) (sub f Z) (sub f x) (sub f y) (sub f t).
Proof. reflexivity. Qed.

Local Lemma filler_pre_substitution f W h U Z x y t :
  sub_cel f (pre W h (Hc U Z x y t)) =
  pre (sub f W) (sub f h) (Hc (sub f U) (sub f Z) (sub f x) (sub f y) (sub f t)).
Proof.
  unfold pre, Hc. rewrite whisk_no_post_substitution by discriminate. reflexivity.
Qed.

Local Lemma filler_post_substitution f W Z x y t L p :
  sub_cel f (postc (Hc W Z x y t) L p) =
  postc (Hc (sub f W) (sub f Z) (sub f x) (sub f y) (sub f t)) (sub f L) (sub f p).
Proof.
  unfold Hc. rewrite postc_substitution by discriminate. reflexivity.
Qed.

Local Lemma filler_back_substitution f W Z x y c :
  sub f (arrow_back W Z x y c) = arrow_back (sub f W) (sub f Z) (sub f x) (sub f y) (sub f c).
Proof. unfold arrow_back. rewrite subst_gencoh. reflexivity. Qed.

Local Lemma filler_assoc_substitution f W H X L h a p :
  sub f (assoc W H X L h a p) =
  assoc (sub f W) (sub f H) (sub f X) (sub f L) (sub f h) (sub f a) (sub f p).
Proof. unfold assoc. rewrite subst_gencoh. reflexivity. Qed.

Local Lemma filler_move_in_substitution f W Z x x' c y y' d t :
  dim (hom_of t) = 1 ->
  sub_cel f (move_in W Z x x' c y y' d t) =
  move_in (sub f W) (sub f Z) (sub f x) (sub f x') (sub f c)
    (sub f y) (sub f y') (sub f d) (sub_cel f t).
Proof.
  intros dimension. unfold move_in.
  assert (inner_dimension : dim (hom_of (seqc t (Hc W Z y' y (arrow_back W Z y y' d)))) = 1).
  { unfold seqc. now rewrite cmp_dimension. }
  rewrite (seqc_one_substitution f (Hc W Z x x' (arrow_of (H1 W Z) x x' c)) _ eq_refl inner_dimension).
  rewrite (seqc_one_substitution f t (Hc W Z y' y (arrow_back W Z y y' d)) dimension eq_refl).
  rewrite !filler_cell_substitution, subst_arrow_of, filler_back_substitution. reflexivity.
Qed.

Local Lemma filler_reassoc_substitution f W H X L h a b p t :
  dim (hom_of t) = 1 ->
  sub_cel f (reassoc move_in W H X L h a b p t) =
  reassoc move_in (sub f W) (sub f H) (sub f X) (sub f L)
    (sub f h) (sub f a) (sub f b) (sub f p) (sub_cel f t).
Proof.
  intros dimension. unfold reassoc, comp3.
  now rewrite filler_move_in_substitution, !subst_thenm, !filler_assoc_substitution.
Qed.

Local Lemma filler_eqc_substitution f t u :
  sub_ty f (eqc t u) = eqc (sub_cel f t) (sub_cel f u).
Proof. unfold eqc, sub_cel. cbn [hom_of term]. apply subst_eq_. Qed.

Local Lemma comparison_substitution f X L H W p a b g h r :
  sub_ty f (fillers_over_comparison X L H W p a b g h r) =
  fillers_over_comparison (sub f X) (sub f L) (sub f H) (sub f W) (sub f p)
    (sub f a) (sub f b) (sub f g) (sub f h) (sub f r).
Proof.
  unfold fillers_over_comparison.
  rewrite filler_eqc_substitution, filler_reassoc_substitution by reflexivity.
  now rewrite filler_pre_substitution, filler_post_substitution, !subst_thenm.
Qed.

Local Definition generator_context := [maps [var 1] (var 0); star; star].
Local Definition generic_arrows := arrows_over (var 2) (var 1) (var 0).
Local Definition generic_fillers := fillers_over (var 2) (var 1) (var 0).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* The checker confirms the three field rows once at the generic variables. *)
Local Lemma generic_leg_typed Σ :
  derivable Σ (j_tm generator_context (gen generic_fillers 1)
    (maps [gen generic_fillers 0] (gen generic_arrows 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma generic_arrow_typed Σ :
  let W := gen generic_fillers 0 in let h := gen generic_fillers 1 in let H := gen generic_arrows 0 in
  derivable Σ (j_tm generator_context (gen generic_fillers 2) (cell To 1 (maps [W] (var 2))
    (thenm W H (var 2) h (gen generic_arrows 1)) (thenm W H (var 2) h (gen generic_arrows 2)))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma generic_comparison_typed Σ :
  derivable Σ (j_tm generator_context (gen generic_fillers 3)
    (fillers_over_comparison (var 2) (var 1) (gen generic_arrows 0) (gen generic_fillers 0) (var 0)
      (gen generic_arrows 1) (gen generic_arrows 2) (gen generic_arrows 3)
      (gen generic_fillers 1) (gen generic_fillers 2))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma gen_fillers_substitution f X L p i :
  sub f (gen (fillers_over X L p) i) = gen (fillers_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (fillers_over X L p)) i = gen (fillers_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite fillers_over_substitution.
Qed.

Local Lemma gen_arrows_substitution f X L p i :
  sub f (gen (arrows_over X L p) i) = gen (arrows_over (sub f X) (sub f L) (sub f p)) i.
Proof.
  change (gen (sub_sg f (arrows_over X L p)) i = gen (arrows_over (sub f X) (sub f L) (sub f p)) i).
  now rewrite arrows_over_substitution.
Qed.

Theorem fillers_over_generators_typed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  let P := arrows_over X L p in let Q := fillers_over X L p in
  let H := gen P 0 in let a := gen P 1 in let b := gen P 2 in let g := gen P 3 in
  let W := gen Q 0 in let h := gen Q 1 in let r := gen Q 2 in let κ := gen Q 3 in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ h (maps [W] H)) /\
  derivable Σ (j_tm Γ r (cell To 1 (maps [W] X) ha hb)) /\
  derivable Σ (j_tm Γ κ (fillers_over_comparison X L H W p a b g h r)).
Proof.
  intros registry X_typed L_typed p_typed. cbn zeta.
  assert (args : derivable Σ (j_sub Γ [p; L; X] generator_context)).
  { apply substitution_iff. split.
    - eapply term_context. apply generic_leg_typed.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ X star X_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args (generic_leg_typed Σ)) as leg.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args (generic_arrow_typed Σ)) as arrow.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args (generic_comparison_typed Σ)) as comparison.
  set (f := at_ [p; L; X]). set (W := gen generic_fillers 0).
  set (H := gen generic_arrows 0). set (h := gen generic_fillers 1).
  change (derivable Σ (j_tm Γ (sub f h) (maps [sub f W] (sub f H)))) in leg.
  change (derivable Σ (j_tm Γ (sub f (gen generic_fillers 2))
    (cell To 1 (maps [sub f W] (sub f (var 2)))
      (sub f (thenm W H (var 2) h (gen generic_arrows 1)))
      (sub f (thenm W H (var 2) h (gen generic_arrows 2)))))) in arrow.
  unfold W, H, h, generic_fillers, generic_arrows in leg, arrow, comparison.
  rewrite !subst_thenm in arrow.
  rewrite comparison_substitution in comparison.
  rewrite !gen_fillers_substitution, !gen_arrows_substitution in leg.
  rewrite !gen_fillers_substitution, !gen_arrows_substitution in arrow.
  rewrite !gen_fillers_substitution, !gen_arrows_substitution in comparison.
  unfold f in leg, arrow.
  assert (parameter_p : sub (at_ [p; L; X]) (var 0) = p) by reflexivity.
  assert (parameter_L : sub (at_ [p; L; X]) (var 1) = L) by reflexivity.
  assert (parameter_X : sub (at_ [p; L; X]) (var 2) = X) by reflexivity.
  rewrite ?parameter_p, ?parameter_L, ?parameter_X in leg, arrow, comparison.
  split; [now apply fillers_over_object_typed|].
  split; [exact leg|].
  exact (conj arrow comparison).
Qed.
