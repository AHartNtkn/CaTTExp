(* The directed comparison in a lift to the universal unary cell object. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution LiftRenaming PasteSubstitution
  Presupposition PullbackMorphismFormation PullConeSubstitution RunSound SourceSubstitution
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import FibrationCommaTyping.
Import ListNotations.

Section Comparisons.
Context (g : nat) (X W a b r : tm).
Let P := cell_sg g 1 X.
Let σ := [r; b; a; W].
Let C := gen P 0.
Let src := gen P 1.
Let tgt := gen P 2.
Let ev := gen P 3.
Let k := lft P σ 0.
Let A1 := maps [var 0] (wk 1 X).
Let A2 := maps [var 1] (wk 2 X).
Let A3 := cell To g (maps [var 2] (wk 3 X)) (var 1) (var 0).
Let field_of A := field A [Some 1].
Let es3 := [field_of A2; field_of A1; carrier].

Local Lemma lifted_component_typed Σ Γ j :
  derivable Σ (j_tm Γ k (maps [W] C)) -> j < 4 ->
  derivable Σ (j_tm Γ (lft P σ j) (lift_result_type P σ j)).
Proof.
  intros map_typed bound. unfold k in map_typed.
  apply term_derivation_iff in map_typed as (ps & computed & premises).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  rewrite LiftRenaming.lift_row in premises_eq.
  assert (width : sg_mor P = 4).
  { unfold P. now rewrite FibrationCommaTyping.unary_cell_signature_shape. }
  rewrite width in premises_eq. cbn [Nat.ltb option_map fst] in premises_eq.
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact premises].
  now rewrite LiftRenaming.lift_row, width, (Logic.proj2 (Nat.ltb_lt _ _) bound).
Qed.

Local Lemma directed_lift_comparison_type :
  let h1 := lft P σ 1 in let h2 := lft P σ 2 in
  let H := pre W k (Cel (view (cell To g (maps [C] X) src tgt)) ev) in
  lift_result_type P σ 3 =
  eqT (ty_of (hom_of H)) (carried_ (part_at P σ 3) [h2; h1; k; tgt; src; C]) (term H).
Proof.
  intros h1 h2 H.
  assert (shape : carrier_cone es3).
  { apply (carrier_cone_field [field_of A1] A2 (wk 2 X)).
    - exact (carrier_cone_field [] A1 (wk 1 X) carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
    - reflexivity.
    - apply Nat.le_0_l.
    - apply Nat.le_0_l. }
  change (lift_result_type P σ 3) with (mor_ty Last (entries P) 3 σ [ev; tgt; src; C]
    [h2; h1; k] (one_mor Last (entries P) σ)).
  assert (entries_P : entries P = field_of A3 :: es3).
  { unfold P. now rewrite FibrationCommaTyping.unary_cell_signature_shape. }
  rewrite entries_P at 1 2.
  change (mor_ty Last (field_of A3 :: es3) 3 σ [ev; tgt; src; C]
    [h2; h1; k] (one_mor Last (field_of A3 :: es3) σ)) with
    (comp_at self_pull Last es3 (atom_of A3 [Some 1]) [b; a; W] [tgt; src; C]
      [h2; h1; k] (one_mor Last es3 [b; a; W]) r ev).
  pose proof (carrier_cone_morphism_comparison [] [] [field_of A2; field_of A1] A3 (wk 3 X)
    r [b; a; W] ev [tgt; src; C] [h2; h1; k] eq_refl shape eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es3 in row.
  assert (P_shape : Sg Last (field_of A3 :: es3) = P).
  { unfold P. now rewrite FibrationCommaTyping.unary_cell_signature_shape. }
  fold (field_of A3) in row. rewrite P_shape in row. fold σ in row. rewrite row.
  assert (image : A3[^ [tgt; src; C]] = cell To g (maps [C] X) src tgt).
  { change (cell To g (maps [C] ((wk (length [tgt; src; C]) X)[! [tgt; src; C]])) src tgt =
      cell To g (maps [C] X) src tgt).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Theorem unary_cell_lift_directed_comparison_typed Σ Γ :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (maps [W] X)) -> derivable Σ (j_tm Γ b (maps [W] X)) ->
  derivable Σ (j_tm Γ r (cell To g (maps [W] X) a b)) ->
  let h1 := lft P σ 1 in let h2 := lft P σ 2 in
  let H := pre W k (Cel (view (cell To g (maps [C] X) src tgt)) ev) in
  derivable Σ (j_tm Γ (lft P σ 3)
    (eqT (ty_of (hom_of H)) (carried_ (part_at P σ 3) [h2; h1; k; tgt; src; C]) (term H))).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed h1 h2 H.
  pose proof (unary_cell_cone_lift_typed Σ Γ g X W a b r checked gap X_typed W_typed a_typed b_typed r_typed) as map_typed.
  pose proof (lifted_component_typed Σ Γ 3 map_typed ltac:(lia)) as component.
  now rewrite directed_lift_comparison_type in component.
Qed.
End Comparisons.

Local Lemma unary_cell_cone_shape g X : g <= 1 -> carrier_cone (entries (cell_sg g 1 X)).
Proof.
  intro gap. rewrite FibrationCommaTyping.unary_cell_signature_shape.
  apply (carrier_cone_field [field (maps [var 1] (wk 2 X)) [Some 1];
    field (maps [var 0] (wk 1 X)) [Some 1]] _ (wk 3 X)).
  - apply (carrier_cone_field [field (maps [var 0] (wk 1 X)) [Some 1]] _ (wk 2 X)).
    + exact (carrier_cone_field [] (maps [var 0] (wk 1 X)) (wk 1 X)
        carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
    + reflexivity.
    + apply Nat.le_0_l.
    + apply Nat.le_0_l.
  - reflexivity.
  - apply Nat.le_refl.
  - exact gap.
Qed.

Local Lemma unary_cell_signature_substitution f g X :
  sub_sg f (cell_sg g 1 X) = cell_sg g 1 (sub f X).
Proof.
  rewrite !FibrationCommaTyping.unary_cell_signature_shape.
  change (Sg Last
    [field (cell To g (maps [var 2] (sub (up_sub 3 f) (wk 3 X))) (var 1) (var 0)) [Some 1];
     field (maps [var 1] (sub (up_sub 2 f) (wk 2 X))) [Some 1];
     field (maps [var 0] (sub (up_sub 1 f) (wk 1 X))) [Some 1]; carrier] =
    FibrationCommaTyping.cone_signature (sub f X) (sub f X) (sub f X) g (var 1) (var 0)).
  now rewrite !sub_wk_ambient.
Qed.

Local Definition unary_cone_parameters g :=
  [cell To g (maps [var 2] (var 3)) (var 1) (var 0); maps [var 1] (var 2);
   maps [var 0] (var 1); star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma unary_end_beta_template Σ g (first : bool) :
  g <= 1 ->
  let P := cell_sg g 1 (var 4) in let σ := [var 0; var 1; var 2; var 3] in
  let j := if first then 1 else 2 in
  derivable Σ (j_tm (unary_cone_parameters g) (cone_beta P σ j)
    (eqm (var 3) (var 4) (thenm (var 3) (gen P 0) (var 4) (lft P σ 0) (gen P j))
      (if first then var 2 else var 1))).
Proof.
  intro gap. cbv zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 55 [] _ empty_context).
  destruct g as [|[|g]]; [| |lia]; destruct first; vm_compute; reflexivity.
Qed.

Theorem unary_cell_lift_end_comparison_typed Σ Γ g X W a b r (first : bool) :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (maps [W] X)) -> derivable Σ (j_tm Γ b (maps [W] X)) ->
  derivable Σ (j_tm Γ r (cell To g (maps [W] X) a b)) ->
  let P := cell_sg g 1 X in let σ := [r; b; a; W] in let j := if first then 1 else 2 in
  derivable Σ (j_tm Γ (cone_beta P σ j)
    (eqm W X (thenm W (gen P 0) X (lft P σ 0) (gen P j)) (if first then a else b))).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed P σ j.
  pose proof (unary_end_beta_template Σ g first gap) as template. cbv zeta in template.
  set (actuals := [r; b; a; W; X]).
  assert (args : derivable Σ (j_sub Γ actuals (unary_cone_parameters g))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold actuals, unary_cone_parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ X_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as typed.
  set (f := at_ actuals) in *.
  fold j in typed. unfold eqm in typed.
  rewrite subst_eqT, subst_thenm in typed.
  assert (bound : 0 < j < length (entries (cell_sg g 1 (var 4)))).
  { unfold j. rewrite FibrationCommaTyping.unary_cell_signature_shape. destruct first; cbn; lia. }
  rewrite PullConeSubstitution.cone_beta_carrier_cone_substitution in typed;
    [|now apply unary_cell_cone_shape|reflexivity|exact bound].
  change (sub f (gen (cell_sg g 1 (var 4)) 0)) with (gen (sub_sg f (cell_sg g 1 (var 4))) 0) in typed.
  change (sub f (gen (cell_sg g 1 (var 4)) j)) with (gen (sub_sg f (cell_sg g 1 (var 4))) j) in typed.
  change (sub f (lft (cell_sg g 1 (var 4)) [var 0; var 1; var 2; var 3] 0)) with
    (lft (sub_sg f (cell_sg g 1 (var 4))) σ 0) in typed.
  rewrite !unary_cell_signature_substitution in typed.
  destruct first; exact typed.
Qed.
