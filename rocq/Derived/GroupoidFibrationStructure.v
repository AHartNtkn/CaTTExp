From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution LiftRenaming PasteSubstitution
  Presupposition PullbackMorphismFormation PullConeSubstitution RunSound SourceSubstitution
  SubstitutionJudgment TermFormation ConePartsSubstitution StructureSourceSubstitution UnaryArrowTransport
  ContractionReflexivityTyping ResidualFormation HigherArrowTyping ProductProjectionTyping.
From CaTTExp.Derived Require Import FibrationCommaTyping UnaryDirectedTransport GroupoidArrowRestriction
  UnaryInverseTransport.
From Stdlib Require List Lia.
From CaTTExp.Kernel Require Judgments Notions.
From CaTTExp.Facts Require ProductProjectionTyping LiftCarrierFormation Presupposition ResidualFormation
  TermFormation RecordedSignatureSyntax SubstitutionJudgment.
From CaTTExp.Derived Require FibrationCommaTyping InvertibleUnaryLift ChiConeStructures ChiIdentityMaps
  ChiLeftInverse ChiSourceChange ChiConeAction ChiForwardNaturality ChiRightLiftChanges LastCarrierUnits
  LastMapNaturality ChiRightSpecialization ChiRightPointwiseComparisons.

Section UnaryCellConeComparisonsProofs.
(* The directed comparison in a lift to the universal unary cell object. *)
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
End UnaryCellConeComparisonsProofs.

Section UnaryConeArrowNaturalityProofs.
(* Naturality of the directed comparison in a unary cell cone. *)
Import ListNotations.
Local Abbreviation v := var.

Local Definition cone_part g X W a b r j := part_at (cell_sg g 1 X) [r; b; a; W] j.
Local Definition first_type g X W a b r U t k :=
  eqm W X (carried_ (cone_part g X W a b r 1) [k; U]) (thenm W U X k t).
Local Definition second_type g X W a b r U t s k h1 :=
  eqm W X (carried_ (cone_part g X W a b r 2) [h1; k; t; U]) (thenm W U X k s).

Definition cone_moved_arrow g X W a b r U t s k h1 h2 :=
  let A := thenm W U X k t in let B := thenm W U X k s in
  let D1 := cone_part g X W a b r 1 in let D2 := cone_part g X W a b r 2 in
  let e1 := [k; U] in let e2 := [h1; k; t; U] in
  move_unary_arrow g W X a b A B (map_span W X (carried_ D1 e1) A a h1 (drop_ D1 e1))
    (map_span W X (carried_ D2 e2) B b h2 (drop_ D2 e2)) r.

Definition cone_moved_arrow_type g X W a b r U t s k h1 h2 :=
  unary_arrow_eq g W X (thenm W U X k t) (thenm W U X k s)
    (carried_ (cone_part g X W a b r 3) [h2; h1; k; s; t; U])
    (cone_moved_arrow g X W a b r U t s k h1 h2).

Local Definition unary_cone_prefix X :=
  Sg Last [field (maps [v 1] (wk 2 X)) [Some 1]; field (maps [v 0] (wk 1 X)) [Some 1]; carrier].

Local Definition normal_point g X W a b r :=
  let D1 := cone_part g X W a b r 1 in let D2 := cone_part g X W a b r 2 in
  let D3 := cone_part g X W a b r 3 in
  let k := id_ob W in let h1 := carried_one D1 in let h2 := carried_one D2 in
  let e1 := [k; W] in let e2 := [h1; k; a; W] in let e3 := [h2; h1; k; b; a; W] in
  move_point g W X a b r (carried_ D1 e1) h1 (drop_ D1 e1) (drop_one D1)
    (carried_ D2 e2) h2 (drop_ D2 e2) (drop_one D2) (carried_ D3 e3) (carried_one D3).

Definition natural_cone_moved_arrow g X W a b r U t s k h1 h2 :=
  let w := wk 6 in
  con (ordinary_motive (eMor (unary_cone_prefix X) [b; a; W]))
    (cone_moved_arrow_type g (w X) (w W) (w a) (w b) (w r) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (normal_point g X W a b r) [h2; h1; k; s; t; U].

Local Lemma cone_part_substitution f g X W a b r j :
  g <= 1 -> 0 < j < 4 ->
  cone_part_substituted f (cone_part g X W a b r j)
    (cone_part g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) j).
Proof.
  intros gap j_inside. unfold cone_part.
  rewrite <- unary_cell_signature_substitution.
  change [sub f r; sub f b; sub f a; sub f W] with (sub_args f [r; b; a; W]).
  apply PullConeSubstitution.part_at_carrier_cone_substitution.
  - now apply unary_cell_cone_shape.
  - rewrite FibrationCommaTyping.unary_cell_signature_shape. reflexivity.
  - now rewrite FibrationCommaTyping.unary_cell_signature_shape.
Qed.

Local Lemma first_type_substitution f g X W a b r U t k :
  g <= 1 -> sub_ty f (first_type g X W a b r U t k) =
  first_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) (sub f U) (sub f t) (sub f k).
Proof.
  intro gap. unfold first_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 1 gap ltac:(lia))).
  reflexivity.
Qed.

Local Lemma second_type_substitution f g X W a b r U t s k h1 :
  g <= 1 -> sub_ty f (second_type g X W a b r U t s k h1) =
  second_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1).
Proof.
  intro gap. unfold second_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 2 gap ltac:(lia))).
  reflexivity.
Qed.

Local Lemma cone_moved_arrow_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub f (cone_moved_arrow g X W a b r U t s k h1 h2) =
  cone_moved_arrow g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold cone_moved_arrow. cbv zeta.
  rewrite move_unary_arrow_substitution, !map_span_substitution, !subst_thenm.
  pose proof (cone_part_substitution f g X W a b r 1 gap ltac:(lia)) as first.
  pose proof (cone_part_substitution f g X W a b r 2 gap ltac:(lia)) as second.
  rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second). reflexivity.
Qed.

Local Lemma cone_moved_arrow_type_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub_ty f (cone_moved_arrow_type g X W a b r U t s k h1 h2) =
  cone_moved_arrow_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold cone_moved_arrow_type, unary_arrow_eq. rewrite subst_eqT, cone_moved_arrow_substitution by exact gap.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 3 gap ltac:(lia))).
  unfold unary_arrow. cbn [sub_ty tr_ty]. fold sub. now rewrite !subst_thenm.
Qed.

Local Lemma normal_point_substitution f g X W a b r :
  g <= 1 -> sub f (normal_point g X W a b r) = normal_point g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r).
Proof.
  intro gap. unfold normal_point. cbv zeta. rewrite move_point_substitution.
  pose proof (cone_part_substitution f g X W a b r 1 gap ltac:(lia)) as first.
  pose proof (cone_part_substitution f g X W a b r 2 gap ltac:(lia)) as second.
  pose proof (cone_part_substitution f g X W a b r 3 gap ltac:(lia)) as third.
  rewrite (carried_substitution _ _ _ first), (carried_substitution _ _ _ second), (carried_substitution _ _ _ third).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second).
  rewrite !(drop_one_substitution _ _ _ first), !(drop_one_substitution _ _ _ second).
  cbn [sub_args map]. rewrite !(carried_one_substitution _ _ _ first), !(carried_one_substitution _ _ _ second), !(carried_one_substitution _ _ _ third).
  now rewrite subst_identity.
Qed.

Local Lemma unary_cone_prefix_substitution f X :
  sub_sg f (unary_cone_prefix X) = unary_cone_prefix (sub f X).
Proof.
  unfold unary_cone_prefix.
  change (Sg Last [field (maps [v 1] (sub (up_sub 2 f) (wk 2 X))) [Some 1];
    field (maps [v 0] (sub (up_sub 1 f) (wk 1 X))) [Some 1]; carrier] =
    Sg Last [field (maps [v 1] (wk 2 (sub f X))) [Some 1]; field (maps [v 0] (wk 1 (sub f X))) [Some 1]; carrier]).
  now rewrite !sub_wk_ambient.
Qed.

Lemma natural_cone_moved_arrow_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub f (natural_cone_moved_arrow g X W a b r U t s k h1 h2) =
  natural_cone_moved_arrow g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold natural_cone_moved_arrow.
  rewrite subst_mor_con, unary_cone_prefix_substitution, normal_point_substitution by exact gap.
  change (sg_size (unary_cone_prefix X) + sg_mor (unary_cone_prefix X)) with 6.
  rewrite cone_moved_arrow_type_substitution by exact gap. rewrite !sub_wk_ambient.
  reflexivity.
Qed.

Local Definition transport_parameters g :=
  [second_type g (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   first_type g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0);
   mapT (v 6) (v 2); mapT (v 1) (v 6); mapT (v 0) (v 5); star;
   unary_arrow g (v 2) (v 3) (v 1) (v 0); mapT (v 1) (v 2); mapT (v 0) (v 1); star; star].

Local Lemma unaryconearrownaturality_empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma cone_move_context g : g <= 1 -> derivable [] (j_ctx (transport_parameters g)).
Proof.
  intro gap. apply (run_sound [] 55 [] _ unaryconearrownaturality_empty_context).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma cone_move_template Σ g :
  g <= 1 ->
  derivable Σ (j_tm (transport_parameters g)
    (natural_cone_moved_arrow g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (cone_moved_arrow_type g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  intro gap. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 65 (transport_parameters g) _ (cone_move_context g gap)).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem natural_cone_moved_arrow_typed Σ Γ g X W a b r U t s k h1 h2 :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ t (mapT U X)) -> derivable Σ (j_tm Γ s (mapT U X)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ h1 (first_type g X W a b r U t k)) ->
  derivable Σ (j_tm Γ h2 (second_type g X W a b r U t s k h1)) ->
  derivable Σ (j_tm Γ (natural_cone_moved_arrow g X W a b r U t s k h1 h2)
    (cone_moved_arrow_type g X W a b r U t s k h1 h2)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed U_typed t_typed s_typed k_typed h1_typed h2_typed.
  pose proof (cone_move_template Σ g gap) as template.
  set (args := [h2; h1; k; s; t; U; r; b; a; W; X]).
  assert (input : derivable Σ (j_sub Γ args (transport_parameters g))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|now rewrite second_type_substitution].
    apply arguments_ext_iff. split; [|now rewrite first_type_substitution].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ X_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  rewrite natural_cone_moved_arrow_substitution, cone_moved_arrow_type_substitution in instance by exact gap.
  exact instance.
Qed.
End UnaryConeArrowNaturalityProofs.

Section GroupoidUnaryArrowProofs.
(* The universal groupoid datum gives invertibility of the supplied arrow. *)
Import ListNotations.

Local Abbreviation v := var.
Local Abbreviation first_type := first_type.
Local Abbreviation second_type := second_type.

Local Lemma unary_whisk_result_type g W C X k t s ev :
  g <= 1 -> ty_of (hom_of (pre W k (Cel (view (unary_arrow g C X t s)) ev))) =
  unary_arrow g W X (thenm W C X k t) (thenm W C X k s).
Proof. intro gap. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. Qed.

Section Universal.
Context (g : nat) (X W a b r : tm).
Let P := cell_sg g 1 X.
Let σ := [r; b; a; W].
Let D1 := part_at P σ 1.
Let D2 := part_at P σ 2.
Let C := gen P 0.
Let t := gen P 1.
Let s := gen P 2.
Let ev := gen P 3.
Let k := lft P σ 0.
Let h1 := lft P σ 1.
Let h2 := lft P σ 2.
Let A := thenm W C X k t.
Let B := thenm W C X k s.
Let A1 := mapT (v 0) (wk 1 X).
Let A2 := mapT (v 1) (wk 2 X).
Let A3 := unary_arrow g (v 2) (wk 3 X) (v 1) (v 0).
Let field_of A := field A [Some 1].
Let es1 := [carrier].
Let es2 := [field_of A1; carrier].
Let es3 := [field_of A2; field_of A1; carrier].

Local Lemma P_shape : Sg Last (field_of A3 :: es3) = P.
Proof. unfold P. now rewrite FibrationCommaTyping.unary_cell_signature_shape. Qed.

Local Lemma first_lift_type : lift_result_type P σ 1 = first_type g X W a b r C t k.
Proof.
  pose proof (carrier_cone_morphism_comparison [field_of A3; field_of A2] [r; b] [] A1 (wk 1 X)
    a [W] t [C] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as compare.
  etransitivity; [exact compare|].
  cbv beta iota zeta.
  assert (image : A1[^ [C]] = mapT C X).
  { change (mapT C ((wk (length [C]) X)[! [C]]) = mapT C X). now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Local Lemma second_lift_type : lift_result_type P σ 2 = second_type g X W a b r C t s k h1.
Proof.
  pose proof (carrier_cone_field [] A1 (wk 1 X) carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [field_of A3] [r] [field_of A1] A2 (wk 2 X)
    b [a; W] s [t; C] [h1; k] eq_refl first eq_refl eq_refl eq_refl) as compare.
  etransitivity; [exact compare|].
  cbv beta iota zeta.
  assert (image : A2[^ [t; C]] = mapT C X).
  { change (mapT C ((wk (length [t; C]) X)[! [t; C]]) = mapT C X). now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Local Definition l := map_span W X (carried_ D1 [k; C]) A a h1 (drop_ D1 [k; C]).
Local Definition e := map_span W X (carried_ D2 [h1; k; t; C]) B b h2 (drop_ D2 [h1; k; t; C]).
Local Definition moved := move_unary_arrow g W X a b A B l e r.
Local Definition restricted := GroupoidArrowRestriction.under To g W C X k t s ev.
Local Definition carried_arrow := carried_ (part_at P σ 3) [h2; h1; k; s; t; C].

Local Lemma first_beta_is_span : cone_beta P σ 1 = l.
Proof.
  assert (shape : type_ D1 = mH W X).
  { unfold D1, P. rewrite FibrationCommaTyping.unary_cell_signature_shape.
    change (last_gap (view (mapT W ((wk (length [W]) X)[! [W]]))) = mH W X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold cone_beta. cbv zeta. fold D1. rewrite shape. reflexivity.
Qed.
Local Lemma second_beta_is_span : cone_beta P σ 2 = e.
Proof.
  assert (shape : type_ D2 = mH W X).
  { unfold D2, P. rewrite FibrationCommaTyping.unary_cell_signature_shape.
    change (last_gap (view (mapT W ((wk (length [a; W]) X)[! [a; W]]))) = mH W X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  unfold cone_beta. cbv zeta. fold D2. rewrite shape. reflexivity.
Qed.

Local Lemma universal_unary_cone_typed Σ Γ :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ C star) /\ derivable Σ (j_tm Γ t (mapT C X)) /\
  derivable Σ (j_tm Γ s (mapT C X)) /\ derivable Σ (j_tm Γ ev (unary_arrow g C X t s)) /\
  derivable Σ (j_tm Γ k (mapT W C)) /\
  derivable Σ (j_tm Γ A (mapT W X)) /\ derivable Σ (j_tm Γ B (mapT W X)) /\
  derivable Σ (j_tm Γ l (eqm W X A a)) /\ derivable Σ (j_tm Γ e (eqm W X B b)) /\
  derivable Σ (j_tm Γ restricted (unary_arrow g W X A B)) /\
  derivable Σ (j_tm Γ moved (unary_arrow g W X A B)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed.
  destruct (unary_cell_generators_typed Σ Γ g X checked gap X_typed) as (C_typed & t_typed & s_typed & ev_typed).
  pose proof (unary_cell_cone_lift_typed Σ Γ g X W a b r checked gap X_typed W_typed a_typed b_typed r_typed) as k_typed.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed C_typed X_typed k_typed t_typed) as A_typed.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed C_typed X_typed k_typed s_typed) as B_typed.
  assert (l_typed : derivable Σ (j_tm Γ l (eqm W X A a))).
  { rewrite <- first_beta_is_span.
    exact (unary_cell_lift_end_comparison_typed Σ Γ g X W a b r true checked gap X_typed W_typed a_typed b_typed r_typed). }
  assert (e_typed : derivable Σ (j_tm Γ e (eqm W X B b))).
  { rewrite <- second_beta_is_span.
    exact (unary_cell_lift_end_comparison_typed Σ Γ g X W a b r false checked gap X_typed W_typed a_typed b_typed r_typed). }
  repeat split; try assumption.
  - exact (GroupoidArrowRestriction.pre_unary_typed Σ Γ To g W C X k t s ev checked gap W_typed C_typed X_typed
      k_typed t_typed s_typed ev_typed).
  - exact (move_unary_arrow_typed Σ Γ g W X a b A B l e r gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed e_typed r_typed).
Qed.

Definition unary_cell_lift_supplied_comparison :=
  unary_arrow_two g false W X A B restricted carried_arrow moved
    (lft P σ 3) (natural_cone_moved_arrow g X W a b r C t s k h1 h2).

Theorem unary_cell_lift_matches_supplied_arrow Σ Γ :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ unary_cell_lift_supplied_comparison
    (unary_arrow_eq g W X A B restricted moved)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed.
  destruct (universal_unary_cone_typed Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed)
    as (C_typed & t_typed & s_typed & _ & k_typed & A_typed & B_typed & _ & _ & restricted_typed & moved_typed).
  pose proof (lifted_component_typed g X W a b r Σ Γ 1 k_typed ltac:(lia)) as h1_typed.
  pose proof (lifted_component_typed g X W a b r Σ Γ 2 k_typed ltac:(lia)) as h2_typed.
  change (derivable Σ (j_tm Γ h1 (lift_result_type P σ 1))) in h1_typed.
  change (derivable Σ (j_tm Γ h2 (lift_result_type P σ 2))) in h2_typed.
  rewrite first_lift_type in h1_typed. rewrite second_lift_type in h2_typed.
  pose proof (natural_cone_moved_arrow_typed Σ Γ g X W a b r C t s k h1 h2 checked gap X_typed W_typed
    a_typed b_typed r_typed C_typed t_typed s_typed k_typed h1_typed h2_typed) as nat.
  assert (nat_type : cone_moved_arrow_type g X W a b r C t s k h1 h2 = unary_arrow_eq g W X A B carried_arrow moved) by reflexivity.
  rewrite nat_type in nat.
  assert (carried_typed : derivable Σ (j_tm Γ carried_arrow (unary_arrow g W X A B))).
  { pose proof nat as proof. unfold natural_cone_moved_arrow in proof.
    apply term_derivation_iff in proof as (ps & row & premises).
    exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises))). }
  pose proof (unary_cell_lift_directed_comparison_typed g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed) as lift_comparison.
  assert (lift_typed : derivable Σ (j_tm Γ (lft P σ 3) (unary_arrow_eq g W X A B carried_arrow restricted))).
  { cbv zeta in lift_comparison.
    change (derivable Σ (j_tm Γ (lft P σ 3)
      (eqT (ty_of (hom_of (pre W k (Cel (view (unary_arrow g C X t s)) ev)))) carried_arrow restricted))) in lift_comparison.
    rewrite unary_whisk_result_type in lift_comparison by exact gap. exact lift_comparison. }
  exact (unary_arrow_two_typed Σ Γ g false W X A B restricted carried_arrow moved (lft P σ 3) _
    gap W_typed X_typed A_typed B_typed restricted_typed carried_typed moved_typed lift_typed nat).
Qed.

Definition groupoid_unary_arrow_inverse c :=
  original_unary_inverse g W X a b A B l e
    (GroupoidArrowRestriction.under Eq g W C X k t s c).

Definition groupoid_unary_arrow_inverse_comparison c c' :=
  let u := GroupoidArrowRestriction.under Eq g W C X k t s c in
  let ar := arrow_of (Hom (Some ([W], X)) g []) A B u in
  let transported_comparison := unary_arrow_two g true W X A B ar restricted moved
    (restrict_unary_inverse g W C X k t s c ev c') unary_cell_lift_supplied_comparison in
  original_unary_inverse_comparison g W X a b A B l e u r transported_comparison.
End Universal.

Theorem groupoid_unary_arrow_invertible_typed Σ Γ g X W a b r c c' :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  let e := groupoid_unary_arrow_inverse g X W a b r c in
  derivable Σ (j_tm Γ e (eqm W X a b)) /\
  derivable Σ (j_tm Γ (groupoid_unary_arrow_inverse_comparison g X W a b r c c')
    (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) r)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed c_typed c'_typed.
  set (P := cell_sg g 1 X). set (σ := [r; b; a; W]).
  set (C := gen P 0). set (t := gen P 1). set (s := gen P 2). set (ev := gen P 3).
  set (k := lft P σ 0). set (A := thenm W C X k t). set (B := thenm W C X k s).
  set (e1 := l g X W a b r). set (e2 := e g X W a b r).
  set (restricted := GroupoidArrowRestriction.under To g W C X k t s ev).
  set (u := GroupoidArrowRestriction.under Eq g W C X k t s c).
  set (moved_input := move_unary_arrow g W X a b A B e1 e2 r).
  set (arr := arrow_of (Hom (Some ([W], X)) g []) A B u).
  destruct (universal_unary_cone_typed g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed)
    as (C_typed & t_typed & s_typed & ev_typed & k_typed & A_typed & B_typed & e1_typed & e2_typed &
        restricted_typed & moved_typed).
  destruct (restrict_unary_inverse_typed Σ Γ g W C X k t s c ev c' checked gap W_typed C_typed X_typed
    k_typed t_typed s_typed c_typed ev_typed c'_typed) as [u_typed restricted_inverse].
  assert (irr : derivable Σ (j_ty Γ (unary_arrow g W X A B))).
  { apply reflexivity_cell_formation; [|exact A_typed|exact B_typed|exact (conj (fun _ => I) gap)].
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|]. split; [exact X_typed|now constructor]. }
  pose proof (higher_arrow_typed Σ Γ g (mapT W X) A B u ltac:(discriminate) irr u_typed) as arr_typed.
  pose proof (unary_cell_lift_matches_supplied_arrow g X W a b r Σ Γ checked gap X_typed W_typed a_typed b_typed r_typed) as comparison.
  pose proof (unary_arrow_two_typed Σ Γ g true W X A B arr restricted moved_input _ _
    gap W_typed X_typed A_typed B_typed arr_typed restricted_typed moved_typed restricted_inverse comparison) as moved_inverse.
  split.
  - exact (original_unary_inverse_typed Σ Γ g W X a b A B e1 e2 u gap W_typed X_typed a_typed b_typed A_typed B_typed e1_typed e2_typed u_typed).
  - exact (original_unary_inverse_comparison_typed Σ Γ g W X a b A B e1 e2 u r _ gap W_typed X_typed a_typed b_typed A_typed B_typed
      e1_typed e2_typed u_typed r_typed moved_inverse).
Qed.

Corollary every_groupoid_unary_arrow_invertible Σ Γ g X W a b r c c' :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  exists e h, derivable Σ (j_tm Γ e (eqm W X a b)) /\
    derivable Σ (j_tm Γ h (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) r)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed c_typed c'_typed.
  exists (groupoid_unary_arrow_inverse g X W a b r c),
    (groupoid_unary_arrow_inverse_comparison g X W a b r c c').
  exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W a b r c c' checked gap X_typed W_typed
    a_typed b_typed r_typed c_typed c'_typed).
Qed.

Section CommaArrow.
Context (sign : sign) (side : side) (E X p : tm).
Let g := gap_at side.
Let T := comma sign side E X p.
Let W := T 0.
Let x := thenm W E X (T 1) p.
Let y := T 2.
Let a := match sign with Cocart => x | Cart => y end.
Let b := match sign with Cocart => y | Cart => x end.

Definition groupoid_lax_comma_inverse c := groupoid_unary_arrow_inverse g X W a b (T 3) c.
Definition groupoid_lax_comma_inverse_comparison c c' :=
  groupoid_unary_arrow_inverse_comparison g X W a b (T 3) c c'.
End CommaArrow.

Theorem groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let g := gap_at side in let T := comma sign side E X p in let W := T 0 in
  let x := thenm W E X (T 1) p in let y := T 2 in
  let a := match sign with Cocart => x | Cart => y end in
  let b := match sign with Cocart => y | Cart => x end in
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  let e := groupoid_lax_comma_inverse sign side E X p c in
  derivable Σ (j_tm Γ e (eqm W X a b)) /\
  derivable Σ (j_tm Γ (groupoid_lax_comma_inverse_comparison sign side E X p c c')
    (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) (T 3))).
Proof.
  intros checked E_typed X_typed p_typed g T W x y a b c_typed c'_typed.
  assert (gap : g <= 1) by (unfold g; destruct side; cbn; lia).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & projection & y_typed & phi_typed).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_typed E_typed X_typed projection p_typed) as x_typed.
  destruct sign.
  - exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W x y (T 3) c c' checked gap X_typed W_typed
      x_typed y_typed phi_typed c_typed c'_typed).
  - exact (groupoid_unary_arrow_invertible_typed Σ Γ g X W y x (T 3) c c' checked gap X_typed W_typed
      y_typed x_typed phi_typed c_typed c'_typed).
Qed.

Corollary groupoid_lax_comma_arrow_invertible Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let g := gap_at side in let T := comma sign side E X p in let W := T 0 in
  let x := thenm W E X (T 1) p in let y := T 2 in
  let a := match sign with Cocart => x | Cart => y end in
  let b := match sign with Cocart => y | Cart => x end in
  derivable Σ (j_tm Γ c (fst (grpd g 1 X))) -> derivable Σ (j_tm Γ c' (snd (grpd g 1 X) c)) ->
  exists e h, derivable Σ (j_tm Γ e (eqm W X a b)) /\
    derivable Σ (j_tm Γ h (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b e) (T 3))).
Proof.
  intros checked E_typed X_typed p_typed g T W x y a b c_typed c'_typed.
  exists (groupoid_lax_comma_inverse sign side E X p c),
    (groupoid_lax_comma_inverse_comparison sign side E X p c c').
  exact (groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed).
Qed.
End GroupoidUnaryArrowProofs.

Module GroupoidFibrationData.
(* The first six Fib fields on the exact map into a groupoid. *)
Import List.
Import Judgments Notions.
Import ProductProjectionTyping.
Import FibrationCommaTyping InvertibleUnaryLift.
Import ListNotations.

Section LiftFields.
Context (sign : sign) (side : side) (E X p : tm).
Let T := comma sign side E X p.
Let W := T 0.
Let x := thenm W E X (T 1) p.

Definition groupoid_fibration_objects := T 1.
Definition groupoid_fibration_lift := identity_lift_arrow side W E groupoid_fibration_objects.
Definition groupoid_fibration_projection c :=
  identity_lift_projection sign W X x (T 2) (groupoid_lax_comma_inverse sign side E X p c).
Definition groupoid_fibration_over c c' :=
  identity_lift_face sign side E X p W groupoid_fibration_objects (T 2) (T 3)
    (groupoid_lax_comma_inverse sign side E X p c) (groupoid_lax_comma_inverse_comparison sign side E X p c c').
End LiftFields.

Theorem groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let a := groupoid_fibration_objects sign side E X p in let l := groupoid_fibration_lift sign side E X p in
  let o := groupoid_fibration_projection sign side E X p c in
  let over := groupoid_fibration_over sign side E X p c c' in
  Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 a o l over (var 0));
     j_tm Γ p (fib_ty sign side X E p 1 a o l over (var 0));
     j_tm Γ a (fib_ty sign side X E p 2 a o l over (var 0));
     j_tm Γ o (fib_ty sign side X E p 3 a o l over (var 0));
     j_tm Γ l (fib_ty sign side X E p 4 a o l over (var 0));
     j_tm Γ over (fib_ty sign side X E p 5 a o l over (var 0))].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed a l o over.
  set (T := comma sign side E X p).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (T_typed & a_typed & b_typed & phi_typed).
  destruct (groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed) as [e_typed h_typed].
  set (e := groupoid_lax_comma_inverse sign side E X p c).
  set (h := groupoid_lax_comma_inverse_comparison sign side E X p c c').
  set (x := thenm (T 0) E X a p).
  assert (x_typed : derivable Σ (j_tm Γ x (mapT (T 0) X)))
    by exact (thenm_typed _ _ _ _ _ _ _ T_typed E_typed X_typed a_typed p_typed).
  assert (o_typed : derivable Σ (j_tm Γ o (eqm (T 0) X x (T 2)))).
  { exact (identity_lift_projection_typed Σ Γ sign (T 0) X x (T 2) e T_typed X_typed x_typed b_typed e_typed). }
  assert (l_typed : derivable Σ (j_tm Γ l (arrv sign side (T 0) E a a))).
  { destruct sign; exact (identity_lift_arrow_typed Σ Γ side (T 0) E a T_typed E_typed a_typed). }
  assert (over_typed : derivable Σ (j_tm Γ over (identity_lift_face_type sign side E X p (T 0) a (T 2) (T 3) e))).
  { exact (identity_lift_face_typed Σ Γ sign side E X p (T 0) a (T 2) (T 3) e h E_typed X_typed T_typed p_typed a_typed b_typed phi_typed e_typed h_typed). }
  repeat constructor; assumption.
Qed.

Corollary groupoid_identity_lift_data Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let a := T 1 in
  let l := identity_lift_arrow side (T 0) E a in
  exists o over, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 a o l over (var 0));
     j_tm Γ p (fib_ty sign side X E p 1 a o l over (var 0));
     j_tm Γ a (fib_ty sign side X E p 2 a o l over (var 0));
     j_tm Γ o (fib_ty sign side X E p 3 a o l over (var 0));
     j_tm Γ l (fib_ty sign side X E p 4 a o l over (var 0));
     j_tm Γ over (fib_ty sign side X E p 5 a o l over (var 0))].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T a l.
  exists (groupoid_fibration_projection sign side E X p c), (groupoid_fibration_over sign side E X p c c').
  exact (groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed).
Qed.
End GroupoidFibrationData.

Module ChiInverseCompletion.
(* Turn the two map comparisons into the inverse pair required by Fib. *)
Import List Lia.
Import Judgments Notions.
Import LiftCarrierFormation Presupposition ResidualFormation TermFormation.
Import ChiConeStructures ChiIdentityMaps ChiLeftInverse ChiSourceChange FibrationCommaTyping InvertibleUnaryLift.
Import GroupoidFibrationData.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_inverse_part b sign side E X p T u right :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let χ := identity_chi sign side E X p T u in let back := identity_chi_reverse sign side E X p T u in
  inv b 0 star (gen L 0) (gen R 0) χ back back right (chi_identity_left_inverse sign side E X p T u).

Theorem identity_chi_inverse_from_right Σ Γ sign side E X p T u right :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let a := identity_lift_arrow side T E u in
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let χ := identity_chi sign side E X p T u in let back := identity_chi_reverse sign side E X p T u in
  derivable Σ (j_tm Γ right
    (eqm (gen R 0) (gen R 0) (thenm (gen R 0) (gen L 0) (gen R 0) back χ) (id_ob (gen R 0)))) ->
  derivable Σ (j_tm Γ (chi_inverse_part false sign side E X p T u right) (cart1 sign side E X p T u u a)) /\
  derivable Σ (j_tm Γ (chi_inverse_part true sign side E X p T u right)
    (cart2 sign side E X p T u u a (chi_inverse_part false sign side E X p T u right))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed a L R χ back right_typed.
  pose proof (identity_lift_arrow_typed Σ Γ side T E u T_typed E_typed u_typed) as arrow.
  assert (a_typed : derivable Σ (j_tm Γ a (arrv sign side T E u u))) by now destruct sign.
  pose proof (chi_map_typed Σ Γ sign side E X p T u u a checked E_typed X_typed p_typed
    T_typed u_typed u_typed a_typed) as chi_typed.
  pose proof (identity_chi_reverse_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as back_typed.
  pose proof (chi_identity_left_inverse_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as left_typed.
  destruct (lax_comma_generators_typed Σ Γ sign side T E u checked T_typed E_typed u_typed) as [L_typed _].
  change (derivable Σ (j_tm Γ (gen L 0) star)) in L_typed.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as points.
  assert (R_typed : derivable Σ (j_tm Γ (gen R 0) star)).
  { assert (η : Sg Last (entries R) = R) by apply identity_chi_right_direction.
    rewrite η in points.
    assert (binding : nth_error (sg_ctx (entries R)) 5 = Some star).
    { unfold R. rewrite identity_chi_right_context.
      unfold identity_chi_left. now rewrite ChiSourceChange.left_chi_shape. }
    pose proof (typed_argument_at _ _ _ _ _ _ points binding) as point.
    assert (size : sg_size R = 6) by exact (Logic.proj1 (identity_chi_right_widths sign side E X p T u)).
    unfold gens in point. now rewrite size in point. }
  assert (map_formed : derivable Σ (j_ty Γ (mapT (gen L 0) (gen R 0)))).
  { apply maps_formation_iff. split; [exact (term_context _ _ _ _ R_typed)|]. split; [exact R_typed|now constructor]. }
  set (ps := [j_ty Γ (mapT (gen L 0) (gen R 0)); j_side (s_gap Eq 0 star);
    j_tm Γ χ (mapT (gen L 0) (gen R 0)); j_tm Γ back (mapT (gen R 0) (gen L 0));
    j_tm Γ back (mapT (gen R 0) (gen L 0));
    j_tm Γ right (eqm (gen R 0) (gen R 0) (thenm (gen R 0) (gen L 0) (gen R 0) back χ) (id_ob (gen R 0)));
    j_tm Γ (chi_identity_left_inverse sign side E X p T u)
      (eqm (gen L 0) (gen L 0) (thenm (gen L 0) (gen R 0) (gen L 0) χ back) (id_ob (gen L 0)))]).
  assert (premises : Forall (derivable Σ) ps).
  { unfold ps. constructor; [exact map_formed|]. constructor.
    - eapply derive; [apply r_side; split; [discriminate|now split]|constructor].
    - constructor; [exact chi_typed|]. constructor; [exact back_typed|].
      constructor; [exact back_typed|]. constructor; [exact right_typed|].
      constructor; [exact left_typed|constructor]. }
  split; eapply (derive Σ _ ps); [apply r_tm; reflexivity|exact premises|apply r_tm; reflexivity|exact premises].
Qed.

Theorem groupoid_fibration_from_chi_right Σ Γ sign side E X p c c' right :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow side W E u in
  let L := identity_chi_left sign side E W u in let R := identity_chi_right sign side E X p W u in
  derivable Σ (j_tm Γ right (eqm (gen R 0) (gen R 0)
    (thenm (gen R 0) (gen L 0) (gen R 0)
      (identity_chi_reverse sign side E X p W u) (identity_chi sign side E X p W u))
    (id_ob (gen R 0)))) ->
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign side X E p 7 u o l over invχ)].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T W u l L R right_typed.
  destruct (groupoid_identity_lift_data Σ Γ sign side E X p c c' checked E_typed X_typed p_typed c_typed c'_typed)
    as (o & over & data).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & u_typed & _).
  destruct (identity_chi_inverse_from_right Σ Γ sign side E X p W u right checked E_typed X_typed
    p_typed W_typed u_typed right_typed) as [inv_typed cmp_typed].
  exists o, over, (chi_inverse_part false sign side E X p W u right),
    (chi_inverse_part true sign side E X p W u right).
  apply Forall_app with (l1 :=
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over (v 0));
     j_tm Γ p (fib_ty sign side X E p 1 u o l over (v 0));
     j_tm Γ u (fib_ty sign side X E p 2 u o l over (v 0));
     j_tm Γ o (fib_ty sign side X E p 3 u o l over (v 0));
     j_tm Γ l (fib_ty sign side X E p 4 u o l over (v 0));
     j_tm Γ over (fib_ty sign side X E p 5 u o l over (v 0))]).
  split; [exact data|]. now repeat constructor.
Qed.
End ChiInverseCompletion.

Module ChiRightAssembly.
(* The right inverse comparison for χ at an identity lift. *)
Import List.
Import Judgments.
Import LiftCarrierFormation Presupposition ProductProjectionTyping RecordedSignatureSyntax SubstitutionJudgment TermFormation.
Import ChiConeAction ChiConeStructures ChiForwardNaturality ChiIdentityMaps ChiLeftInverse ChiRightLiftChanges LastCarrierUnits LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition right_fields R := firstn 5 (entries R).
Local Lemma right_carrier_shape sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in Sg Last (right_fields R ++ [carrier]) = R.
Proof. unfold right_fields; destruct sign, side; reflexivity. Qed.

Definition chi_identity_right_comparison sign side E X p T u pointwise :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  chain_three_maps B B composite (chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3))
    (lft R (gens R) 0) (id_ob B) (back_then_chi_naturality sign side E X p T u) pointwise
    (last_first_carrier_unit (right_fields R)).

Theorem chi_identity_right_comparison_typed Σ Γ sign side E X p T u pointwise :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  let cone_image := chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3) in
  derivable Σ (j_tm Γ pointwise (eqm B B cone_image (lft R (gens R) 0))) ->
  derivable Σ (j_tm Γ (chi_identity_right_comparison sign side E X p T u pointwise) (eqm B B composite (id_ob B))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R B composite cone_image typed_pointwise.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  fold R in signature.
  assert (shape : Sg Last (right_fields R ++ [carrier]) = R) by apply right_carrier_shape.
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as points.
  assert (eta : Sg Last (entries R) = R) by apply identity_chi_right_eta.
  rewrite eta in points.
  assert (binding : nth_error (sg_ctx (entries R)) 5 = Some star) by (unfold R; destruct sign, side; reflexivity).
  pose proof (typed_argument_at _ _ _ _ _ _ points binding) as B_typed.
  assert (g : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0]) by apply identity_chi_right_gens.
  rewrite g in B_typed. change (derivable Σ (j_tm Γ B star)) in B_typed.
  pose proof (last_first_carrier_lift_typed (right_fields R) Σ Γ (gens R)) as inferred_self.
  change (signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_args Γ (gens R) (sg_ctx (entries (Sg Last (right_fields R ++ [carrier]))))) ->
    derivable Σ (j_tm Γ (lft (Sg Last (right_fields R ++ [carrier])) (gens R) 0)
      (mapT (nth (total entry_size (right_fields R)) (gens R) (v 0)) (gen (Sg Last (right_fields R ++ [carrier])) 0))))
    in inferred_self.
  rewrite shape in inferred_self. specialize (inferred_self signature points).
  assert (width : total entry_size (right_fields R) = 5) by (unfold right_fields, R; destruct sign, side; reflexivity).
  assert (head : nth (total entry_size (right_fields R)) (gens R) (v 0) = B) by (rewrite width, g; reflexivity).
  rewrite head in inferred_self.
  change (derivable Σ (j_tm Γ (lft R (gens R) 0) (mapT B B))) in inferred_self.
  pose proof (last_first_carrier_unit_typed (right_fields R) Σ Γ checked) as unit.
  change (operation_entries (entries (Sg Last (right_fields R ++ [carrier]))) ->
    signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_tm Γ (last_first_carrier_unit (right_fields R))
      (eqm (gen (Sg Last (right_fields R ++ [carrier])) 0) (gen (Sg Last (right_fields R ++ [carrier])) 0)
      (lft (Sg Last (right_fields R ++ [carrier])) (gens (Sg Last (right_fields R ++ [carrier]))) 0)
      (id_ob (gen (Sg Last (right_fields R ++ [carrier])) 0))))) in unit.
  rewrite shape in unit.
  specialize (unit (identity_chi_right_operations sign side E X p T u) signature).
  pose proof (back_then_chi_naturality_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed
    T_typed u_typed) as natural.
  cbv zeta in natural. fold R L B composite cone_image in natural.
  assert (formed : derivable Σ (j_ty Γ (eqm B B composite cone_image))).
  { unfold back_then_chi_naturality, chi_left_lift_naturality, natural_last_map in natural.
    apply term_derivation_iff in natural as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [composite_typed image_typed].
  unfold chi_identity_right_comparison. cbv zeta. fold L R B composite cone_image.
  exact (chain_three_maps_typed Σ Γ B B composite cone_image (lft R (gens R) 0) (id_ob B) _ _ _
    B_typed B_typed composite_typed image_typed inferred_self (object_identity_typed Σ Γ B B_typed)
    natural typed_pointwise unit).
Qed.
End ChiRightAssembly.

Module GroupoidFibration.
(* The two comparisons give the exact groupoid fibration data. *)
Import List.
Import Judgments Notions.
Import ChiConeStructures ChiIdentityMaps ChiRightSpecialization FibrationCommaTyping InvertibleUnaryLift.
Import ChiRightPointwiseComparisons.
Import ChiInverseCompletion ChiRightAssembly ChiRightPointwise GroupoidFibrationData.
Import ListNotations.

Definition chi_identity_right_inverse sign side E X p T u :=
  let R := identity_chi_right sign side E X p T u in
  chi_identity_right_comparison sign side E X p T u
    (sub (at_ (gens R ++ [u; T; p; X; E])) (right_pointwise_template sign side)).

Theorem chi_identity_right_inverse_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_tm Γ (chi_identity_right_inverse sign side E X p T u) (eqm (gen R 0) (gen R 0)
    (thenm (gen R 0) (gen L 0) (gen R 0) (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u))
    (id_ob (gen R 0)))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R.
  unfold chi_identity_right_inverse. cbv zeta. fold R.
  apply chi_identity_right_comparison_typed; try assumption.
  apply specialize_right_template; try assumption. apply right_pointwise_template_typed.
Qed.

Section FibrationFields.
Context (sign : sign) (side : side) (E X p : tm).
Let T := comma sign side E X p.
Let W := T 0.
Let u := groupoid_fibration_objects sign side E X p.
Let l := groupoid_fibration_lift sign side E X p.
Let right := chi_identity_right_inverse sign side E X p W u.

Definition groupoid_fibration_chi_inverse := chi_inverse_part false sign side E X p W u right.
Definition groupoid_fibration_chi_inverse_comparison := chi_inverse_part true sign side E X p W u right.

Definition groupoid_fibration_judgments Γ c c' :=
  let o := groupoid_fibration_projection sign side E X p c in
  let over := groupoid_fibration_over sign side E X p c c' in
  let invχ := groupoid_fibration_chi_inverse in
  [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
   j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
   j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
   j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
   j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
   j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
   j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
   j_tm Γ groupoid_fibration_chi_inverse_comparison (fib_ty sign side X E p 7 u o l over invχ)].
End FibrationFields.

Theorem groupoid_fibration_fields_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  Forall (derivable Σ) (groupoid_fibration_judgments sign side E X p Γ c c').
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed.
  set (T := comma sign side E X p). set (W := T 0).
  set (u := groupoid_fibration_objects sign side E X p).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & u_typed & _).
  pose proof (chi_identity_right_inverse_typed Σ Γ sign side E X p W u checked E_typed X_typed p_typed
    W_typed u_typed) as right_typed.
  destruct (identity_chi_inverse_from_right Σ Γ sign side E X p W u _ checked E_typed X_typed p_typed
    W_typed u_typed right_typed) as [inv_typed cmp_typed].
  pose proof (groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' checked E_typed X_typed p_typed
    c_typed c'_typed) as first_fields.
  unfold groupoid_fibration_judgments. cbv zeta.
  apply Forall_app with (l1 := firstn 6 (groupoid_fibration_judgments sign side E X p Γ c c')).
  split; [exact first_fields|now repeat constructor].
Qed.

Corollary groupoid_fibration_after_fields_typed Σ Γ sign E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd 1 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd 1 1 X) c)) ->
  Forall (derivable Σ) (groupoid_fibration_judgments sign After E X p Γ c c').
Proof. exact (groupoid_fibration_fields_typed Σ Γ sign After E X p c c'). Qed.

Corollary groupoid_fibration_matching_gap Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow side W E u in
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign side X E p 7 u o l over invχ)].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T W u l.
  exists (groupoid_fibration_projection sign side E X p c), (groupoid_fibration_over sign side E X p c c'),
    (groupoid_fibration_chi_inverse sign side E X p), (groupoid_fibration_chi_inverse_comparison sign side E X p).
  exact (groupoid_fibration_fields_typed Σ Γ sign side E X p c c' checked E_typed X_typed p_typed
    c_typed c'_typed).
Qed.

Corollary groupoid_fibration_after Σ Γ sign E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd 1 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd 1 1 X) c)) ->
  let T := comma sign After E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow After W E u in
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign After X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign After X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign After X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign After X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign After X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign After X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign After X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign After X E p 7 u o l over invχ)].
Proof. exact (groupoid_fibration_matching_gap Σ Γ sign After E X p c c'). Qed.
End GroupoidFibration.
