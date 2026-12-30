(* The binary tensor lift and its contraction at a displayed multimap. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPostcompositionTyping CommaObjectFormation
  CompleteSubstitution ConeSubstitution DiskProjectionSubstitution Presupposition
  RunSound SourceSubstitution SubstitutionJudgment TermFormation TensorFormation.
Import ListNotations.
Definition binary_comp A B X Z m h := term (postc (map_cel [A;B] X m) Z h).
Local Definition carrier_motive X := ordinary_motive (eMor (Sg First [carrier]) [X]).
Definition binary_carrier A B X Z m h :=
  con (carrier_motive X) (maps [wk 2 A; wk 2 B] (var 1)) m [h; Z].
Local Definition binary_right_unit A B X m :=
  let D := [maps [var 2; var 1] (var 0); star; star; star] in
  let T := eqT (maps [var 3;var 2] (var 1))
    (var 0) (binary_comp (var 3) (var 2) (var 1) (var 1) (var 0) (id_ob (var 1))) in
  coh D T [m; X; B; A].
Local Definition binary_carrier_comparison A B X Z m h :=
  let C := maps [wk 2 A; wk 2 B] (var 1) in
  let lhs := binary_carrier (wk 2 A) (wk 2 B) (wk 2 X) (var 1) (wk 2 m) (var 0) in
  let rhs := binary_comp (wk 2 A) (wk 2 B) (wk 2 X) (var 1) (wk 2 m) (var 0) in
  let edges := [(0, 1, conb (carrier_motive X) C m); (1, 2, binary_right_unit A B X m)] in
  let at_point := [binary_carrier A B X X m (id_ob X); m; binary_comp A B X X m (id_ob X)] in
  con (carrier_motive X) (eqT C lhs rhs) (glue (last_gap (view (maps [A;B] X))) at_point edges 0 2) [h; Z].
Local Definition comp_ctx := [maps [var 2] (var 1); maps [var 3;var 2] (var 1); star;star;star;star].
Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma binary_carrier_comparison_template :
  let A := var 5 in let B := var 4 in let X := var 3 in let Z := var 2 in let m := var 1 in let h := var 0 in
  derivable [] (j_tm comp_ctx (binary_carrier_comparison A B X Z m h)
    (eqT (maps [A;B] Z) (binary_carrier A B X Z m h) (binary_comp A B X Z m h))).
Proof.
  cbn zeta. apply (run_sound [] 35 [] _ empty_ctx). vm_compute. reflexivity.
Qed.


Lemma binary_comp_substitution f A B X Z m h :
  sub f (binary_comp A B X Z m h) =
  binary_comp (sub f A) (sub f B) (sub f X) (sub f Z) (sub f m) (sub f h).
Proof. reflexivity. Qed.

Local Lemma binary_carrier_substitution f A B X Z m h :
  sub f (binary_carrier A B X Z m h) =
  binary_carrier (sub f A) (sub f B) (sub f X) (sub f Z) (sub f m) (sub f h).
Proof.
  unfold binary_carrier, carrier_motive.
  change (con (carrier_motive (sub f X))
    (maps [sub (up_sub 2 f) (wk 2 A); sub (up_sub 2 f) (wk 2 B)] (var 1))
    (sub f m) [sub f h; sub f Z] =
    con (carrier_motive (sub f X)) (maps [wk 2 (sub f A); wk 2 (sub f B)] (var 1)) (sub f m) [sub f h; sub f Z]).
  now rewrite !sub_wk_ambient.
Qed.

Local Lemma binary_carrier_comparison_substitution f A B X Z m h :
  sub f (binary_carrier_comparison A B X Z m h) =
  binary_carrier_comparison (sub f A) (sub f B) (sub f X) (sub f Z) (sub f m) (sub f h).
Proof.
  unfold binary_carrier_comparison at 1.
  cbn [sub tr_tm tr_motive tr_tel tel_size sg_size total entry_size sg_mor].
  fold sub sub_ty carrier_motive.
  rewrite subst_eqT, binary_carrier_substitution, binary_comp_substitution.
  cbn [sub_ty tr_ty]. fold sub.
  rewrite !sub_wk_ambient, subst_glue.
  cbn [sub_args map].
  rewrite binary_carrier_substitution, binary_comp_substitution.
  unfold carrier_motive.
  cbn [motive_tel tel_size sg_size sg_mor entries total entry_size mor_size Nat.add].
  cbn [sub tr_tm tr_motive tr_tel tel_size sg_size sg_mor entries total entry_size mor_size Nat.add].
  cbn [map]. fold sub. now rewrite !sub_wk_ambient.
Qed.

Theorem binary_carrier_comparison_typed Σ Γ A B X Z m h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  derivable Σ (j_tm Γ h (maps [X] Z)) ->
  derivable Σ (j_tm Γ (binary_carrier_comparison A B X Z m h)
    (eqT (maps [A; B] Z) (binary_carrier A B X Z m h) (binary_comp A B X Z m h))).
Proof.
  intros registry A_typed B_typed X_typed Z_typed m_typed h_typed.
  pose proof (derivable_registry_extension [] Σ _ binary_carrier_comparison_template) as template.
  assert (args : derivable Σ (j_sub Γ [h; m; Z; X; B; A] comp_ctx)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite binary_carrier_comparison_substitution, subst_eqT, binary_carrier_substitution,
    binary_comp_substitution in instance. exact instance.
Qed.

Definition tensor_m A B := gen (tensor_sg A B) 1.
Definition tensor_lift_map A B C m := lft (tensor_sg A B) [m; C] 0.
Definition tensor_lift_unit A B C m h e :=
  let T := tensor A B in let t := tensor_lift_map A B C m in
  con (ordinary_motive (eLift (tensor_sg A B) [m; C]))
    (eqT (maps [wk 2 T] (wk 2 C)) (wk 2 t) (var 1))
    (reflT (maps [T] C) t) [e; h].

Local Definition tensor_unit_ctx :=
  eqT (maps [var 4;var 3] (var 2))
    (binary_carrier (var 4) (var 3) (tensor (var 4) (var 3)) (var 2)
      (tensor_m (var 4) (var 3)) (var 0)) (var 1) ::
  [maps [tensor (var 3) (var 2)] (var 1); maps [var 2;var 1] (var 0); star;star;star].

Local Lemma tensor_unit_template :
  let A := var 5 in let B := var 4 in let C := var 3 in let m := var 2 in let h := var 1 in let e := var 0 in
  derivable [] (j_tm tensor_unit_ctx (tensor_lift_unit A B C m h e)
    (eqT (maps [tensor A B] C) (tensor_lift_map A B C m) h)).
Proof.
  cbn zeta. apply (run_sound [] 35 [] _ empty_ctx). vm_compute. reflexivity.
Qed.

Local Lemma tensor_lift_component_template :
  let A := var 3 in let B := var 2 in let C := var 1 in let m := var 0 in
  derivable [] (j_tm [maps [var 2; var 1] (var 0);star;star;star] (lft (tensor_sg A B) [m; C] 1)
    (eqT (maps [A;B] C) (binary_carrier A B (tensor A B) C (tensor_m A B) (tensor_lift_map A B C m)) m)).
Proof.
  cbn zeta. apply (run_sound [] 35 [] _ empty_ctx). vm_compute. reflexivity.
Qed.

Local Lemma tensor_m_substitution f A B :
  sub f (tensor_m A B) = tensor_m (sub f A) (sub f B).
Proof.
  unfold tensor_m.
  change (gen (sub_sg f (tensor_sg A B)) 1 = gen (tensor_sg (sub f A) (sub f B)) 1).
  now rewrite tensor_signature_substitution.
Qed.

Local Lemma tensor_lift_substitution f A B C m i :
  sub f (lft (tensor_sg A B) [m; C] i) =
  lft (tensor_sg (sub f A) (sub f B)) [sub f m; sub f C] i.
Proof.
  change (lft (sub_sg f (tensor_sg A B)) [sub f m; sub f C] i =
    lft (tensor_sg (sub f A) (sub f B)) [sub f m; sub f C] i).
  now rewrite tensor_signature_substitution.
Qed.

Local Lemma subst_maps f Xs X :
  sub_ty f (maps Xs X) = maps (map (sub f) Xs) (sub f X).
Proof. reflexivity. Qed.

Local Lemma tensor_lift_unit_substitution f A B C m h e :
  sub f (tensor_lift_unit A B C m h e) =
  tensor_lift_unit (sub f A) (sub f B) (sub f C) (sub f m) (sub f h) (sub f e).
Proof.
  unfold tensor_lift_unit at 1.
  change (con (ordinary_motive (eLift (sub_sg f (tensor_sg A B)) [sub f m; sub f C]))
    (sub_ty (up_sub 2 f) (eqT (maps [wk 2 (tensor A B)] (wk 2 C))
      (wk 2 (tensor_lift_map A B C m)) (var 1)))
    (sub f (reflT (maps [tensor A B] C) (tensor_lift_map A B C m))) [sub f e; sub f h] =
    tensor_lift_unit (sub f A) (sub f B) (sub f C) (sub f m) (sub f h) (sub f e)).
  rewrite subst_eqT, subst_reflT, !subst_maps. cbn [map].
  rewrite !sub_wk_ambient, tensor_signature_substitution, !tensor_object_substitution.
  unfold tensor_lift_map. now rewrite !tensor_lift_substitution.
Qed.

Local Lemma tensor_lift_component_typed Σ Γ A B C m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ m (maps [A; B] C)) ->
  derivable Σ (j_tm Γ (lft (tensor_sg A B) [m; C] 1)
    (eqT (maps [A; B] C) (binary_carrier A B (tensor A B) C (tensor_m A B) (tensor_lift_map A B C m)) m)).
Proof.
  intros registry A_typed B_typed C_typed m_typed.
  pose proof (derivable_registry_extension [] Σ _ tensor_lift_component_template) as template.
  assert (args : derivable Σ (j_sub Γ [m; C; B; A] [maps [var 2;var 1] (var 0);star;star;star])).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite tensor_lift_substitution, subst_eqT, binary_carrier_substitution, tensor_object_substitution,
    tensor_m_substitution in instance.
  unfold tensor_lift_map in instance. rewrite tensor_lift_substitution in instance.
  exact instance.
Qed.

Local Lemma tensor_lift_unit_from_component_typed Σ Γ A B C m h e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ m (maps [A; B] C)) ->
  derivable Σ (j_tm Γ h (maps [tensor A B] C)) ->
  derivable Σ (j_tm Γ e (eqT (maps [A; B] C) (binary_carrier A B (tensor A B) C (tensor_m A B) h) m)) ->
  derivable Σ (j_tm Γ (tensor_lift_unit A B C m h e)
    (eqT (maps [tensor A B] C) (tensor_lift_map A B C m) h)).
Proof.
  intros registry A_typed B_typed C_typed m_typed h_typed e_typed.
  pose proof (derivable_registry_extension [] Σ _ tensor_unit_template) as template.
  assert (args : derivable Σ (j_sub Γ [e; h; m; C; B; A] tensor_unit_ctx)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    unfold tensor_unit_ctx.
    apply arguments_ext_iff. split.
    - do 5 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed).
    - rewrite subst_eqT, binary_carrier_substitution, tensor_object_substitution, tensor_m_substitution.
      exact e_typed. }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite tensor_lift_unit_substitution, subst_eqT in instance.
  change (derivable Σ (j_tm Γ (tensor_lift_unit A B C m h e)
    (eqT (maps [sub (at_ [e; h; m; C; B; A]) (tensor (var 5) (var 4))] C)
      (sub (at_ [e; h; m; C; B; A]) (lft (tensor_sg (var 5) (var 4)) [var 2; var 3] 0)) h))) in instance.
  rewrite tensor_object_substitution, tensor_lift_substitution in instance. exact instance.
Qed.

Local Definition binary_chain_context (reverse_first : bool) :=
  [eqT (maps [var 6; var 5] (var 4)) (var 2) (var 1);
   (if reverse_first then eqT (maps [var 5; var 4] (var 3)) (var 1) (var 2)
    else eqT (maps [var 5; var 4] (var 3)) (var 2) (var 1));
   maps [var 4;var 3] (var 2); maps [var 3;var 2] (var 1);
   maps [var 2;var 1] (var 0); star;star;star].

Definition binary_chain reverse_first A B X p q r e f :=
  coh (binary_chain_context reverse_first) (eqT (maps [var 7; var 6] (var 5)) (var 4) (var 2))
    [f; e; r; q; p; X; B; A].

Local Lemma binary_chain_template reverse_first :
  let A := var 7 in let B := var 6 in let X := var 5 in let p := var 4 in let q := var 3 in
  let r := var 2 in let e := var 1 in let f := var 0 in
  derivable [] (j_tm (binary_chain_context reverse_first) (binary_chain reverse_first A B X p q r e f)
    (eqT (maps [A; B] X) p r)).
Proof.
  destruct reverse_first; cbn zeta; apply (run_sound [] 20 [] _ empty_ctx); vm_compute; reflexivity.
Qed.

Lemma binary_chain_typed Σ Γ (reverse_first : bool) A B X p q r e f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [A; B] X)) -> derivable Σ (j_tm Γ q (maps [A; B] X)) ->
  derivable Σ (j_tm Γ r (maps [A; B] X)) ->
  derivable Σ (j_tm Γ e (if reverse_first then eqT (maps [A; B] X) q p else eqT (maps [A; B] X) p q)) ->
  derivable Σ (j_tm Γ f (eqT (maps [A; B] X) q r)) ->
  derivable Σ (j_tm Γ (binary_chain reverse_first A B X p q r e f) (eqT (maps [A; B] X) p r)).
Proof.
  intros registry A_typed B_typed X_typed p_typed q_typed r_typed e_typed f_typed.
  pose proof (derivable_registry_extension [] Σ _ (binary_chain_template reverse_first)) as template.
  assert (args : derivable Σ (j_sub Γ [f; e; r; q; p; X; B; A] (binary_chain_context reverse_first))).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    destruct reverse_first; unfold binary_chain_context;
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ A_typed). }
  exact (substitute_complete_term Σ registry _ _ _ _ _ args template).
Qed.

Local Lemma binary_carrier_typed_from_comparison Σ Γ A B X Z m h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (binary_carrier_comparison A B X Z m h)
    (eqT (maps [A; B] Z) (binary_carrier A B X Z m h) (binary_comp A B X Z m h))) ->
  derivable Σ (j_tm Γ (binary_carrier A B X Z m h) (maps [A; B] Z)).
Proof.
  intros checked comparison.
  apply term_derivation_iff in comparison as (ps & row & premises).
  apply (contraction_rule_formation _ _ _ _ _ _ _ _ checked) in row; [|exact premises].
  exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ row)).
Qed.

Definition tensor_unit_witness A B C m h e :=
  let T := tensor A B in let n := tensor_m A B in
  let transported := binary_carrier A B T C n h in let composite := binary_comp A B T C n h in
  let comparison := binary_carrier_comparison A B T C n h in
  tensor_lift_unit A B C m h (binary_chain false A B C transported composite m comparison e).

Definition tensor_beta_witness A B C m :=
  let T := tensor A B in let n := tensor_m A B in let h := tensor_lift_map A B C m in
  let transported := binary_carrier A B T C n h in let composite := binary_comp A B T C n h in
  let comparison := binary_carrier_comparison A B T C n h in
  binary_chain true A B C composite transported m comparison (lft (tensor_sg A B) [m; C] 1).

Theorem tensor_lift_unit_typed Σ Γ A B C m h e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ m (maps [A; B] C)) ->
  derivable Σ (j_tm Γ h (maps [tensor A B] C)) ->
  derivable Σ (j_tm Γ e (eqT (maps [A; B] C) (binary_comp A B (tensor A B) C (tensor_m A B) h) m)) ->
  derivable Σ (j_tm Γ (tensor_unit_witness A B C m h e)
    (eqT (maps [tensor A B] C) (tensor_lift_map A B C m) h)).
Proof.
  intros checked A_typed B_typed C_typed m_typed h_typed e_typed.
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as gen_typed.
  pose proof (binary_carrier_comparison_typed Σ Γ A B (tensor A B) C (tensor_m A B) h
    checked A_typed B_typed T_typed C_typed gen_typed h_typed) as comparison.
  pose proof (binary_postcomposition_typed Σ Γ A B (tensor A B) C (tensor_m A B) h
    checked A_typed B_typed T_typed C_typed gen_typed h_typed) as composite_typed.
  pose proof (binary_carrier_typed_from_comparison _ _ _ _ _ _ _ _ checked comparison) as carried_typed.
  apply tensor_lift_unit_from_component_typed; try assumption.
  exact (binary_chain_typed Σ Γ false A B C _ _ _ _ _ checked A_typed B_typed C_typed
    carried_typed composite_typed m_typed comparison e_typed).
Qed.

Theorem tensor_lift_beta_typed Σ Γ A B C m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ m (maps [A; B] C)) ->
  derivable Σ (j_tm Γ (tensor_beta_witness A B C m)
    (eqT (maps [A; B] C) (binary_comp A B (tensor A B) C (tensor_m A B) (tensor_lift_map A B C m)) m)).
Proof.
  intros checked A_typed B_typed C_typed m_typed.
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as gen_typed.
  pose proof (tensor_lift_typed Σ Γ A B C m checked A_typed B_typed C_typed m_typed) as lift_typed.
  pose proof (binary_carrier_comparison_typed Σ Γ A B (tensor A B) C (tensor_m A B)
    (tensor_lift_map A B C m) checked A_typed B_typed T_typed C_typed gen_typed lift_typed) as comparison.
  pose proof (binary_postcomposition_typed Σ Γ A B (tensor A B) C (tensor_m A B)
    (tensor_lift_map A B C m) checked A_typed B_typed T_typed C_typed gen_typed lift_typed) as composite_typed.
  pose proof (binary_carrier_typed_from_comparison _ _ _ _ _ _ _ _ checked comparison) as carried_typed.
  pose proof (tensor_lift_component_typed Σ Γ A B C m checked A_typed B_typed C_typed m_typed) as component.
  exact (binary_chain_typed Σ Γ true A B C _ _ _ _ _ checked A_typed B_typed C_typed
    composite_typed carried_typed m_typed comparison component).
Qed.
