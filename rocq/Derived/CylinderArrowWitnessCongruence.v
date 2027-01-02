(* Reconstructing a cylinder equation respects a higher comparison of its directed witnesses. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ConeSubstitution ContractionReflexivity
  ContractionReflexivityTyping CylinderEquationReconstruction CylinderUniqueness DirectedPullbackCylinder
  EqualityTelescopeFormation InverseResidualSubstitution PasteSubstitution Presupposition RenamingSound RenamingSyntax
  ResultTypeFormation SelfPullDataSubstitution SourceSubstitution SubstitutionContractions TypedRenaming.
From CaTTExp.Derived Require Import FixedTypePathCongruence.
Import ListNotations.

Module R := CylinderEquationReconstruction.
Section Comparison.
Context (s : side) (W X m n low high a b e : tm).
Local Definition L := cylinder_left_inputs s W.
Local Definition R0 := cylinder_right_inputs s W.
Local Definition P := R.endpoint s W X m false.
Local Definition Q := R.endpoint s W X m true.
Local Definition arrow := R.arrow s W X m.
Local Definition C := arr L R0 X [] P Q arrow 0.
Local Definition T := maps (cylinder_inputs s W) X.
Local Definition A := arr_part L R0 X [] P Q arrow 3 n low high.
Local Definition B := eqT T C n.
Local Definition through x := cylinder_to_center L R0 X P Q arrow n low high x.
Local Definition F :=
  cylinder_to_center (map (wk 1) L) (map (wk 1) R0) (wk 1 X)
    (wk 1 P) (wk 1 Q) (wk 1 arrow) (wk 1 n) (wk 1 low) (wk 1 high) (var 0).
Local Definition id := reflT B (through a).
Definition cylinder_arrow_witness_congruence :=
  fixed_type_path_congruence (gap_at s) A B F a b e id.

Local Lemma function_at x : F[! [x]] = through x.
Proof.
  unfold F, through, cylinder_to_center, CylinderUniqueness.cylinder_equality_motive.
  rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient, subst_reflT.
  unfold CylinderUniqueness.cylinder_center, CylinderUniqueness.cylinder_type.
  cbn [sub tr_tm tr_tel tr_motive].
  unfold L, R0; destruct s; cbn [cylinder_left_inputs cylinder_right_inputs map app sub_motive tr_motive tr_tel sub_args];
    rewrite ?InverseResidualSubstitution.subst_maps; cbn [sub_args map];
    repeat rewrite (SourceSubstitution.subst_args_cancel_wk [x]); reflexivity.
Qed.

Theorem cylinder_arrow_witness_congruence_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ T) -> derivable Σ (j_tm Γ P (maps [W] X)) ->
  derivable Σ (j_tm Γ Q (maps [W] X)) -> derivable Σ (j_tm Γ arrow (cellT s W X P Q)) ->
  derivable Σ (j_tm Γ n T) ->
  derivable Σ (j_tm Γ low (arr_part L R0 X [] P Q arrow 1 n (var 0) (var 0))) ->
  derivable Σ (j_tm Γ high (arr_part L R0 X [] P Q arrow 2 n (var 0) (var 0))) ->
  derivable Σ (j_tm Γ a A) -> derivable Σ (j_tm Γ b A) -> derivable Σ (j_tm Γ e (eqT A a b)) ->
  derivable Σ (j_tm Γ cylinder_arrow_witness_congruence (eqT B (through a) (through b))).
Proof.
  intros registry Tt Pt Qt arrow_t nt lt ht atype bt et.
  assert (gap : side_holds (s_gap Eq (gap_at s) A)).
  { unfold A, L, R0. destruct s; split; solve [discriminate|reflexivity]. }
  assert (shape : eqT A a b = cell Eq (gap_at s) A a b).
  { unfold A, L, R0. destruct s; reflexivity. }
  assert (first : derivable Σ (j_tm Γ (through a) B)).
  { unfold through, B, C, T, A, L, R0 in *.
    destruct s; exact (cylinder_to_center_typed _ _ _ _ _ _ _ _ _ _ _ _ registry Tt Pt Qt arrow_t nt lt ht atype). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry atype)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as Bt.
  assert (frame : derivable Σ (j_ctx (A :: Γ))) by now apply reflexivity_context_extend.
  pose proof (fun x C typed => weaken_typed_term_aligned Σ Γ [A] x C registry frame typed) as weak.
  pose proof (variable_derivable Σ (A :: Γ) 0 A frame eq_refl) as var_t.
  assert (body : derivable Σ (j_tm (A :: Γ) F (wk_ty 1 B))).
  { pose proof (weak _ _ Pt) as wPt. pose proof (weak _ _ Qt) as wQt.
    pose proof (weak _ _ arrow_t) as w_arrow. pose proof (weak _ _ nt) as wnt.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry wnt)) as wT.
    pose proof (weak _ _ lt) as wlt. pose proof (weak _ _ ht) as wht.
    unfold wk_ty in wlt,wht,var_t. rewrite !ren_ty_as_sub in wlt,wht,var_t.
    unfold A in var_t. rewrite !arr_part_substitution in wlt,wht,var_t.
    repeat rewrite <- SourceSubstitution.wk_as_sub in wlt,wht,var_t.
    unfold F, A, B, C, T, L, R0 in *.
    destruct s.
    all: cbn [length cylinder_left_inputs cylinder_right_inputs sub_args List.map sub_arrow_faces] in wlt, wht, var_t.
    all: repeat rewrite <- SourceSubstitution.wk_as_sub in wlt, wht, var_t.
    all: rewrite <- ?(SourceSubstitution.wk_as_sub 1 high) in var_t.
    - exact (cylinder_to_center_typed Σ (arr_part [W] [] X [] P Q arrow 3 n low high :: Γ) [wk 1 W] [] (wk 1 X)
        (wk 1 P) (wk 1 Q) (wk 1 arrow) (wk 1 n) (wk 1 low) (wk 1 high) (var 0) registry
        wT wPt wQt w_arrow wnt wlt wht var_t).
    - exact (cylinder_to_center_typed Σ (arr_part [] [W] X [] P Q arrow 3 n low high :: Γ) [] [wk 1 W] (wk 1 X)
        (wk 1 P) (wk 1 Q) (wk 1 arrow) (wk 1 n) (wk 1 low) (wk 1 high) (var 0) registry
        wT wPt wQt w_arrow wnt wlt wht var_t). }
  assert (idt : derivable Σ (j_tm Γ id (eqT B (F[! [a]]) (F[! [a]])))).
  { rewrite function_at. unfold id.
    assert (shape_B : eqT B (through a) (through a) = cell Eq 2 B (through a) (through a)).
    { unfold B, T. destruct s; reflexivity. }
    replace (reflT B (through a)) with (refl_at 2 B (through a)) by (unfold B,T; destruct s; reflexivity).
    rewrite shape_B. apply (refl_at_typed Σ Γ 2 B (through a) (through a)).
    rewrite <- shape_B. exact (equality_type_formation_at_last_gap _ _ _ _ _ Bt first first). }
  assert (valid : side_holds (s_cells (wk_ty 1 (FixedTypePathCongruence.family B F a))))
    by (unfold FixedTypePathCongruence.family; discriminate).
  rewrite shape in et.
  pose proof (fixed_type_path_congruence_typed (gap_at s) A B F a Σ Γ b e id
    registry At Bt gap atype bt et body idt valid) as result.
  unfold FixedTypePathCongruence.image in result. now rewrite !function_at in result.
Qed.
End Comparison.
