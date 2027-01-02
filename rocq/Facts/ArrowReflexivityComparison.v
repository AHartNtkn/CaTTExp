(* A reflexive equality represents the native directed identity. *)
From Stdlib Require Import List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionIdentity ContractionReflexivity
  ContractionReflexivityTyping DirectedIdentityTyping DirectedUniqueValueComparison
  ArrowTensorTemplateFree CompositeBoundaryTyping GenericTemplateInstantiation HigherArrowTyping NamedScope NamedTermSubstitution PartSourceArity PlacesAmbientSyntax
  ReflexivityDirected ReflexivityEquality ReflexivityTemplate RenamingInduction RenamingSyntax
  ResultTypeFormation SimultaneousWhiskLookup SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition reflexive_arrow_hom H :=
  sub_hom (fun i => var (shape_size H-i)) (generic 0 H).

Local Lemma reflexive_arrow_hom_type H :
  ty_of (reflexive_arrow_hom H) = wk_ty 1 (reflexivity_shape_type H).
Proof.
  unfold reflexive_arrow_hom,reflexivity_shape_type.
  rewrite ty_of_substitution, <- reflexivity_lower_ambient by apply ty_of_scope,generic_hom_scope.
  unfold lower_ty. rewrite ren_ty_as_sub. apply sub_ty_ext. intro i. f_equal. lia.
Qed.

Local Definition reflexive_arrow_type H :=
  let K := reflexive_arrow_hom H in let u := var 0 in
  cell Eq (gap_of H) (cell To (gap_of H) (ty_of K) u u)
    (arrow_of K u u (refl K u)) (idt K u).

Definition arrow_reflexivity_comparison H u :=
  coh (reflexivity_context H) (reflexive_arrow_type H) (u :: rev (shape_args H)).

Local Lemma reflexive_arrow_hom_instance Sigma Gamma H u :
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  sub_hom (at_ (u :: rev (shape_args H))) (reflexive_arrow_hom H) = H.
Proof.
  intro formed.
  set (K := sub_hom (at_ (u :: rev (shape_args H))) (reflexive_arrow_hom H)).
  assert (same : ty_of K = ty_of H).
  { unfold K. rewrite ty_of_substitution,reflexive_arrow_hom_type.
    change ((wk_ty (length [u]) (reflexivity_shape_type H))[^ [u] ++ rev (shape_args H)] = ty_of H).
    rewrite reflexivity_substitute_outer.
    exact (Logic.proj2 (reflexivity_shape_arguments Sigma Gamma H formed)). }
  rewrite <- (template_view_hom K).
  change (gap_of K) with (gap_of H). now rewrite same, template_view_hom.
Qed.

Local Lemma reflexive_arrow_template_typed Sigma Gamma W C g fs :
  let H := Hom (Some ([W],C)) g fs in
  definitions_ok Sigma -> all_to (ty_of H) -> g <= 1 ->
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_ty (reflexivity_context H) (reflexive_arrow_type H)) /\
  coherent (reflexivity_context H) (reflexive_arrow_type H).
Proof.
  intros H checked directed gap formed.
  set (F := reflexivity_context H).
  set (A := wk_ty 1 (reflexivity_shape_type H)).
  set (K := reflexive_arrow_hom H).
  assert (K_type : ty_of K = A) by apply reflexive_arrow_hom_type.
  assert (K_gap : gap_of K = g) by reflexivity.
  assert (K_base : base_of K = Some ([var (2+2*length fs)],var (1+2*length fs))).
  { pose proof (DirectedIdentityTyping.unary_shape_base W C g fs) as [maps base].
    fold H in maps,base.
    pose proof (f_equal base_of (template_view_hom K)) as recover.
    change (base_of (view (ty_of K)) = base_of K) in recover.
    rewrite <- recover,K_type. unfold A,wk_ty. rewrite ren_ty_as_sub,map_type_base by now apply of_maps_substitution.
    now rewrite base_type_substitution,base by exact maps. }
  assert (K_directed : all_to (ty_of K)).
  { unfold K,reflexive_arrow_hom.
    rewrite ty_of_substitution, CompositeBoundaryTyping.composite_all_to_substitution.
    assert (generic_type : all_to (ty_of (generic 0 H))).
    { rewrite <- (reflexive_arrow_hom_instance Sigma Gamma H (var 0) formed) in directed.
      unfold reflexive_arrow_hom in directed. now rewrite !ty_of_substitution,
        !CompositeBoundaryTyping.composite_all_to_substitution in directed. }
    exact generic_type. }
  pose proof (reflexivity_shape_formed Sigma Gamma H formed) as [ctx weaken].
  pose proof (weaken [] ctx) as B_t.
  change (derivable Sigma (j_ty (reflexivity_shape_context H)
    (ren_ty (fun i => i) (reflexivity_shape_type H)))) in B_t.
  rewrite ren_ty_id in B_t.
  pose proof (reflexivity_context_extend _ _ _ B_t) as frame. fold F in frame.
  pose proof (variable_derivable Sigma F 0 (reflexivity_shape_type H) frame eq_refl) as ut.
  change (derivable Sigma (j_tm F (var 0) A)) in ut.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as A_t.
  assert (valid_gap : side_holds (s_gap To g A)).
  { unfold A. apply rename_gap, (reflexivity_shape_gap H).
    unfold H. split.
    - intros _. assert (convert : forall T, all_to T -> Rules.directed T)
        by (induction T; cbn [all_to Rules.directed] in *; tauto).
      now apply convert.
    - unfold side_holds. destruct fs as [|x xs] using rev_ind.
      + exact gap.
      + destruct x as [[k l] r].
        pose proof (reflexivity_type_add_face (Hom (Some ([W],C)) g xs) k l r) as cell_shape.
        change (ty_of (Hom (Some ([W],C)) g (xs++[(k,l,r)])) =
          cell k g (ty_of (Hom (Some ([W],C)) g xs)) l r) in cell_shape.
        now rewrite cell_shape. }
  assert (idt_t : derivable Sigma (j_tm F (idt K (var 0)) (cell To g A (var 0) (var 0)))).
  { destruct K as [base gap' faces]. cbn [base_of gap_of] in K_base,K_gap. subst base gap'.
    rewrite <- K_type in ut |- *.
    apply unary_directed_identity_typed; try assumption.
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked ut)). }
  assert (nonstar : A <> star).
  { intro zero. pose proof (f_equal base_of (template_view_hom K)) as profile.
    change (base_of (view (ty_of K)) = base_of K) in profile.
    rewrite K_type,zero,K_base in profile. discriminate. }
  assert (refl_t : derivable Sigma (j_tm F (refl K (var 0)) (eq_ K (var 0) (var 0)))).
  { apply reflexivity_typing_from_template; [now rewrite K_type|now rewrite K_type| |].
    - rewrite K_type,K_gap. destruct A; [contradiction| |]; cbn [side_holds] in *; intuition discriminate.
    - apply (reflexivity_shape_coherent K 0).
      apply reflexivity_shape_directed; [exact K_directed|].
      unfold inputs. now rewrite K_base,K_gap. }
  assert (arrow_t : derivable Sigma (j_tm F (arrow_of K (var 0) (var 0) (refl K (var 0)))
    (cell To g A (var 0) (var 0)))).
  { rewrite <- K_type, <- K_gap.
    apply HigherArrowTyping.higher_arrow_typed_from_template; try assumption.
    - rewrite K_base. discriminate.
    - now rewrite K_type,K_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked refl_t)). }
  pose proof (reflexivity_shape_free H) as [free_D free_A].
  assert (Af : operation_free_ty A) by exact (free_A 1).
  assert (K_args : Forall operation_free (rev (shape_args K))).
  { apply Forall_rev, ArrowTensorTemplateFree.free_tensor_shape_args. now rewrite K_type. }
  assert (idf : operation_free (idt K (var 0))).
  { rewrite DirectedIdentityTyping.directed_identity_template.
    destruct (ReflexivityDirected.reflexivity_shape_free K) as [free_K typ].
    apply free_coh.
    - pose proof (typ 0) as base_free. unfold wk_ty in base_free. rewrite ren_ty_id in base_free.
      now constructor.
    - constructor; [apply (typ 1)|constructor|constructor].
    - constructor; [constructor|exact K_args]. }
  assert (rf : operation_free (refl K (var 0))).
  { rewrite reflexivity_template.
    destruct (ReflexivityDirected.reflexivity_template_operation_free K) as [ctx' ret].
    apply free_coh; [exact ctx'|exact ret|now constructor; [constructor|]]. }
  assert (arrowf : operation_free (arrow_of K (var 0) (var 0) (refl K (var 0)))).
  { rewrite HigherArrowTyping.higher_arrow_template by (rewrite K_base; discriminate).
    apply free_coh.
    - exact (Logic.proj1 (ReflexivityDirected.reflexivity_template_operation_free (with_face K Eq (var 0) (var 0)))).
    - unfold HigherArrowTyping.higher_arrow_result. constructor; [|constructor|constructor].
      exact (Logic.proj2 (ReflexivityDirected.reflexivity_shape_free K) 3).
    - constructor; [exact rf|]. constructor; [constructor|]. constructor; [constructor|exact K_args]. }
  assert (free_F : Forall operation_free_ty F)
    by exact (Logic.proj1 (ReflexivityDirected.reflexivity_template_operation_free H)).
  set (names := seq 0 (length F)).
  set (st := State var names).
  destruct (reflexivity_directed_tail H [] var directed gap ltac:(reflexivity))
    as [no_eq [pasted [z value]]].
  change (pasting (now F st) names) in pasted.
  change (value_of (now F st) names (var 0) z) in value.
  change (forall i, In i names -> ~ is_eq (now F st i)) in no_eq.
  assert (contract : ct F st) by (split; [now split; [constructor|]|exact pasted]).
  assert (past : pasting (tyat F) names).
  { eapply ContractionIdentity.pasting_lookup; [|exact pasted]. intro i. apply ContractionIdentity.initial_lookup. }
  assert (at0 : tyat F 0 = A) by reflexivity.
  assert (cert : SC (tyat F) names (cell To g A (var 0) (var 0))).
  { exists []. eapply HigherArrowTyping.directed_identity_cell with (z := z).
    - unfold names. apply seq_NoDup.
    - exact past.
    - exact at0.
    - exact nonstar.
    - eapply value_equal_lookup; [|exact value]. intro i. apply ContractionIdentity.initial_lookup. }
  unfold reflexive_arrow_type. cbv zeta. fold K.
  rewrite K_type.
  split.
  - apply reflexivity_cell_formation.
    + exact (Logic.proj2 (term_presupposition _ _ _ _ checked idt_t)).
    + exact arrow_t.
    + exact idt_t.
    + split; [discriminate|reflexivity].
  - exact (directed_unique_value_comparison Sigma F g g A (var 0) (var 0)
      (arrow_of K (var 0) (var 0) (refl K (var 0))) (idt K (var 0))
      checked contract past free_F ltac:(now constructor; [exact Af|constructor|constructor])
      arrowf idf arrow_t idt_t cert).
Qed.

Lemma arrow_reflexivity_comparison_typed Sigma Gamma W C g fs u :
  let H := Hom (Some ([W],C)) g fs in
  definitions_ok Sigma -> all_to (ty_of H) -> g <= 1 ->
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma u (ty_of H)) ->
  derivable Sigma (j_tm Gamma (arrow_reflexivity_comparison H u)
    (cell Eq g (cell To g (ty_of H) u u) (arrow_of H u u (refl H u)) (idt H u))).
Proof.
  intros H checked directed gap formed typed.
  destruct (reflexive_arrow_template_typed Sigma Gamma W C g fs checked directed gap formed) as [result coherent].
  set (a := u :: rev (shape_args H)).
  assert (type_instance : (reflexive_arrow_type H)[^a] =
    cell Eq g (cell To g (ty_of H) u u) (arrow_of H u u (refl H u)) (idt H u)).
  { assert (refl_subst : forall rho K b, sub rho (refl K b) = refl (sub_hom rho K) (sub rho b)).
    { intros rho K b. unfold refl,over_generic.
      now rewrite generic_substitution,generic_ctx_substitution,shape_size_substitution,
        shape_args_substitution,subst_gencoh,subst_args_app. }
    unfold reflexive_arrow_type. cbv zeta.
    change (cell Eq (gap_of H) (cell To (gap_of H) ((ty_of (reflexive_arrow_hom H))[^a]) u u)
      (sub (at_ a) (arrow_of (reflexive_arrow_hom H) (var 0) (var 0)
        (refl (reflexive_arrow_hom H) (var 0))))
      (sub (at_ a) (idt (reflexive_arrow_hom H) (var 0))) =
      cell Eq g (cell To g (ty_of H) u u) (arrow_of H u u (refl H u)) (idt H u)).
    rewrite subst_arrow_of,subst_idt,refl_subst, <- ty_of_substitution.
    unfold a. rewrite (reflexive_arrow_hom_instance Sigma Gamma H u formed).
    reflexivity. }
  rewrite <- type_instance. unfold arrow_reflexivity_comparison. fold a.
  apply reflexivity_apply_coherence; try assumption.
  destruct (reflexivity_shape_arguments Sigma Gamma H formed) as [args shape].
  unfold a,reflexivity_context. apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ result).
  - apply arguments_ext_iff. split; [exact args|].
    change (derivable Sigma (j_tm Gamma u ((reflexivity_shape_type H)[^ rev (shape_args H)]))).
    rewrite shape. exact typed.
Qed.
