(* Read back literal signature fields from formed declaration types. *)
From CaTTExp.Kernel Require Import Syntax Judgments Displays.
From CaTTExp.Facts Require Import DisplayBoundaries DisplayValueFields DisplayWeakening SignatureProjectionTyping SignatureScope
  ConeSubstitution Presupposition TypedRenaming WeakeningReflection SourceSubstitution Substitution
  ReflexivityEquality SignaturePrefixes ArrowMoveScope RuleWidths StructureSourceSubstitution
  ContractionNameSupport ContractionTypedSupport PlacesAmbientSyntax TypingScope RenamingSound SupportedSubstitution
  SupportedSignatureContractions SupportedSubstitutionRows SignatureContextSubstitution.

Local Lemma declaration_types_formed Σ Γ B count :
  derivable Σ (j_ctx (map B (rev (seq 0 count)) ++ Γ)) ->
  forall j, j < count ->
  derivable Σ (j_ty (map B (rev (seq 0 j)) ++ Γ) (B j)).
Proof.
  induction count as [|count IH]; intros formed j bound; [lia|].
  rewrite seq_S, rev_app_distr in formed.
  change (derivable Σ (j_ctx (B count :: map B (rev (seq 0 count)) ++ Γ))) in formed.
  destruct (Nat.eq_dec j count) as [->|different].
  - now apply TypedRenaming.context_head.
  - apply IH; [exact (context_suffix Σ [B count] _ formed)|lia].
Qed.

Lemma signature_part_formed Σ Γ es e j :
  j < entry_size e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_ty (map (part_ty es e) (rev (seq 0 j)) ++ sg_ctx es ++ Γ) (part_ty es e j)).
Proof.
  intros bound formed. eapply declaration_types_formed; [|exact bound].
  rewrite app_assoc. exact formed.
Qed.

Local Lemma signature_tail_formed Σ Γ es e :
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)).
Proof.
  intro formed. eapply (context_suffix Σ (map (part_ty es e) (rev (seq 0 (entry_size e))))).
  rewrite app_assoc. exact formed.
Qed.

Local Lemma over_display_formed Σ Γ m bz es w :
  entry_ok m [] [] bz es (over w) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es (over w) 0)) ->
  display_derivable Σ (show_tm (sg_ctx es ++ Γ) w).
Proof.
  intros placed formed. inversion placed; subst.
  cbn [part_ty declared] in formed.
  pose proof (projection_shift A r es0 ltac:(assumption)) as projected.
  destruct (proj_of (field A r :: es0) (target_of (wk_ty 1 A))) as [[p C]|]; [|contradiction].
  apply typed_comparison_endpoints in formed as [_ typed].
  exact (typed_display _ _ _ _ typed).
Qed.

Local Lemma unary_map_objects Σ Γ X Y :
  derivable Σ (j_ty Γ (maps [X] Y)) ->
  derivable Σ (j_tm Γ X star) /\ derivable Σ (j_tm Γ Y star).
Proof.
  intro formed.
  pose proof (displayed_map_objects_typed Σ Γ (maps [X] Y) I formed) as typed.
  exact (conj (Forall_inv (Forall_inv_tail typed)) (Forall_inv typed)).
Qed.

Local Lemma over_value_total_formed Σ Γ es w r :
  derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es (over_value w r) 0)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star).
Proof.
  cbn [part_ty]. destruct (declared es) as [[A records] o].
  rewrite wk_value_zero. intro formed.
  exact (Logic.proj1 (unary_map_objects _ _ _ _ formed)).
Qed.

Local Lemma over_value_first_total_formed Σ Γ es w r :
  derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es (over_value_first w r) 0)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star).
Proof. exact (over_value_total_formed Σ Γ es w r). Qed.

Local Lemma comparison_type_normalized A t u :
  ty_of (last_gap (view (eqT A t u))) = eqT A t u.
Proof.
  unfold eqT, eq_.
  set (H := last_gap (view A)).
  replace (cell Eq (gap_of H) (ty_of H) t u) with (ty_of (with_face H Eq t u))
    by (unfold ty_of, with_face; cbn [faces gap_of base_of]; now rewrite fold_left_app).
  pose proof (ReflexivityEquality.reflexivity_view_of (with_face H Eq t u)) as same.
  destruct (faces (view (ty_of (with_face H Eq t u)))) as [|f fs] eqn:shape.
  - apply (f_equal faces) in same.
    change (faces (view (ty_of (with_face H Eq t u))) = faces H ++ [(Eq,t,u)]) in same.
    rewrite shape in same. destruct (faces H); discriminate.
  - unfold last_gap. now rewrite shape, same.
Qed.

Local Lemma star_first_boundary_fields Σ Γ bs T :
  ty_of (last_gap (view T)) = T ->
  derivable Σ (j_ty Γ (fold_left (fun A ab => eqT A (fst ab) (snd ab)) bs T)) ->
  derivable Σ (j_ty Γ T) /\
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  revert T. induction bs as [|[a b] bs IH]; intros T normalized formed; [now split|].
  cbn [fold_left fst snd] in formed.
  destruct (IH _ (comparison_type_normalized T a b) formed) as [head rest].
  pose proof (cell_displays _ _ _ _ _ _ _ head) as fields.
  rewrite normalized in fields.
  constructor; [exact (Forall_inv fields)|].
  constructor; [exact (Forall_inv (Forall_inv_tail fields))|].
  constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail fields)))|exact rest].
Qed.

Local Lemma star_totals_formed Σ Γ F G :
  derivable Σ (j_ty Γ (let '(W, V) := star_ends F G in maps [val_total W] (val_total V))) ->
  derivable Σ (j_tm Γ (val_total F) star) /\ derivable Σ (j_tm Γ (val_total G) star).
Proof.
  unfold star_ends. destruct (star_sign F G); intros formed;
    destruct (unary_map_objects _ _ _ _ formed); now split.
Qed.

Local Lemma weaken_instantiated_boundary A t :
  (ren_ty (wk_in 1 1) A)[^ [wk 1 t]] = wk_ty 1 (A[^ [t]]).
Proof.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  rewrite (sub_ty_comp A _ _ (fun i => at_ [wk 1 t] (wk_in 1 1 i))) by reflexivity.
  rewrite (sub_ty_comp A _ _ (fun i => sub (fun j => var (1 + j)) (at_ [t] i))) by reflexivity.
  apply sub_ty_ext. intros [|i]; [apply wk_as_sub|].
  unfold wk_in. rewrite shift_lookup. destruct i; unfold at_; cbn [Nat.add nth length Nat.sub sub tr_tm]; now rewrite ?Nat.sub_0_r.
Qed.

Local Lemma weakened_comparison_type A :
  ty_of (last_gap (view (wk_ty 1 A))) = wk_ty 1 (ty_of (last_gap (view A))).
Proof.
  pose proof (subst_eqT (fun i => var (1 + i)) A (var 0) (var 0)) as comparison.
  unfold eqT, eq_ in comparison.
  cbn [sub_ty tr_ty] in comparison.
  unfold wk_ty. rewrite !ren_ty_as_sub.
  exact (f_equal (fun B => match B with cell _ _ T _ _ => T | _ => star end) (eq_sym comparison)).
Qed.

Local Lemma substitute_move_body A u p :
  (under1 A)[^ [p; u]] = A[^ [u]].
Proof.
  unfold under1. rewrite ren_ty_as_sub.
  rewrite (sub_ty_comp A _ _ (fun i => at_ [p; u] (match i with 0 => 1 | S n => n + 2 end)))
    by reflexivity.
  apply sub_ty_ext. intros [|i]; [reflexivity|].
  replace (i + 2) with (S (S i)) by lia. now replace (S (S i) - 2) with i by lia.
Qed.

Local Lemma over_comparison_right_formed Σ Γ (T S_ U V : ty) a b c d :
  definitions_ok Σ ->
  derivable Σ (j_ty (eqT T a b :: Γ)
    (eq_snd_over (Pair T S_ a c) (Pair U V b d))) ->
  display_derivable Σ (show_tm Γ d).
Proof.
  intros registry formed.
  unfold eq_snd_over, eq_snd in formed.
  cbn [wk_pair pT pS fst_ snd_] in formed.
  rewrite weaken_instantiated_boundary in formed.
  apply typed_comparison_endpoints in formed as [_ endpoint].
  rewrite weakened_comparison_type in endpoint.
  exists (ty_of (last_gap (view (V[^ [b]])))).
  eapply (strengthen_weakened_term Σ [eqT T a b]); eassumption.
Qed.

Local Lemma over_inverse_fields_formed Σ Γ es w c ins r :
  (length ins = 0 \/ length ins = 2) ->
  Forall (derivable Σ) (inverse_ok (sg_ctx es ++ Γ) es (over_cell w c ins r)) ->
  Forall (display_derivable Σ) (map (show_tm (sg_ctx es ++ Γ)) ins).
Proof.
  destruct ins as [|b [|a [|extra rest]]]; try (cbn [length]; lia).
  - constructor.
  - cbn [inverse_ok]. destruct (value_map es w c) as [[P Q] h].
    intros _ checked.
    constructor; [exact (typed_display _ _ _ _ (Forall_inv (Forall_inv_tail checked)))|].
    constructor; [exact (typed_display _ _ _ _ (Forall_inv checked))|constructor].
Qed.

(* Remove one ambient declaration while retaining the dependent declarations
   of F. The supported substitution does not need an image for the omitted name. *)
Local Lemma strengthen_type_in_frame Σ Γ B F C :
  definitions_ok Σ ->
  derivable Σ (j_ctx (sub_ctx (WeakeningReflection.drop_prefix 1) F ++ Γ)) ->
  List.incl (ambient_context_names (length (B :: Γ)) F) (seq 1 (length Γ)) ->
  derivable Σ (j_ty (F ++ B :: Γ) (ren_ty (wk_in (length F) 1) C)) ->
  derivable Σ (j_ty (sub_ctx (WeakeningReflection.drop_prefix 1) F ++ Γ) C).
Proof.
  intros registry target names typed.
  pose proof (type_context _ _ _ typed) as source.
  pose proof (context_suffix Σ F _ source) as base.
  pose proof (WeakeningReflection.suffix_substitution Σ [B] Γ registry base) as suffix.
  assert (frame :
    supported_substitution Σ (F ++ B :: Γ)
      (sub_ctx (WeakeningReflection.drop_prefix 1) F ++ Γ)
      (framed_support (length F) (seq 1 (length Γ)))
      (up_sub (length F) (WeakeningReflection.drop_prefix 1))).
  {
    eapply supported_substitution_prefix with (Γ := B :: Γ); try eassumption.
    intros Δ prefix t A. now apply weaken_typed_term_aligned.
  }
  pose proof (Logic.proj1 (supported_type_and_term_substitution Σ registry) _ _ typed) as image.
  specialize (image _ _ _ frame).
  assert (retract :
    sub_ty (up_sub (length F) (WeakeningReflection.drop_prefix 1)) (ren_ty (wk_in (length F) 1) C) = C).
  {
    rewrite ren_ty_as_sub. transitivity (sub_ty var C); [|now apply sub_ty_identity].
    apply sub_ty_comp. intro i. cbn [sub tr_tm]. unfold wk_in.
    destruct (Nat.lt_ge_cases i (length F)) as [before|after].
    - rewrite up_ren_below, up_sub_keeps by exact before. reflexivity.
    - replace i with (length F + (i - length F)) at 1 by lia.
      rewrite shift_lookup, up_sub_shift.
      unfold WeakeningReflection.drop_prefix, wk. cbn [ren tr_tm]. f_equal. lia.
  }
  rewrite retract in image. apply image. intros i occurs.
  apply framed_support_member.
  destruct (Nat.lt_ge_cases i (length F)) as [before|after]; [now left|].
  right. exists (i - length F). split; [lia|].
  apply in_seq. pose proof (ty_name_bound _ _ _ occurs) as bound.
  rewrite length_app in bound. cbn [length] in bound.
  assert (different : i <> length F).
  {
    intro same. subst i.
    assert (inside : length F < length (F ++ B :: Γ)).
    { rewrite length_app. cbn [length]. lia. }
    refine ((Logic.proj2 (ty_name_detection _ _ _ inside) _) occurs).
    rewrite ren_ty_as_sub. apply sub_ty_comp. intro j. cbn [sub tr_tm]. unfold omit_name.
    assert (different : (wk_in (length F) 1 j =? length F) = false).
    {
      apply Nat.eqb_neq. unfold wk_in.
      destruct (Nat.lt_ge_cases j (length F)) as [under|over].
      - rewrite up_ren_below by exact under. lia.
      - replace j with (length F + (j - length F)) by lia.
        rewrite shift_lookup. lia.
    }
    now rewrite different.
  }
  lia.
Qed.

Local Lemma strengthen_under_one_binder Σ Γ A B C :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_ty (wk_ty 1 A :: B :: Γ) (ren_ty (wk_in 1 1) C)) ->
  derivable Σ (j_ty (A :: Γ) C).
Proof.
  intros registry domain typed.
  assert (frame : sub_ctx (WeakeningReflection.drop_prefix 1) [wk_ty 1 A] = [A]).
  {
    cbn [sub_ctx length].
    rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)).
    now rewrite WeakeningReflection.prefix_retraction_type.
  }
  change (derivable Σ (j_ty ([A] ++ Γ) C)). rewrite <- frame.
  eapply (strengthen_type_in_frame Σ Γ B [wk_ty 1 A]); [exact registry| | |exact typed].
  - rewrite frame. eapply derive; [apply r_ext|now repeat constructor].
  - cbn [ambient_context_names length]. rewrite app_nil_r.
    intros i found. apply ambient_type_name_membership in found.
    exact (WeakeningReflection.weakened_name_in_suffix 1 _ _ _
      (Logic.proj2 (checked_type_scope _ registry _ _ domain)) found).
Qed.

Local Lemma strengthen_type_head Σ Γ B C :
  definitions_ok Σ ->
  derivable Σ (j_ty (B :: Γ) (wk_ty 1 C)) ->
  derivable Σ (j_ty Γ C).
Proof.
  intros registry typed.
  assert (same : ren_ty (wk_in 0 1) C = wk_ty 1 C).
  { apply ren_ty_ext. intro i. exact (shift_lookup 0 (Nat.add 1) i). }
  pose proof (type_context _ _ _ typed) as source.
  apply (strengthen_type_in_frame Σ Γ B [] C); [exact registry| | |].
  - exact (context_suffix Σ [B] _ source).
  - intros i [].
  - exact (eq_ind_r (fun A => derivable Σ (j_ty (B :: Γ) A)) typed same).
Qed.

Local Lemma over_comparison_left_formed Σ Γ (T S_ U V : ty) a b c d :
  definitions_ok Σ -> derivable Σ (j_ty Γ T) ->
  derivable Σ (j_ty (eqT T a b :: Γ)
    (eq_snd_over (Pair T S_ a c) (Pair U V b d))) ->
  derivable Σ (j_ty (T :: Γ) S_) /\ display_derivable Σ (show_tm Γ c).
Proof.
  intros registry base formed.
  unfold eq_snd_over, eq_snd in formed. cbn [wk_pair pT pS fst_ snd_] in formed.
  apply typed_comparison_endpoints in formed as [left _].
  unfold moved, path_from in left.
  apply term_derivation_iff in left as (ps & row & checked).
  cbn [rule_tm motive_tel contracts_to premises telescope condition point_] in row.
  injection row as <- _.
  pose proof (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail checked))) as moved_premises.
  pose proof (Forall_inv moved_premises) as motive.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail moved_premises))) as point.
  split.
  - eapply (strengthen_under_one_binder Σ Γ T (eqT T a b)); [exact registry|exact base|].
    assert (same : under1 (ren_ty (wk_in 1 1) S_) = wk_ty 1 (ren_ty (wk_in 1 1) S_)).
    {
      unfold under1, wk_ty. apply ren_ty_ext. intros [|i]; [reflexivity|]. lia.
    }
    rewrite same in motive. eapply (strengthen_type_head Σ); [exact registry|exact motive].
  - rewrite substitute_move_body, weaken_instantiated_boundary in point.
    exists (S_[^ [a]]).
    eapply (strengthen_weakened_term Σ [eqT T a b]); eassumption.
Qed.

(* A higher over-comparison contains the preceding comparison as the
   motive of its movement term. Reading back that motive recovers the lower
   level and the two coherences before continuing down the boundary. *)
Local Lemma star_boundary_readback Σ Γ bs T S_ :
  definitions_ok Σ ->
  ty_of (last_gap (view T)) = T ->
  Nat.Even (length bs) ->
  derivable Σ (j_ty Γ (fst (star_boundary_types T S_ bs))) ->
  derivable Σ (j_ty (fst (star_boundary_types T S_ bs) :: Γ) (snd (star_boundary_types T S_ bs))) ->
  derivable Σ (j_ty Γ T) /\ derivable Σ (j_ty (T :: Γ) S_) /\
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  revert bs T S_. fix IH 1. intros [|[a c] [|[b d] bs]] T S_ registry normalized even first second.
  - cbn [star_boundary_types] in first, second. now repeat split.
  - destruct even as [k same]. cbn [length] in same. lia.
  - assert (tail_even : Nat.Even (length bs)).
    {
      destruct even as [k same]. cbn [length] in same.
      exists (k - 1). lia.
    }
    cbn [star_boundary_types] in first, second.
    destruct (IH bs _ _ registry (comparison_type_normalized T a b) tail_even first second)
      as (first_layer & second_layer & tail).
    cbn [eq_fst pT fst_] in first_layer, second_layer.
    pose proof (cell_displays _ _ _ _ _ _ _ first_layer) as fields.
    rewrite normalized in fields.
    pose proof (Forall_inv fields) as base.
    destruct (over_comparison_left_formed _ _ _ _ _ _ _ _ _ _ registry base second_layer)
      as [base_comparison c_typed].
    pose proof (over_comparison_right_formed _ _ _ _ _ _ _ _ _ _ registry second_layer) as d_typed.
    split; [exact base|]. split; [exact base_comparison|].
    constructor; [exact (Forall_inv (Forall_inv_tail fields))|].
    constructor; [exact c_typed|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail fields)))|].
    now constructor.
Qed.

Local Lemma both_values_formed Σ Γ F G :
  definitions_ok Σ -> value_shape F -> value_shape G ->
  derivable Σ (j_tm Γ (val_total F) star) ->
  derivable Σ (j_tm Γ (val_total G) star) ->
  Forall (derivable Σ) (families_ok Γ (value_families F ++ value_families G)) ->
  Forall (display_derivable Σ) (value_displays Γ F) /\
  Forall (display_derivable Σ) (value_displays Γ G).
Proof.
  intros registry shapeF shapeG typedF typedG families.
  unfold families_ok in families. rewrite flat_map_app in families.
  apply Forall_app in families as [partsF partsG].
  split; eapply value_displays_formed; eassumption.
Qed.

Local Lemma formed_star_first_fields Σ Γ F G bs :
  derivable Σ (j_ty Γ (star_first_type F G bs)) ->
  derivable Σ (j_tm Γ (val_total F) star) /\
  derivable Σ (j_tm Γ (val_total G) star) /\
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  unfold star_first_type. destruct (star_ends F G) as [W V] eqn:ends. intro formed.
  destruct (star_first_boundary_fields _ _ _ _ eq_refl formed) as [totals fields].
  assert (ordered :
    derivable Σ (j_ty Γ (let '(W,V) := star_ends F G in maps [val_total W] (val_total V)))) by now rewrite ends.
  destruct (star_totals_formed _ _ _ _ ordered). now repeat split.
Qed.

Local Lemma star_cell_boundary_fields_formed Σ Γ F G bs :
  definitions_ok Σ -> Nat.Even (length bs) ->
  derivable Σ (j_ty Γ (fst (star_types F G bs))) ->
  derivable Σ (j_ty (fst (star_types F G bs) :: Γ) (snd (star_types F G bs))) ->
  Forall (display_derivable Σ) (map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs)).
Proof.
  unfold star_types. destruct (star_ends F G).
  intros registry even first second.
  exact (Logic.proj2 (Logic.proj2 (star_boundary_readback _ _ _ _ _ registry eq_refl even first second))).
Qed.

Local Lemma positive_entry_width e : 0 < entry_size e.
Proof. destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia. Qed.

Local Lemma declaration_cut_bound es :
  es <> [] -> from_declaration es <= length (sg_ctx es).
Proof.
  destruct es as [|e es]; [contradiction|].
  intros _. rewrite sg_ctx_length. unfold from_declaration.
  pose proof (positive_entry_width e) as width.
  destruct e; cbn [declared snd total] in *; try lia.
  destruct es as [|e es]; [simpl; lia|].
  pose proof (positive_entry_width e) as older.
  destruct e; cbn [declared snd total] in *; lia.
Qed.

Local Lemma shorten_displayed_term Σ Γ es k t :
  definitions_ok Σ -> k <= length (sg_ctx es) -> over_ctx k t ->
  display_derivable Σ (show_tm (sg_ctx es ++ Γ) t) ->
  display_derivable Σ (show_tm (earlier_declarations Γ es k) (unwk k t)).
Proof.
  intros registry bound [u <-] typed. rewrite unwk_wk. unfold earlier_declarations.
  apply (strengthen_displayed_term Σ (firstn k (sg_ctx es)) _ _ registry).
  rewrite length_firstn, Nat.min_l by exact bound. rewrite app_assoc, firstn_skipn.
  exact typed.
Qed.

Local Lemma entry_term_displays_formed Σ Γ es ts :
  definitions_ok Σ -> es <> [] ->
  Forall (over_ctx (from_declaration es)) ts ->
  Forall (display_derivable Σ) (map (show_tm (sg_ctx es ++ Γ)) ts) ->
  Forall (display_derivable Σ) (entry_term_displays Γ es ts).
Proof.
  intros registry bound scoped checked. unfold entry_term_displays. rewrite Forall_map in checked |- *.
  apply Forall_forall. intros t present. apply shorten_displayed_term; [exact registry|now apply declaration_cut_bound| |].
  - exact (Logic.proj1 (Forall_forall _ _) scoped t present).
  - exact (Logic.proj1 (Forall_forall _ _) checked t present).
Qed.

Local Lemma unweaken_value k w :
  sub_value (fun i => var (i - k)) (wk_value k w) = w.
Proof.
  unfold wk_value. rewrite ren_value_as_sub.
  transitivity (sub_value var w).
  - apply StructureSourceSubstitution.sub_value_comp. intro i. cbn [sub tr_tm]. f_equal. lia.
  - destruct traverse_identity as (_ & _ & _ & _ & _ & value_identity & _).
    exact (value_identity w var (fun i => eq_refl)).
Qed.

Local Lemma entry_value_displays_formed Σ Γ es w :
  definitions_ok Σ -> es <> [] -> value_over_ctx (from_declaration es) w ->
  Forall (display_derivable Σ) (value_displays (sg_ctx es ++ Γ) w) ->
  Forall (display_derivable Σ) (entry_value_displays Γ es w).
Proof.
  intros registry nonempty [u <-] typed. unfold entry_value_displays. rewrite unweaken_value.
  set (k := from_declaration es).
  unfold earlier_declarations.
  apply (strengthen_displayed_value Σ (firstn k (sg_ctx es)) _ _ registry).
  rewrite length_firstn, Nat.min_l by now apply declaration_cut_bound.
  rewrite app_assoc, firstn_skipn. exact typed.
Qed.

Local Lemma recorded_source_displays_formed Σ Γ es X r :
  definitions_ok Σ -> recorded es X r ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) X star) ->
  Forall (display_derivable Σ) (recorded_source_displays Γ es X r).
Proof.
  intros registry cut typed.
  assert (scoped : over_ctx (recorded_source_width es r) X).
  { destruct r; [exact (Logic.proj2 cut)|]. unfold recorded_source_width. now rewrite firstn_all. }
  assert (bound : recorded_source_width es r <= length (sg_ctx es)).
  {
    unfold recorded_source_width. rewrite sg_ctx_length.
    rewrite <- (firstn_skipn (match r with None => length es | Some k => length es - k end) es) at 2.
    rewrite total_entry_size_app. lia.
  }
  unfold recorded_source_displays. destruct (recorded_source_width es r); [constructor|].
  constructor; [|constructor]. apply shorten_displayed_term; try assumption.
  exact (typed_display _ _ _ _ typed).
Qed.

Local Lemma recorded_fields_formed Σ Γ es Xs rs :
  definitions_ok Σ -> Forall2 (recorded es) Xs rs ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star)) Xs ->
  Forall (display_derivable Σ)
    (flat_map (fun field => recorded_source_displays Γ es (fst field) (snd field)) (combine Xs rs)).
Proof.
  intros registry records. induction records; intros typed; [constructor|].
  cbn [combine flat_map fst snd]. apply Forall_app. split.
  - exact (recorded_source_displays_formed _ _ _ _ _ registry H (Forall_inv typed)).
  - apply IHrecords. exact (Forall_inv_tail typed).
Qed.

Local Lemma displayed_type_inputs Σ Γ A :
  derivable Σ (j_ty Γ A) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (inputs (view A)).
Proof.
  induction A as [|Xs Z|k g A IH t u]; intros typed; [constructor| |].
  - exact (Forall_inv_tail (displayed_map_objects_typed Σ Γ (maps Xs Z) I typed)).
  - apply IH. inversion typed as [J ps row derived]; subst. inversion row; subst.
    exact (Forall_inv derived).
Qed.

Local Lemma recorded_cell_sources_formed Σ Γ es r w :
  definitions_ok Σ ->
  Forall (fun X => recorded es X r) (inputs (view (pT (cell_transport es)))) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) (eqT (pT (cell_transport es)) (fst_ (cell_transport es)) w)) ->
  Forall (display_derivable Σ) (recorded_cell_source_displays Γ es r).
Proof.
  intros registry records typed. unfold recorded_cell_source_displays. apply Forall_flat_map.
  pose proof (Forall_inv (cell_displays _ _ _ _ _ _ _ typed)) as base.
  cbn [display_derivable] in base.
  pose proof (displayed_type_inputs _ _ _ base) as inputs_typed.
  unfold inputs in inputs_typed. rewrite view_ty_of_base in inputs_typed.
  unfold last_gap in inputs_typed.
  destruct (faces (view (pT (cell_transport es)))) in inputs_typed;
    unfold inputs; cbn [length set_gap base_of] in inputs_typed.
  all: apply Forall_forall; intros X present;
    eapply recorded_source_displays_formed; [exact registry| |].
  all: first [exact (Logic.proj1 (Forall_forall _ _) records X present)|
    exact (Logic.proj1 (Forall_forall _ _) inputs_typed X present)].
Qed.

Lemma signature_entry_displays_formed Σ Γ m bz es e :
  definitions_ok Σ ->
  entry_ok m [] [] bz es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  Forall (derivable Σ) (families_ok (sg_ctx es ++ Γ) (entry_families e)) ->
  Forall (derivable Σ) (inverse_ok (sg_ctx es ++ Γ) es e) ->
  Forall (display_derivable Σ) (signature_entry_displays Γ es e).
Proof.
  intros registry placed formed families inverses.
  assert (first : derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es e 0))).
  {
    apply (signature_part_formed Σ Γ es e 0); [|exact formed].
    destruct e; try (destruct k, bs); cbn [entry_size]; unfold fib_size; lia.
  }
  destruct e as [|B|v o|A R|w|w r|w c ins r|k F G r bs|w r|w r|F G r bs];
    cbn [signature_entry_displays entry_families] in *; try solve [constructor].
  - constructor; [|constructor].
    exact (typed_display _ _ _ _ (Logic.proj2 (unary_map_objects _ _ _ _ first))).
  - constructor; [exact first|constructor].
  - constructor; [exact (over_display_formed _ _ _ _ _ _ placed first)|constructor].
  - inversion placed; subst. eapply value_displays_formed; try eassumption.
    + eapply star_term_value_shape; eassumption.
    + eapply over_value_total_formed; exact first.
  - pose proof (signature_part_formed Σ Γ es (over_cell w c ins r) 1 ltac:(cbn [entry_size]; lia) formed) as second.
    cbn [seq rev map app] in second.
    destruct (cell_transport es) as [T S_ point coherence] eqn:transport_data.
    cbn [part_ty cell_over] in first, second. rewrite transport_data in first, second.
    cbn [eq_fst pT fst_] in first.
    apply typed_comparison_endpoints in first as [_ w_typed].
    constructor; [exact (typed_display _ _ _ _ w_typed)|].
    constructor.
    + exact (over_comparison_right_formed Σ (sg_ctx es ++ Γ) T S_ T S_ point w coherence c registry second).
    + apply over_inverse_fields_formed with (w := w) (c := c) (r := r); [|exact inverses].
      inversion placed; subst. destruct k, A; auto.
  - pose proof (signature_part_formed Σ Γ es (star_cell k F G r bs) 1
      ltac:(destruct k, bs; cbn [entry_size]; lia) formed) as second.
    assert (even : Nat.Even (length bs)).
    {
      destruct bs; [exists 0; reflexivity|].
      inversion placed; subst.
      match goal with consistent : _ -> k = Eq /\ Nat.Even _ |- _ =>
        exact (Logic.proj2 (consistent ltac:(discriminate)))
      end.
    }
    cbn [seq rev map app] in second.
    assert (types :
      derivable Σ (j_ty (sg_ctx es ++ Γ) (fst (star_types F G bs))) /\
      derivable Σ (j_ty (fst (star_types F G bs) :: sg_ctx es ++ Γ) (snd (star_types F G bs)))).
    { cbn [part_ty] in first, second. now destruct (star_types F G bs), (star_ends F G). }
    destruct types as [before after].
    pose proof (star_cell_boundary_fields_formed _ _ _ _ _ registry even before after) as fields.
    rewrite <- SignaturePrefixes.star_first_type_correct in before.
    destruct (formed_star_first_fields _ _ _ _ _ before) as [typedF [typedG _]].
    inversion placed; subst.
    assert (shapeF : value_shape F) by (eapply star_term_value_shape; eassumption).
    assert (shapeG : value_shape G) by (eapply star_term_value_shape; eassumption).
    destruct (both_values_formed _ _ F G registry shapeF shapeG typedF typedG families) as [shownF shownG].
    apply Forall_app. split; [exact shownF|now apply Forall_app].
  - inversion placed; subst. eapply value_displays_formed; try eassumption.
    + eapply star_term_value_shape; eassumption.
    + eapply over_value_first_total_formed; exact first.
  - cbn [part_ty] in first. apply typed_comparison_endpoints in first as [_ typed].
    constructor; [exact (typed_display _ _ _ _ typed)|constructor].
  - cbn [part_ty] in first.
    destruct (formed_star_first_fields _ _ _ _ _ first) as [typedF [typedG fields]].
    inversion placed; subst.
    assert (shapeF : value_shape F) by (eapply star_term_value_shape; eassumption).
    assert (shapeG : value_shape G) by (eapply star_term_value_shape; eassumption).
    destruct (both_values_formed _ _ F G registry shapeF shapeG typedF typedG families) as [shownF shownG].
    apply Forall_app. split; [exact shownF|now apply Forall_app].
Qed.

Local Lemma entry_declaration_earlier m bz es e :
  entry_ok m [] [] bz es e ->
  (match e with
   | over _ | over_value _ _ | over_value_first _ _ | over_cell _ _ _ _ | over_cell_first _ _ => True
   | _ => False
   end) ->
  es <> [].
Proof.
  intros placed used same. subst es.
  inversion placed; subst; cbn [declared fst] in *; try contradiction;
    match goal with
    | incompatible : star = _ |- _ => discriminate incompatible
    | incompatible : star = _ /\ _ |- _ => destruct incompatible as [impossible _]; discriminate impossible
    end.
Qed.

Local Lemma earlier_entry_displays_formed Σ Γ m bz es e :
  definitions_ok Σ ->
  entry_ok m [] [] bz es e ->
  derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ)) ->
  Forall (display_derivable Σ) (signature_entry_displays Γ es e) ->
  Forall (display_derivable Σ) (earlier_entry_displays Γ es e).
Proof.
  intros registry placed formed raw.
  pose proof (signature_part_formed Σ Γ es e 0 (positive_entry_width e) formed) as first.
  change (derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es e 0))) in first.
  destruct e as [|B|v o|A R|w|w r|w c ins r|k F G r bs|w r|w r|F G r bs];
    cbn [earlier_entry_displays] in *; try solve [constructor].
  - inversion placed; subst.
    eapply recorded_fields_formed; [exact registry|eassumption|].
    pose proof (displayed_map_objects_typed _ _ A ltac:(assumption) first) as typed.
    exact (Forall_inv_tail typed).
  - eapply entry_term_displays_formed; [exact registry|exact (entry_declaration_earlier _ _ _ _ placed I)| |exact raw].
    inversion placed; subst. now constructor.
  - assert (total : derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star)).
    { exact (over_value_total_formed _ _ _ _ _ first). }
    apply Forall_app. split.
    + eapply entry_value_displays_formed; [exact registry|exact (entry_declaration_earlier _ _ _ _ placed I)| |exact raw].
      now inversion placed.
    + eapply recorded_source_displays_formed; [exact registry| |exact total].
      now inversion placed.
  - apply Forall_app. split.
    + eapply entry_term_displays_formed; [exact registry|exact (entry_declaration_earlier _ _ _ _ placed I)| |exact raw].
      now inversion placed.
    + eapply recorded_cell_sources_formed; [exact registry| |exact first].
      now inversion placed.
  - change (derivable Σ (j_ty (sg_ctx es ++ Γ) (part_ty es (star_cell k F G r bs) 0))) in first.
    rewrite <- first_part_type in first.
    cbn [first_part part_ty] in first.
    destruct (formed_star_first_fields _ _ _ _ _ first) as [typedF [typedG _]].
    eapply recorded_source_displays_formed; [exact registry|now inversion placed|].
    unfold star_ends. destruct (star_sign F G); assumption.
  - assert (total : derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star)).
    { exact (over_value_first_total_formed _ _ _ _ _ first). }
    apply Forall_app. split.
    + eapply entry_value_displays_formed; [exact registry|exact (entry_declaration_earlier _ _ _ _ placed I)| |exact raw].
      now inversion placed.
    + eapply recorded_source_displays_formed; [exact registry| |exact total].
      now inversion placed.
  - apply Forall_app. split.
    + eapply entry_term_displays_formed; [exact registry|exact (entry_declaration_earlier _ _ _ _ placed I)| |exact raw].
      inversion placed; subst. now constructor.
    + eapply recorded_cell_sources_formed; [exact registry| |exact first].
      now inversion placed.
  - cbn [part_ty] in first.
    destruct (formed_star_first_fields _ _ _ _ _ first) as [typedF [typedG _]].
    eapply recorded_source_displays_formed; [exact registry|now inversion placed|].
    unfold star_ends. destruct (star_sign F G); assumption.
Qed.

Theorem signature_displays_formed Σ Γ m bz es :
  definitions_ok Σ ->
  all_entries m [] [] bz es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  Forall (derivable Σ) (entry_premises Γ es) ->
  Forall (display_derivable Σ) (signature_displays Γ es).
Proof.
  intros registry. induction es as [|e es IH]; intros placement formed premises; [constructor|].
  inversion placement as [|? ? ? ? ? ? earlier placed]; subst.
  cbn [signature_displays]. apply Forall_app. cbn [entry_premises] in premises.
  apply Forall_app in premises as [families premises].
  apply Forall_app in premises as [inverses premises].
  pose proof (signature_entry_displays_formed _ _ _ _ _ _ registry placed formed families inverses) as raw.
  split; [exact raw|]. apply Forall_app. split.
  - exact (earlier_entry_displays_formed _ _ _ _ _ _ registry placed formed raw).
  - apply IH; [exact earlier| |exact premises]. exact (signature_tail_formed _ _ _ _ formed).
Qed.

Corollary signature_literal_children_formed Σ Γ P partial :
  definitions_ok Σ ->
  display_derivable Σ (show_sg Γ P partial) ->
  Forall (display_derivable Σ) (signature_displays Γ (entries P)).
Proof.
  intros registry [shape premises]. destruct P as [d es].
  assert (placement : exists m bz, all_entries m [] [] bz es).
  {
    destruct partial; cbn [side_holds] in shape.
    - destruct (any_signature_entries _ shape) as [bz placed]. now exists AnySignature, bz.
    - destruct (first_or_last_entries _ shape) as [bz placed].
      exists (mode_of (Sg d es)), bz. exact placed.
  }
  destruct placement as (m & bz & placed).
  exact (signature_displays_formed Σ Γ m bz es registry placed (Forall_inv premises) (Forall_inv_tail premises)).
Qed.
