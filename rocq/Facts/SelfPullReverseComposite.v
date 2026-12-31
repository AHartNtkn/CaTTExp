(* Unit witnesses and the reverse composite of the self-pull map. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ConeSubstitution
  ContractionReflexivity ContractionReflexivityTyping EqualityCongruenceTyping EqualityTelescopeFormation
  GlueTyping JudgmentPresentations LiftRenaming PasteSubstitution Presupposition ProductProjectionTyping
  PullbackFormation PullbackMorphismFormation RenamingSound ResidualFormation RunSound SelfPullCellCoherences
  SelfPullDataSubstitution SelfPullFormation SelfPullMorphismFormation SelfPullNatPasteTyping
  SelfPullNestedComparisons SelfPullPasteFormation SelfPullProjectionCoherences SelfPullSupportingCoherences
  SelfPullWhiskComparisons SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma instantiate_self_unit_motive B t h :
  length h = 4 ->
  (eqT (wk_ty 4 (mapT B B)) (wk 4 t) (var 3))[^ h] = eqm B B t (nth 3 h (var 0)).
Proof.
  destruct h as [|h3 [|h2 [|h1 [|h0 [|extra tail]]]]]; intro width; try discriminate.
  rewrite subst_eqT.
  change (eqm ((wk (length [h3; h2; h1; h0]) B)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) B)[! [h3; h2; h1; h0]])
    ((wk (length [h3; h2; h1; h0]) t)[! [h3; h2; h1; h0]]) h0 = eqm B B t h0).
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem self_unit_typed Σ Γ E X p h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let υ := gens P in
  let T := mor_ctx P υ υ (one_mor Last (entries P) υ) in
  derivable Σ (j_args Γ h T) ->
  derivable Σ (j_tm Γ (self_unit E X p h) (eqm B B (lft P υ 0) (nth 3 h (var 0)))).
Proof.
  intros registry total base projection P B υ T h_typed.
  pose proof (object_identity_typed _ _ _ base) as one.
  assert (signature : last_signature_over Σ Γ (entries P)) by (unfold P; now apply pull_signature_formed).
  destruct (pullback_identity_morphism _ _ _ _ _ _ _ registry signature) as [frame _].
  change (derivable Σ (j_ctx (T ++ Γ))) in frame.
  assert (frame_size : length T = 4) by reflexivity.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as actual.
  change (derivable Σ (j_args Γ υ (sg_ctx (entries P)))) in actual.
  apply signature_over_iff in signature.
  set (t := lft P υ 0).
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (t_typed : derivable Σ (j_tm Γ t (mapT B B))).
  { eapply derive; [apply r_tm; reflexivity|].
    change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ [j_args Γ υ (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|now constructor]. }
  assert (map_type : derivable Σ (j_ty Γ (mapT B B))).
  { apply maps_formation_iff. split; [exact (term_context Σ Γ B star B_typed)|].
    split; [exact B_typed|now constructor]. }
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame B_typed) as shifted_B.
  pose proof (weaken_typed_term_aligned _ _ _ _ _ registry frame t_typed) as shifted_t.
  rewrite frame_size in shifted_B, shifted_t.
  set (C := eqT (wk_ty 4 (mapT B B)) (wk 4 t) (var 3)).
  assert (C_formed : derivable Σ (j_ty (T ++ Γ) C)).
  { unfold C. apply equality_type_formation_at_last_gap; [|exact shifted_t|].
    - apply maps_formation_iff. split; [exact frame|]. split; [exact shifted_B|now constructor].
    - apply variable_derivable; [exact frame|].
      replace (mapT B B) with (mapT (wk 0 B) (wk 0 B)) by now rewrite !wk_zero.
      reflexivity. }
  assert (point_typed : derivable Σ (j_tm Γ (reflT (mapT B B) t) (C[^ lifts P υ 4]))).
  { unfold C. rewrite instantiate_self_unit_motive by reflexivity.
    change (derivable Σ (j_tm Γ (refl_at 1 (mapT B B) t) (eqm B B t t))).
    apply (refl_at_typed Σ Γ 1 (mapT B B) t t).
    exact (equality_type_formation_at_last_gap Σ Γ (mapT B B) t t map_type t_typed t_typed). }
  pose proof (arguments_length _ _ _ _ h_typed) as width. rewrite frame_size in width.
  rewrite <- (instantiate_self_unit_motive B t h width).
  change (derivable Σ (j_tm Γ (con (ordinary_motive (eLift P υ)) C (reflT (mapT B B) t) h) (C[^ h]))).
  apply arguments_premises_iff in actual as (ps & computed & checked).
  eapply derive.
  - apply r_tm. cbn [rule_tm motive_tel contracts_to].
    change (subst_ok Γ υ (sg_ctx (entries P)) = Some ps) in computed.
    rewrite computed. reflexivity.
  - apply Forall_app. split.
    + change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++ ps)).
      now apply Forall_app.
    + change (Forall (derivable Σ) [j_ty (T ++ Γ) C; j_side (s_maps C);
        j_tm Γ (reflT (mapT B B) t) (C[^ lifts P υ 4]); j_args Γ h T]).
      constructor; [exact C_formed|].
      constructor; [eapply derive; [apply r_side; exact I|constructor]|now repeat constructor].
Qed.

Local Definition unit_glue_domain : list ty := tel_ctx
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   eqm (var 0) (var 1) (var 3) (var 2); eqm (var 0) (var 1) (var 3) (var 4)].
Local Definition unit_glue_codomain := eqm (var 6) (var 5) (var 4) (var 2).

Local Lemma unit_glue_template_formed Σ : derivable Σ (j_ty unit_glue_domain unit_glue_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 24 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma unit_glue_typed Σ Γ W Z k t d e f :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ k (mapT W Z)) -> derivable Σ (j_tm Γ t (mapT W Z)) ->
  derivable Σ (j_tm Γ d (mapT W Z)) -> derivable Σ (j_tm Γ e (eqm W Z t k)) ->
  derivable Σ (j_tm Γ f (eqm W Z t d)) ->
  derivable Σ (j_tm Γ (glue (mH W Z) [k; t; d] [(1, 0, e); (1, 2, f)] 0 2) (eqm W Z k d)).
Proof.
  intros W_typed Z_typed k_typed t_typed d_typed e_typed f_typed.
  change (derivable Σ (j_tm Γ (coh unit_glue_domain unit_glue_codomain [f; e; d; t; k; Z; W])
    (unit_glue_codomain[^ [f; e; d; t; k; Z; W]]))).
  apply reflexivity_apply_coherence.
  - apply unit_glue_template_formed.
  - apply (coherent_b_sound 9). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + eapply type_context. exact (unit_glue_template_formed Σ).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Theorem self_pull_right_unit_typed_from_morphism Σ Γ E X p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in let υ := gens P in
  let T := mor_ctx P υ υ (one_mor Last (entries P) υ) in
  let k := thenm B E B (gen P 1) (self_m E X p) in
  derivable Σ (j_args Γ [self_i E X p; self_x E X p; self_e E X p; k] T) ->
  derivable Σ (j_tm Γ (self_pull_right_unit E X p) (eqm B B k (id_ob B))).
Proof.
  intros registry total base projection P B υ T k morphism.
  pose proof (object_identity_typed _ _ _ base) as one.
  assert (signature : last_signature_over Σ Γ (entries P)) by (unfold P; now apply pull_signature_formed).
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  destruct (pullback_identity_morphism _ _ _ _ _ _ _ registry signature) as [_ identity].
  change (derivable Σ (j_args Γ (cone_ones (entries P) υ) T)) in identity.
  set (h := [self_i E X p; self_x E X p; self_e E X p; k]).
  pose proof (self_unit_typed _ _ _ _ _ h registry total base projection morphism) as left.
  pose proof (self_unit_typed _ _ _ _ _ _ registry total base projection identity) as right.
  change (derivable Σ (j_tm Γ (self_unit E X p h) (eqm B B (lft P υ 0) k))) in left.
  change (derivable Σ (j_tm Γ (self_unit E X p (cone_ones (entries P) υ))
    (eqm B B (lft P υ 0) (id_ob B)))) in right.
  assert (comparison : derivable Σ (j_ty Γ (eqm B B (lft P υ 0) k))).
  { apply term_derivation_iff in left as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ registry row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ comparison) as [t_typed k_typed].
  change (derivable Σ (j_tm Γ (glue (mH B B) [k; lft P υ 0; id_ob B]
    [(1, 0, self_unit E X p h); (1, 2, self_unit E X p (cone_ones (entries P) υ))] 0 2)
    (eqm B B k (id_ob B)))).
  apply unit_glue_typed; try assumption. now apply object_identity_typed.
Qed.

(* Assemble the reverse composite from the three pullback comparisons. *)
Section PullbackRows.
Context (E X p W a b i U t s j k h1 h2 : tm).
Let P := pull_sg E X X p (id_ob X).
Let σ := [i; b; a; W]. Let τ := [j; s; t; U].
Let A1 := maps [var 0] (wk 1 E).
Let A2 := maps [var 1] (wk 2 X).
Let A3 := eqm (var 2) (wk 3 X)
  (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p))
  (thenm (var 2) (wk 3 X) (wk 3 X) (var 0) (wk 3 (id_ob X))).
Let field_of A := field A [Some 1].
Let es1 := [carrier].
Let es2 := [field_of A1; carrier].
Let es3 := [field_of A2; field_of A1; carrier].
Let ones := one_mor Last (entries P) σ.

Lemma pullback_first_morphism_row :
  mor_ty Last (entries P) 1 σ τ [k] ones =
  eqm W E (carried_ (part_at P σ 1) [k; U]) (thenm W U E k t).
Proof.
  change (mor_ty Last (entries P) 1 σ τ [k] ones) with
    (comp_at self_pull Last es1 (atom_of A1 [Some 1]) [W] [U] [k] (one_mor Last es1 [W]) a t).
  pose proof (carrier_cone_morphism_comparison [field_of A3; field_of A2] [i; b] [] A1 (wk 1 E)
    a [W] t [U] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es1 in row. rewrite row.
  assert (A : A1[^ [U]] = maps [U] E).
  { change (maps [U] ((wk (length [U]) E)[! [U]]) = maps [U] E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Lemma pullback_second_morphism_row :
  mor_ty Last (entries P) 2 σ τ [h1; k] ones =
  eqm W X (carried_ (part_at P σ 2) [h1; k; t; U]) (thenm W U X k s).
Proof.
  change (mor_ty Last (entries P) 2 σ τ [h1; k] ones) with
    (comp_at self_pull Last es2 (atom_of A2 [Some 1]) [a; W] [t; U] [h1; k] (one_mor Last es2 [a; W]) b s).
  pose proof (carrier_cone_field [] A1 (wk 1 E) carrier_cone_base
    eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [field_of A3] [i] [field_of A1] A2 (wk 2 X)
    b [a; W] s [t; U] [h1; k] eq_refl first eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es2 in row. rewrite row.
  assert (A : A2[^ [t; U]] = maps [U] X).
  { change (maps [U] ((wk (length [t; U]) X)[! [t; U]]) = maps [U] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Let f := thenm U E X t p.
Let g := thenm U X X s (id_ob X).
Lemma pullback_cell_morphism_row :
  mor_ty Last (entries P) 3 σ τ [h2; h1; k] ones =
  eqq W X (thenm W U X k f) (thenm W U X k g)
    (carried_ (part_at P σ 3) [h2; h1; k; s; t; U]) (wh W U X k f g j).
Proof.
  change (mor_ty Last (entries P) 3 σ τ [h2; h1; k] ones) with
    (comp_at self_pull Last es3 (atom_of A3 [Some 1]) [b; a; W] [s; t; U] [h2; h1; k]
      (one_mor Last es3 [b; a; W]) i j).
  pose proof (pull_signature_tail_carrier_cone E X X p (id_ob X)) as prefix.
  change (carrier_cone ([field_of A2; field_of A1] ++ [carrier])) in prefix.
  pose proof (carrier_cone_morphism_comparison [] [] [field_of A2; field_of A1] A3 (wk 3 X)
    i [b; a; W] j [s; t; U] [h2; h1; k] eq_refl prefix eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es3 in row. rewrite row.
  assert (A : A3[^ [s; t; U]] = eqm U X f g).
  { unfold A3. rewrite subst_eqm. repeat rewrite subst_thenm.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [s; t; U]). }
  now rewrite A.
Qed.
End PullbackRows.

Section SelfPullRows.
Context (E X p : tm).
Let P := pull_sg E X X p (id_ob X).
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let υ := gens P.
Let ones := one_mor Last (entries P) υ.
Local Abbreviation m := (self_m E X p).
Local Abbreviation k := (thenm B E B u m).
Local Abbreviation h1 := (self_e E X p).
Local Abbreviation h2 := (self_x E X p).
Let f := thenm B E X u p.
Let g := thenm B X X q (id_ob X).

Theorem self_pull_right_unit_typed_from_cell Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ (self_i E X p) (eqq B X (thenm B B X k f) (thenm B B X k g)
    (carried_ (part_at P υ 3) [h2; h1; k; q; u; B]) (wh B B X k f g i))) ->
  derivable Σ (j_tm Γ (self_pull_right_unit E X p) (eqm B B k (id_ob B))).
Proof.
  intros registry total base projection cell_typed.
  apply self_pull_right_unit_typed_from_morphism; try assumption.
  apply pullback_endomorphism_arguments; [exact registry| | | | |].
  - unfold P. now apply pull_signature_formed; try apply object_identity_typed.
  - change (derivable Σ (j_tm Γ k (maps [B] B))).
    assert (B_typed : derivable Σ (j_tm Γ B star)).
    { unfold B, P. now apply pull_typed; try apply object_identity_typed. }
    unfold k. apply thenm_typed; try assumption.
    + unfold u, B, P. now apply pull_first_projection_typed; try apply object_identity_typed.
    + now apply self_m_typed.
  - change (derivable Σ (j_tm Γ h1 (mor_ty Last (entries P) 1 υ υ [k] ones))).
    replace (mor_ty Last (entries P) 1 υ υ [k] ones) with
      (eqm B E (carried_ (part_at P υ 1) [k; B]) (thenm B B E k u)).
    + exact (self_e_typed Σ Γ E X p registry total base projection).
    + symmetry. exact (pullback_first_morphism_row E X p B u q i B u q i k).
  - change (derivable Σ (j_tm Γ h2 (mor_ty Last (entries P) 2 υ υ [h1; k] ones))).
    replace (mor_ty Last (entries P) 2 υ υ [h1; k] ones) with
      (eqm B X (carried_ (part_at P υ 2) [h1; k; u; B]) (thenm B B X k q)).
    + exact (self_x_typed Σ Γ E X p registry total base projection).
    + symmetry. exact (pullback_second_morphism_row E X p B u q i B u q i k h1).
  - change (derivable Σ (j_tm Γ (self_i E X p) (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones))).
    replace (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones) with
      (eqq B X (thenm B B X k f) (thenm B B X k g)
        (carried_ (part_at P υ 3) [h2; h1; k; q; u; B]) (wh B B X k f g i)).
    + exact cell_typed.
    + symmetry. exact (pullback_cell_morphism_row E X p B u q i B u q i k h1 h2).
Qed.
End SelfPullRows.

(* The cells of the lift from the cone defining the self-pull map. *)
Local Lemma another_lift_component_typed Σ Γ P σ i j A :
  derivable Σ (j_tm Γ (lft P σ i) A) -> j < sg_mor P ->
  derivable Σ (j_tm Γ (lft P σ j) (lift_result_type P σ j)).
Proof.
  intros typed index.
  apply term_derivation_iff in typed as (ps & computed & checked).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  rewrite LiftRenaming.lift_row in premises_eq.
  destruct (i <? sg_mor P); [|discriminate].
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact checked].
  rewrite LiftRenaming.lift_row.
  now rewrite (Logic.proj2 (Nat.ltb_lt _ _) index).
Qed.

Section Comparison.
Context (Σ : list opaque) (Γ : list ty) (E X p : tm).
Let P := pull_sg E X X p (id_ob X).
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let i0 := swap_one E X p.
Let σ := [i0; p; id_ob E; E].
Let m := self_m E X p.
Let h1 := lft P σ 1. Let h2 := lft P σ 2.
Let f := thenm B E X u p. Let g := thenm B X X q (id_ob X).
Let cf := thenm E B X m f. Let cg := thenm E B X m g.
Let em := [h2; h1; m; q; u; B].
Let D3 := part_at P σ 3.

Lemma self_lift_comparisons_typed :
  derivable Σ (j_tm Γ m (mapT E B)) ->
  derivable Σ (j_tm Γ h1 (eqm E E (carried_ (part_at P σ 1) [m; B]) (thenm E B E m u))) /\
  derivable Σ (j_tm Γ h2 (eqm E X (carried_ (part_at P σ 2) [h1; m; u; B]) (thenm E B X m q))) /\
  derivable Σ (j_tm Γ (lft P σ 3) (eqq E X cf cg (carried_ D3 em) (wh E B X m f g i))).
Proof.
  intro map_typed.
  change (derivable Σ (j_tm Γ (lft P σ 0) (mapT E B))) in map_typed.
  assert (width : sg_mor P = 4) by reflexivity.
  pose proof (another_lift_component_typed Σ Γ P σ 0 1 _ map_typed ltac:(rewrite width; repeat constructor)) as first.
  pose proof (another_lift_component_typed Σ Γ P σ 0 2 _ map_typed ltac:(rewrite width; repeat constructor)) as second.
  pose proof (another_lift_component_typed Σ Γ P σ 0 3 _ map_typed ltac:(rewrite width; repeat constructor)) as third.
  assert (first_type : lift_result_type P σ 1 = eqm E E (carried_ (part_at P σ 1) [m; B]) (thenm E B E m u)).
  { exact (pullback_first_morphism_row E X p E (id_ob E) p i0 B u q i m). }
  assert (second_type : lift_result_type P σ 2 = eqm E X (carried_ (part_at P σ 2) [h1; m; u; B]) (thenm E B X m q)).
  { exact (pullback_second_morphism_row E X p E (id_ob E) p i0 B u q i m h1). }
  assert (third_type : lift_result_type P σ 3 = eqq E X cf cg (carried_ D3 em) (wh E B X m f g i)).
  { exact (pullback_cell_morphism_row E X p E (id_ob E) p i0 B u q i m h1 h2). }
  rewrite first_type in first. rewrite second_type in second. rewrite third_type in third.
  exact (conj first (conj second third)).
Qed.

Theorem self_a_typed :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ (self_a E X p) (eqq E X cf cg (wh E B X m f g i) (paste E X p σ em))).
Proof.
  intros registry E_typed X_typed p_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as one.
  pose proof (object_identity_typed _ _ _ E_typed) as E_one.
  pose proof (swap_one_typed _ _ _ _ _ E_typed X_typed p_typed) as i0_typed.
  assert (B_typed : derivable Σ (j_tm Γ B star)) by (unfold B, P; now apply pull_typed).
  assert (u_typed : derivable Σ (j_tm Γ u (mapT B E))) by (unfold u, B, P; now apply pull_first_projection_typed).
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ registry E_typed X_typed X_typed p_typed one)
    as (q_typed & i_typed).
  pose proof (self_m_typed _ _ _ _ _ registry E_typed X_typed p_typed) as map_typed.
  change (derivable Σ (j_tm Γ m (mapT E B))) in map_typed.
  destruct (self_lift_comparisons_typed map_typed) as (first & second & third).
  pose proof (nat_paste_typed Σ Γ E X p E (id_ob E) p i0 B u q m h1 h2 registry E_typed X_typed p_typed
    E_typed E_one p_typed i0_typed B_typed u_typed q_typed map_typed first second) as comparison.
  destruct (nat_paste_endpoints_typed Σ Γ E X p E (id_ob E) p i0 B u q m h1 h2 registry comparison)
    as (carried_typed & paste_typed).
  assert (f_typed : derivable Σ (j_tm Γ f (mapT B X))) by (unfold f; now apply thenm_typed).
  assert (g_typed : derivable Σ (j_tm Γ g (mapT B X))) by (unfold g; now apply thenm_typed).
  pose proof (wh_typed Σ Γ E B X m f g i registry E_typed B_typed X_typed
    map_typed f_typed g_typed i_typed) as whisk_typed.
  assert (cf_typed : derivable Σ (j_tm Γ cf (mapT E X))).
  { unfold cf. now apply thenm_typed. }
  assert (cg_typed : derivable Σ (j_tm Γ cg (mapT E X))).
  { unfold cg. now apply thenm_typed. }
  exact (equality_span_typed Σ Γ E X cf cg (wh E B X m f g i) (carried_ D3 em) (paste E X p σ em)
    (lft P σ 3) (nat_paste E X p σ em) E_typed X_typed cf_typed cg_typed whisk_typed
    carried_typed paste_typed third comparison).
Qed.
End Comparison.

(* Typing the cell component of the reverse composite of the self-pull map. *)
Local Lemma unary_equality_formed Σ Γ W X f g :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W X)) -> derivable Σ (j_tm Γ g (mapT W X)) ->
  derivable Σ (j_ty Γ (eqm W X f g)).
Proof.
  intros W_typed X_typed f_typed g_typed.
  apply equality_type_formation_at_last_gap; try assumption.
  apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|].
  split; [exact X_typed|now constructor].
Qed.

Local Lemma coherence_endpoints Σ Γ t k gap A a b :
  definitions_ok Σ -> (match t with coh _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ t (cell k gap A a b)) ->
  derivable Σ (j_tm Γ a A) /\ derivable Σ (j_tm Γ b A).
Proof.
  intros registry shape typed. destruct t; try contradiction.
  apply term_derivation_iff in typed as (ps & row & premises).
  eapply typed_cell_endpoints. exact (coherence_rule_formation _ _ _ _ _ _ _ registry row premises).
Qed.

Local Lemma instantiate_weakened_three W X x0 x1 x2 x3 a j b t :
  (three (mH (wk 1 W) (wk 1 X)) (wk 1 x0) (wk 1 x1) (wk 1 x2) (wk 1 x3) a j b)[! [t]] =
  three (mH W X) x0 x1 x2 x3 (a[! [t]]) (j[! [t]]) (b[! [t]]).
Proof.
  rewrite subst_three, subst_mH.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Local Lemma instantiate_weakened_Fw W E X u x y z s z' s' t :
  (Fw (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 x) (wk 1 y) (var 0)
    (wk 1 z) (wk 1 s) (wk 1 z') (wk 1 s'))[! [t]] =
  Fw W E X u x y t z s z' s'.
Proof.
  rewrite subst_Fw. now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Section Cell.
Context (Σ : list opaque) (Γ : list ty) (E X p : tm).
Context (registry : definitions_ok Σ) (total : derivable Σ (j_tm Γ E star))
  (base : derivable Σ (j_tm Γ X star)) (projection : derivable Σ (j_tm Γ p (mapT E X))).
Let one := id_ob X. Let P := pull_sg E X X p one.
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let i0 := swap_one E X p. Let σ := [i0; p; id_ob E; E]. Let υ := [i; q; u; B].
Let m := self_m E X p. Let k := thenm B E B u m.
Let f := thenm B E X u p. Let g := thenm B X X q one.
Let mf := thenm E B X m f. Let mg := thenm E B X m g.
Let kf := thenm B B X k f. Let kg := thenm B B X k g.
Let g1 := thenm E E X (id_ob E) p. Let g2 := thenm E X X p one.
Let lft1 := lft P σ 1. Let lft2 := lft P σ 2.
Let c1' := carried_ (part_at P σ 1) [m; B]. Let d1' := drop_ (part_at P σ 1) [m; B].
Let c2' := carried_ (part_at P σ 2) [lft1; m; u; B]. Let d2' := drop_ (part_at P σ 2) [lft1; m; u; B].
Let l1 := Lc E B E X m u p c1' (id_ob E) lft1 d1'.
Let l2 := Lc E B X X m q one c2' p lft2 d2'.
Let h1 := self_e E X p. Let h2 := self_x E X p.
Let c1 := carried_ (part_at P υ 1) [k; B]. Let d1 := drop_ (part_at P υ 1) [k; B].
Let c2 := carried_ (part_at P υ 2) [h1; k; u; B]. Let d2 := drop_ (part_at P υ 2) [h1; k; u; B].
Let y1 := unit_r B E u. Let y2 := strip B X f q i.
Let s := assoc3 B E B X u m f. Let s' := assoc3 B E B X u m g.
Let M1 := Lc B B E X k u p c1 u h1 d1. Let M2 := Lc B B X X k q one c2 q h2 d2.
Let v1 := w1 B E X u p. Let v2 := w2 B E X u p q y2.
Let N1 := Psi B E X u mf g1 l1 kf s f v1. Let N2 := Psi B E X u mg g2 l2 kg s' g v2.
Let J := around B E X u p q y2.
Let T a j b := three (mH B X) kf f g kg a j b.
Let mid := three (mH E X) mf g1 g2 mg l1 i0 l2.
Let em := [h2; h1; k; q; u; B].
Let H := Hm B X kf kg.

Local Lemma one_typed : derivable Σ (j_tm Γ one (mapT X X)).
Proof. now apply object_identity_typed. Qed.
Local Lemma total_identity_typed : derivable Σ (j_tm Γ (id_ob E) (mapT E E)).
Proof. now apply object_identity_typed. Qed.
Local Lemma B_typed : derivable Σ (j_tm Γ B star).
Proof. apply pull_typed; try assumption. exact one_typed. Qed.
Local Lemma u_typed : derivable Σ (j_tm Γ u (mapT B E)).
Proof. apply pull_first_projection_typed; try assumption. exact one_typed. Qed.
Local Lemma q_i_typed : derivable Σ (j_tm Γ q (mapT B X)) /\ derivable Σ (j_tm Γ i (eqm B X f g)).
Proof. apply pull_second_projection_and_cell_typed; try assumption. exact one_typed. Qed.
Local Lemma q_typed : derivable Σ (j_tm Γ q (mapT B X)).
Proof. exact (Logic.proj1 q_i_typed). Qed.
Local Lemma i_typed : derivable Σ (j_tm Γ i (eqm B X f g)).
Proof. exact (Logic.proj2 q_i_typed). Qed.
Local Lemma m_typed : derivable Σ (j_tm Γ m (mapT E B)).
Proof. now apply self_m_typed. Qed.
Local Lemma k_typed : derivable Σ (j_tm Γ k (mapT B B)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed total B_typed u_typed m_typed). Qed.
Local Lemma f_typed : derivable Σ (j_tm Γ f (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed total base u_typed projection). Qed.
Local Lemma g_typed : derivable Σ (j_tm Γ g (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed base base q_typed one_typed). Qed.
Local Lemma mf_typed : derivable Σ (j_tm Γ mf (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total B_typed base m_typed f_typed). Qed.
Local Lemma mg_typed : derivable Σ (j_tm Γ mg (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total B_typed base m_typed g_typed). Qed.
Local Lemma kf_typed : derivable Σ (j_tm Γ kf (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed B_typed base k_typed f_typed). Qed.
Local Lemma kg_typed : derivable Σ (j_tm Γ kg (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed B_typed base k_typed g_typed). Qed.
Local Lemma g1_typed : derivable Σ (j_tm Γ g1 (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total total base total_identity_typed projection). Qed.
Local Lemma g2_typed : derivable Σ (j_tm Γ g2 (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total base base projection one_typed). Qed.
Local Lemma i0_typed : derivable Σ (j_tm Γ i0 (eqm E X g1 g2)).
Proof. now apply swap_one_typed. Qed.
Local Lemma h1_typed : derivable Σ (j_tm Γ h1 (eqm B E c1 (thenm B B E k u))).
Proof. exact (self_e_typed Σ Γ E X p registry total base projection). Qed.
Local Lemma h2_typed : derivable Σ (j_tm Γ h2 (eqm B X c2 (thenm B B X k q))).
Proof. exact (self_x_typed Σ Γ E X p registry total base projection). Qed.
Local Lemma lft1_typed : derivable Σ (j_tm Γ lft1 (eqm E E c1' (thenm E B E m u))).
Proof. exact (Logic.proj1 (self_lift_comparisons_typed Σ Γ E X p m_typed)). Qed.
Local Lemma lft2_typed : derivable Σ (j_tm Γ lft2 (eqm E X c2' (thenm E B X m q))).
Proof. exact (Logic.proj1 (Logic.proj2 (self_lift_comparisons_typed Σ Γ E X p m_typed))). Qed.

Local Definition source_first_parts := pull_first_part_drop_typed Σ Γ E X p E (id_ob E) p i0 B m
  registry total total total_identity_typed B_typed m_typed.

Local Definition source_second_parts := pull_second_part_drop_typed Σ Γ E X p E (id_ob E) p i0 B u m lft1
  registry total base total total_identity_typed projection B_typed u_typed m_typed lft1_typed.

Local Definition target_first_parts := pull_first_part_drop_typed Σ Γ E X p B u q i B k
  registry total B_typed u_typed B_typed k_typed.

Local Definition target_second_parts := pull_second_part_drop_typed Σ Γ E X p B u q i B u k h1
  registry total base B_typed u_typed q_typed B_typed u_typed k_typed h1_typed.

Local Definition l1_typed := Lc_typed Σ Γ E B E X m u p c1' (id_ob E) lft1 d1'
  total B_typed total base m_typed u_typed projection (Logic.proj1 source_first_parts)
  total_identity_typed lft1_typed (Logic.proj2 source_first_parts).

Local Definition l2_typed := Lc_typed Σ Γ E B X X m q one c2' p lft2 d2'
  total B_typed base base m_typed q_typed one_typed (Logic.proj1 source_second_parts)
  projection lft2_typed (Logic.proj2 source_second_parts).

Local Lemma y1_typed : derivable Σ (j_tm Γ y1 (eqm B E (thenm B E E u (id_ob E)) u)).
Proof. exact (unit_r_typed _ _ _ _ _ B_typed total u_typed). Qed.
Local Lemma y2_typed : derivable Σ (j_tm Γ y2 (eqm B X f q)).
Proof. exact (strip_typed _ _ _ _ _ _ _ B_typed base f_typed q_typed i_typed). Qed.
Local Lemma v1_typed : derivable Σ (j_tm Γ v1 (eqm B X (thenm B E X u g1) f)).
Proof. exact (Wc_typed _ _ B E E X u (id_ob E) p u y1 B_typed total total base u_typed total_identity_typed projection u_typed y1_typed). Qed.
Local Lemma v2_typed : derivable Σ (j_tm Γ v2 (eqm B X (thenm B E X u g2) g)).
Proof. exact (Wc_typed _ _ B E X X u p one q y2 B_typed total base base u_typed projection one_typed q_typed y2_typed). Qed.
Local Lemma s_typed : derivable Σ (j_tm Γ s (eqm B X kf (thenm B E X u mf))).
Proof. exact (assoc3_typed _ _ B E B X u m f B_typed total B_typed base u_typed m_typed f_typed). Qed.
Local Lemma s'_typed : derivable Σ (j_tm Γ s' (eqm B X kg (thenm B E X u mg))).
Proof. exact (assoc3_typed _ _ B E B X u m g B_typed total B_typed base u_typed m_typed g_typed). Qed.

Let A1 := eqm B X kf f. Let A2 := eqm B X kg g. Let A3 := eqm B X f g.
Let Btype := eqm B X kf kg.
Let left_comparison := L_comp B E B E X u m u p (id_ob E) c1' lft1 d1' u y1 c1 d1.
Let right_comparison := L_comp B E B X X u m q one p c2' lft2 d2' q y2 c2 d2.

Local Definition left_comparison_typed := L_comp_typed Σ Γ B E B E X u m u p (id_ob E) c1' lft1 d1' u y1 c1 d1
  registry B_typed total B_typed total base u_typed m_typed u_typed projection total_identity_typed
  (Logic.proj1 source_first_parts) lft1_typed (Logic.proj2 source_first_parts)
  u_typed y1_typed (Logic.proj1 target_first_parts) (Logic.proj2 target_first_parts).

Local Definition right_comparison_typed := L_comp_typed Σ Γ B E B X X u m q one p c2' lft2 d2' q y2 c2 d2
  registry B_typed total B_typed base base u_typed m_typed q_typed one_typed projection
  (Logic.proj1 source_second_parts) lft2_typed (Logic.proj2 source_second_parts)
  q_typed y2_typed (Logic.proj1 target_second_parts) (Logic.proj2 target_second_parts).

Local Lemma M1_N1_typed : derivable Σ (j_tm Γ M1 A1) /\ derivable Σ (j_tm Γ N1 A1).
Proof. exact (coherence_endpoints Σ Γ left_comparison Eq 1 A1 M1 N1 registry I left_comparison_typed). Qed.
Local Lemma M2_N2_typed : derivable Σ (j_tm Γ M2 A2) /\ derivable Σ (j_tm Γ N2 A2).
Proof. exact (coherence_endpoints Σ Γ right_comparison Eq 1 A2 M2 N2 registry I right_comparison_typed). Qed.
Local Lemma M1_typed : derivable Σ (j_tm Γ M1 A1).
Proof. exact (Logic.proj1 M1_N1_typed). Qed.
Local Lemma N1_typed : derivable Σ (j_tm Γ N1 A1).
Proof. exact (Logic.proj2 M1_N1_typed). Qed.
Local Lemma M2_typed : derivable Σ (j_tm Γ M2 A2).
Proof. exact (Logic.proj1 M2_N2_typed). Qed.
Local Lemma N2_typed : derivable Σ (j_tm Γ N2 A2).
Proof. exact (Logic.proj2 M2_N2_typed). Qed.

Local Lemma around_comparison_typed : derivable Σ (j_tm Γ (around_eq B E X u p q i) (eqT A3 i J)).
Proof. exact (around_eq_typed _ _ B E X u p q i registry B_typed total base u_typed projection q_typed i_typed). Qed.
Local Lemma J_typed : derivable Σ (j_tm Γ J A3).
Proof. exact (Logic.proj2 (coherence_endpoints Σ Γ (around_eq B E X u p q i) Eq 1 A3 i J registry I around_comparison_typed)). Qed.

Local Lemma A1_formed : derivable Σ (j_ty Γ A1).
Proof. exact (unary_equality_formed _ _ B X kf f B_typed base kf_typed f_typed). Qed.
Local Lemma A2_formed : derivable Σ (j_ty Γ A2).
Proof. exact (unary_equality_formed _ _ B X kg g B_typed base kg_typed g_typed). Qed.
Local Lemma A3_formed : derivable Σ (j_ty Γ A3).
Proof. exact (unary_equality_formed _ _ B X f g B_typed base f_typed g_typed). Qed.
Local Lemma B_formed : derivable Σ (j_ty Γ Btype).
Proof. exact (unary_equality_formed _ _ B X kf kg B_typed base kf_typed kg_typed). Qed.

Local Lemma weakened_term A t C : derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ t C) ->
  derivable Σ (j_tm (A :: Γ) (wk 1 t) (wk_ty 1 C)).
Proof.
  intros A_formed t_typed. apply (weaken_typed_term_aligned Σ Γ [A] t C registry); [|exact t_typed].
  now apply reflexivity_context_extend.
Qed.

Local Lemma three_body A a b c :
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm (A :: Γ) a (wk_ty 1 A1)) ->
  derivable Σ (j_tm (A :: Γ) b (wk_ty 1 A3)) ->
  derivable Σ (j_tm (A :: Γ) c (wk_ty 1 A2)) ->
  derivable Σ (j_tm (A :: Γ) (three (mH (wk 1 B) (wk 1 X)) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a b c)
    (wk_ty 1 Btype)).
Proof.
  intros A_formed a_typed b_typed c_typed.
  exact (three_typed Σ (A :: Γ) (wk 1 B) (wk 1 X) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a b c
    (weakened_term _ _ _ A_formed B_typed) (weakened_term _ _ _ A_formed base)
    (weakened_term _ _ _ A_formed kf_typed) (weakened_term _ _ _ A_formed f_typed)
    (weakened_term _ _ _ A_formed g_typed) (weakened_term _ _ _ A_formed kg_typed) a_typed b_typed c_typed).
Qed.

Let T' a j b := three (mH (wk 1 B) (wk 1 X)) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a j b.
Local Lemma T'_instance a j b t :
  (T' a j b)[! [t]] = T (a[! [t]]) (j[! [t]]) (b[! [t]]).
Proof. apply instantiate_weakened_three. Qed.

Local Lemma T'_first_instance a j b : (T' (var 0) (wk 1 j) (wk 1 b))[! [a]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [a]). Qed.
Local Lemma T'_second_instance a j b : (T' (wk 1 a) (var 0) (wk 1 b))[! [j]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [j]). Qed.
Local Lemma T'_third_instance a j b : (T' (wk 1 a) (wk 1 j) (var 0))[! [b]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [b]). Qed.

Local Lemma bound_variable A : derivable Σ (j_ty Γ A) -> derivable Σ (j_tm (A :: Γ) (var 0) (wk_ty 1 A)).
Proof. intro formed. apply variable_derivable; [now apply reflexivity_context_extend|reflexivity]. Qed.

Let F1 := T' (var 0) (wk 1 i) (wk 1 M2).
Let F2 := T' (wk 1 N1) (wk 1 i) (var 0).
Let F3 := T' (wk 1 N1) (var 0) (wk 1 N2).
Let e12 := cong H F1 false A1 M1 N1 left_comparison.
Let e23 := cong H F2 false A2 M2 N2 right_comparison.
Let e34 := cong H F3 false A3 i J (around_eq B E X u p q i).

Local Lemma e12_typed : derivable Σ (j_tm Γ e12 (eqT Btype (T M1 i M2) (T N1 i M2))).
Proof.
  assert (body : derivable Σ (j_tm (A1 :: Γ) F1 (wk_ty 1 Btype))).
  { exact (three_body A1 _ _ _ A1_formed (bound_variable _ A1_formed)
      (weakened_term _ _ _ A1_formed i_typed) (weakened_term _ _ _ A1_formed M2_typed)). }
  pose proof (equality_cong_typed Σ Γ B X kf f B X kf kg F1 false M1 N1 left_comparison registry
    A1_formed B_formed body M1_typed N1_typed left_comparison_typed) as edge.
  unfold F1 in edge. repeat rewrite T'_first_instance in edge.
  exact edge.
Qed.

Local Lemma e23_typed : derivable Σ (j_tm Γ e23 (eqT Btype (T N1 i M2) (T N1 i N2))).
Proof.
  assert (body : derivable Σ (j_tm (A2 :: Γ) F2 (wk_ty 1 Btype))).
  { exact (three_body A2 _ _ _ A2_formed (weakened_term _ _ _ A2_formed N1_typed)
      (weakened_term _ _ _ A2_formed i_typed) (bound_variable _ A2_formed)). }
  pose proof (equality_cong_typed Σ Γ B X kg g B X kf kg F2 false M2 N2 right_comparison registry
    A2_formed B_formed body M2_typed N2_typed right_comparison_typed) as edge.
  unfold F2 in edge. repeat rewrite T'_third_instance in edge.
  exact edge.
Qed.

Local Lemma e34_typed : derivable Σ (j_tm Γ e34 (eqT Btype (T N1 i N2) (T N1 J N2))).
Proof.
  assert (body : derivable Σ (j_tm (A3 :: Γ) F3 (wk_ty 1 Btype))).
  { exact (three_body A3 _ _ _ A3_formed (weakened_term _ _ _ A3_formed N1_typed)
      (bound_variable _ A3_formed) (weakened_term _ _ _ A3_formed N2_typed)). }
  pose proof (equality_cong_typed Σ Γ B X f g B X kf kg F3 false i J (around_eq B E X u p q i) registry
    A3_formed B_formed body i_typed J_typed around_comparison_typed) as edge.
  unfold F3 in edge. repeat rewrite T'_second_instance in edge.
  exact edge.
Qed.

Let F l := Fw B E X u mf mg l kf s kg s'.
Let F' := Fw (wk 1 B) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 mf) (wk 1 mg) (var 0)
  (wk 1 kf) (wk 1 s) (wk 1 kg) (wk 1 s').
Let wh_m := wh E B X m f g i.
Let wh_k := wh B B X k f g i.
Let A4 := eqm E X mf mg.
Let J0 := carried_ (part_at P υ 3) em.
Let e01 := nat_paste E X p υ em.
Let e45 := push B E X u mf g1 l1 g2 i0 mg l2 kf s kg s' f v1 g v2.
Let e65 := cong H F' false A4 wh_m mid (self_a E X p).
Let e67 := whisk2 B E B X u m f g i.

Local Definition e01_typed := nat_paste_typed Σ Γ E X p B u q i B u q k h1 h2
  registry total base projection B_typed u_typed q_typed i_typed B_typed u_typed q_typed
  k_typed h1_typed h2_typed.

Local Lemma e45_typed : derivable Σ (j_tm Γ e45 (eqT Btype (T N1 J N2) (F mid))).
Proof.
  exact (push_typed Σ Γ B E X u mf g1 l1 g2 i0 mg l2 kf s kg s' f v1 g v2 registry
    B_typed total base u_typed mf_typed g1_typed l1_typed g2_typed i0_typed mg_typed l2_typed
    kf_typed s_typed kg_typed s'_typed f_typed v1_typed g_typed v2_typed).
Qed.

Local Lemma wh_m_typed : derivable Σ (j_tm Γ wh_m A4).
Proof. exact (wh_typed _ _ E B X m f g i registry total B_typed base m_typed f_typed g_typed i_typed). Qed.
Local Lemma wh_k_typed : derivable Σ (j_tm Γ wh_k Btype).
Proof. exact (wh_typed _ _ B B X k f g i registry B_typed B_typed base k_typed f_typed g_typed i_typed). Qed.
Local Lemma mid_typed : derivable Σ (j_tm Γ mid A4).
Proof. exact (three_typed _ _ E X mf g1 g2 mg l1 i0 l2 total base mf_typed g1_typed g2_typed mg_typed l1_typed i0_typed l2_typed). Qed.
Local Lemma A4_formed : derivable Σ (j_ty Γ A4).
Proof. exact (unary_equality_formed _ _ E X mf mg total base mf_typed mg_typed). Qed.

Local Lemma e65_typed : derivable Σ (j_tm Γ e65 (eqT Btype (F wh_m) (F mid))).
Proof.
  assert (body : derivable Σ (j_tm (A4 :: Γ) F' (wk_ty 1 Btype))).
  { exact (Fw_typed Σ (A4 :: Γ) (wk 1 B) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 mf) (wk 1 mg)
      (var 0) (wk 1 kf) (wk 1 s) (wk 1 kg) (wk 1 s')
      (weakened_term _ _ _ A4_formed B_typed) (weakened_term _ _ _ A4_formed total)
      (weakened_term _ _ _ A4_formed base) (weakened_term _ _ _ A4_formed u_typed)
      (weakened_term _ _ _ A4_formed mf_typed) (weakened_term _ _ _ A4_formed mg_typed)
      (bound_variable _ A4_formed) (weakened_term _ _ _ A4_formed kf_typed)
      (weakened_term _ _ _ A4_formed s_typed) (weakened_term _ _ _ A4_formed kg_typed)
      (weakened_term _ _ _ A4_formed s'_typed)). }
  pose proof (self_a_typed Σ Γ E X p registry total base projection) as coherence.
  pose proof (equality_cong_typed Σ Γ E X mf mg B X kf kg F' false wh_m mid (self_a E X p)
    registry A4_formed B_formed body wh_m_typed mid_typed coherence) as edge.
  assert (instantiate : forall t, F'[! [t]] = F t) by (intro t; apply instantiate_weakened_Fw).
  rewrite (instantiate wh_m), (instantiate mid) in edge. exact edge.
Qed.

Local Lemma e67_typed : derivable Σ (j_tm Γ e67 (eqT Btype (F wh_m) wh_k)).
Proof.
  exact (whisk2_typed _ _ B E B X u m f g i registry B_typed total B_typed base u_typed m_typed f_typed g_typed i_typed).
Qed.

Local Lemma F_typed l : derivable Σ (j_tm Γ l A4) -> derivable Σ (j_tm Γ (F l) Btype).
Proof.
  intro typed. exact (Fw_typed _ _ B E X u mf mg l kf s kg s' B_typed total base u_typed mf_typed mg_typed
    typed kf_typed s_typed kg_typed s'_typed).
Qed.

Local Lemma T_typed a j b : derivable Σ (j_tm Γ a A1) -> derivable Σ (j_tm Γ j A3) ->
  derivable Σ (j_tm Γ b A2) -> derivable Σ (j_tm Γ (T a j b) Btype).
Proof.
  intros left middle right. exact (three_typed _ _ B X kf f g kg a j b B_typed base kf_typed f_typed g_typed kg_typed left middle right).
Qed.

Let points := [J0; T M1 i M2; T N1 i M2; T N1 i N2; T N1 J N2; F mid; F wh_m; wh_k].
Let edges := [(0, 1, e01); (1, 2, e12); (2, 3, e23); (3, 4, e34); (4, 5, e45); (6, 5, e65); (6, 7, e67)].

Local Lemma vertex_types : Forall (fun t => derivable Σ (j_tm Γ t Btype)) points.
Proof.
  constructor; [exact (Logic.proj1
    (nat_paste_endpoints_typed Σ Γ E X p B u q i B u q k h1 h2 registry e01_typed))|].
  constructor; [now apply T_typed; [apply M1_typed|apply i_typed|apply M2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply i_typed|apply M2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply i_typed|apply N2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply J_typed|apply N2_typed]|].
  constructor; [now apply F_typed, mid_typed|].
  constructor; [now apply F_typed, wh_m_typed|].
  now constructor; [apply wh_k_typed|constructor].
Qed.

Local Lemma edge_types : Forall (typed_glue_edge Σ Γ H points) edges.
Proof.
  constructor; [exists J0, (T M1 i M2); now repeat split; try apply e01_typed|].
  constructor; [exists (T M1 i M2), (T N1 i M2); now repeat split; try apply e12_typed|].
  constructor; [exists (T N1 i M2), (T N1 i N2); now repeat split; try apply e23_typed|].
  constructor; [exists (T N1 i N2), (T N1 J N2); now repeat split; try apply e34_typed|].
  constructor; [exists (T N1 J N2), (F mid); now repeat split; try apply e45_typed|].
  constructor; [exists (F wh_m), (F mid); now repeat split; try apply e65_typed|].
  constructor; [exists (F wh_m), wh_k; now repeat split; try apply e67_typed|].
  constructor.
Qed.

Local Definition template_hom := Hm (var 0) (var 1) (var 2) (var 3).
Local Definition template_points := vs 4 8.
Local Definition template_edges := [(0, 1, var 12); (1, 2, var 13); (2, 3, var 14); (3, 4, var 15);
  (4, 5, var 16); (6, 5, var 17); (6, 7, var 18)].

Local Lemma path_type_formed : derivable Σ (j_ty (glue_domain H points edges) (glue_codomain H points edges 0 7)).
Proof.
  change (derivable ([] ++ Σ) (j_ty (glue_domain template_hom template_points template_edges)
    (glue_codomain template_hom template_points template_edges 0 7))).
  apply derivable_registry_extension. apply (run_sound [] 30 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma path_coherent : coherent (glue_domain H points edges) (glue_codomain H points edges 0 7).
Proof.
  change (coherent (glue_domain template_hom template_points template_edges)
    (glue_codomain template_hom template_points template_edges 0 7)).
  apply (coherent_b_sound 25). vm_compute. reflexivity.
Qed.

Theorem self_i_typed : derivable Σ (j_tm Γ (self_i E X p) (eqq B X kf kg J0 wh_k)).
Proof.
  exact (glue_typed_from_coherent_template Σ Γ H points edges 0 7 J0 wh_k B_formed vertex_types edge_types
    eq_refl eq_refl path_type_formed path_coherent).
Qed.
End Cell.

Theorem self_pull_right_unit_typed Σ Γ E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in
  derivable Σ (j_tm Γ (self_pull_right_unit E X p)
    (eqm B B (thenm B E B (gen P 1) (self_m E X p)) (id_ob B))).
Proof.
  intros registry total base projection P B.
  exact (self_pull_right_unit_typed_from_cell E X p Σ Γ registry total base projection
    (self_i_typed Σ Γ E X p registry total base projection)).
Qed.

Theorem self_pull_typed Σ Γ E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let B := pull E X X p (id_ob X) in
  derivable Σ (j_tm Γ (fst (self_pull E X p)) (Inv1 E B)) /\
  derivable Σ (j_tm Γ (snd (self_pull E X p)) (Inv2 E B (self_m E X p) (fst (self_pull E X p)))).
Proof.
  intros registry total base projection B.
  apply self_pull_typed_from_right_unit; try assumption.
  exact (self_pull_right_unit_typed Σ Γ E X p registry total base projection).
Qed.
