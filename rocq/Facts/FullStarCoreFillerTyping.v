(* Formation of the sliced filler source and its El comparison (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FullStarClassifierFormation FullStarCoreBoundaries FullStarCoreFillerBaseTyping
  FullStarCoreFillerPlacement FullStarCoreProduct FullStarCoreProductTyping FullStarFillerBoundaryFormation
  RenamingSound SourceSubstitution TypedRenaming.
Import ListNotations.

Theorem full_star_core_filler_classifier_formed Σ Γ C X p v s G :
  definitions_ok Σ -> length G = fib_size ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (gen (full_star_core_fillers C X p v s G) 0) star).
Proof.
  intros checked width C_type X_type p_type family.
  set (P := full_star_core_filler_prefix C X p v s G).
  set (D := sg_ctx P). set (Δ := D ++ Γ).
  set (F := Fam v s G).
  set (H := gen (full_star_core_arrows C X p F)).
  set (H' := gen (wk_sg 6 (full_star_core_arrows C X p F))).
  set (C' := wk 6 C). set (X' := wk 6 X). set (p' := wk 6 p).
  set (G' := map (wk 6) G). set (F' := Fam v s G').
  set (a := H' 2). set (b := H' 4).
  set (W := var 5). set (h := var 3). set (r := var 1).
  set (ha := thenm W (H' 0) X' h a). set (hb := thenm W (H' 0) X' h b).
  pose proof (full_star_core_arrows_formed Σ Γ C X p v s G checked width C_type X_type p_type family) as H_type.
  pose proof (full_star_core_filler_prefix_context_formed Σ Γ C X p v s G checked C_type X_type p_type H_type) as context.
  change (derivable Σ (j_ctx Δ)) in context.
  pose proof (fun t T d => weaken_typed_term_aligned Σ Γ D t T checked context d) as shift.
  pose proof (full_star_family_weakening Σ Γ D X v s G checked width context family) as family'.
  change (Forall (derivable Σ) (families_ok Δ [Fibration X' v s G'])) in family'.
  destruct (full_star_core_arrows_base_generators Σ Γ C X p v s G H_type)
    as (_ & a_type & b_type & _).
  assert (X'_type : derivable Σ (j_tm Δ X' star)) by exact (shift _ _ X_type).
  assert (H'_type : derivable Σ (j_tm Δ (H' 0) star)) by exact (shift _ _ H_type).
  assert (a'_type : derivable Σ (j_tm Δ a (mapT (H' 0) X'))) by exact (shift _ _ a_type).
  assert (b'_type : derivable Σ (j_tm Δ b (mapT (H' 0) X'))) by exact (shift _ _ b_type).
  assert (width' : length G' = fib_size) by (unfold G'; now rewrite length_map).
  pose proof (variable_derivable Σ Δ 5 star context eq_refl) as W_type.
  pose proof (variable_derivable Σ Δ 3 _ context eq_refl) as h_type.
  pose proof (variable_derivable Σ Δ 1 _ context eq_refl) as r_type.
  change (derivable Σ (j_tm Δ h (mapT W (wk 4 (wk 2 (H 0)))))) in h_type.
  rewrite wk_add in h_type.
  change (derivable Σ (j_tm Δ h (mapT W (H' 0)))) in h_type.
  change (derivable Σ (j_tm Δ r (arrv Cocart s W (wk 2 (wk 4 X))
    (thenm W (wk 2 (wk 4 (H 0))) (wk 2 (wk 4 X)) h (wk 2 (wk 4 (H 2))))
    (thenm W (wk 2 (wk 4 (H 0))) (wk 2 (wk 4 X)) h (wk 2 (wk 4 (H 4))))))) in r_type.
  rewrite !wk_add in r_type.
  change (derivable Σ (j_tm Δ r (arrv Cocart s W X' ha hb))) in r_type.
  assert (weakening : wk_sg 6 (full_star_core_arrows C X p F) = full_star_core_arrows C' X' p' F')
    by apply full_star_core_classifier_weaken.
  assert (value_object : derivable Σ (j_tm Δ (gen (full_star_core_arrows C' X' p' F') 0) star))
    by (rewrite <- weakening; exact H'_type).
  pose proof (full_star_core_classifier_value_typed Σ Δ C' X' p' v s G'
    checked width' X'_type family' value_object) as value.
  cbv zeta in value. fold C' X' p' G' F' in value. rewrite <- weakening in value. fold H' in value.
  set (Q := full_star_core_fillers C X p v s G).
  apply (derive Σ _ (j_side (s_signature Q) :: sg_ok Γ Q)); [apply r_tm; unfold Q, full_star_core_fillers; destruct v; reflexivity|].
  constructor.
  { eapply derive; [apply r_side; exact (full_star_core_fillers_standalone C X p v s G width)|constructor]. }
  constructor.
  - unfold Q, full_star_core_fillers. fold P F H' X' W h r a b ha hb. cbv zeta.
    change (wk_fam 6 F) with F'.
    destruct (full_star_core_classifier_value H' X' F') as [g c] eqn:chosen.
    destruct v; destruct value as [g_type c_type].
    + exact (full_star_filler_boundary_of_arrow_formed Σ Γ P Cocart s G' W (H' 0) X' h a b r g c
        checked width' family' W_type H'_type X'_type h_type a'_type b'_type r_type g_type c_type).
    + exact (full_star_filler_boundary_of_arrow_formed Σ Γ P Cart s G' W (H' 0) X' h a b r g c
        checked width' family' W_type H'_type X'_type h_type a'_type b'_type r_type g_type c_type).
  - assert (plain : entry_premises Γ P = []) by reflexivity.
    unfold Q, full_star_core_fillers. fold P D Δ X' G' F' H'. cbv zeta.
    change (wk_fam 6 F) with F'.
    destruct (full_star_core_classifier_value H' X' F') as [g c].
    destruct v.
    + change (Forall (derivable Σ) (families_ok Δ [Fibration X' Cocart s G'; Fibration X' Cocart s G'] ++
        entry_premises Γ P)).
      rewrite plain, (app_nil_r (families_ok Δ [Fibration X' Cocart s G'; Fibration X' Cocart s G'])).
      set (premises := families_ok Δ [Fibration X' Cocart s G']).
      change (Forall (derivable Σ) (premises ++ premises)).
      exact (Logic.proj2 (@Forall_app judgment (derivable Σ) premises premises) (conj family' family')).
    + change (Forall (derivable Σ) (families_ok Δ [Fibration X' Cart s G'; Fibration X' Cart s G'] ++
        entry_premises Γ P)).
      rewrite plain, (app_nil_r (families_ok Δ [Fibration X' Cart s G'; Fibration X' Cart s G'])).
      set (premises := families_ok Δ [Fibration X' Cart s G']).
      change (Forall (derivable Σ) (premises ++ premises)).
      exact (Logic.proj2 (@Forall_app judgment (derivable Σ) premises premises) (conj family' family')).
Qed.
