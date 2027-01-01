(* Assemble morphism arguments from typed indexed components. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import MorphismPrefixFormation MorphismTelescopeFormation SubstitutionJudgment.
Import ListNotations.

Lemma morphism_prefix_arguments_from_components Σ Γ n d es σ τ ones h {m bz} :
  all_entries m [] [] bz es ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length ones = total mor_size es ->
  length h = n -> n <= total mor_size es ->
  derivable Σ (j_ctx Γ) ->
  (forall i, i < n ->
    derivable Σ (j_tm Γ (nth (n - S i) h (var 0))
      (mor_ty d es i σ τ (skipn (n - i) h) ones))) ->
  derivable Σ (j_args Γ h (morphism_prefix (Sg d es) σ τ ones n)).
Proof.
  intros placed scope display σ_width τ_width ones_width.
  revert n. induction h as [|top h IH]; intros n width bound ctx components.
  - subst n. now apply arguments_empty_iff.
  - subst n.
    cbn [length] in bound, components.
    change (derivable Σ (j_args Γ (top :: h) (morphism_prefix (Sg d es) σ τ ones (S (length h))))).
    rewrite morphism_prefix_extend. apply arguments_ext_iff. split.
    + apply IH; [reflexivity|lia|exact ctx|].
      intros i index.
      specialize (components i ltac:(lia)).
      replace (S (length h) - S i) with (S (length h - S i)) in components by
        (cbn [length]; lia).
      replace (S (length h) - i) with (S (length h - i)) in components by
        (cbn [length]; lia).
      exact components.
    + unfold numbered_morphism_type. cbn [dir_of].
      rewrite (instantiate_indexed_morphism_type_at_placement (length Γ) d es
        (length h) σ τ h ones (m := m) (bz := bz)); try assumption; try reflexivity; try lia.
      specialize (components (length h) ltac:(cbn [length]; lia)).
      replace (S (length h) - S (length h)) with 0 in components by (cbn [length]; lia).
      replace (S (length h) - length h) with 1 in components by (cbn [length]; lia).
      exact components.
Qed.
