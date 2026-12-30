(* A family motive retains its literal sources, families and pullback maps. *)
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import DisplayValueFields DisplayValueParameters SignatureScope.

Local Lemma motive_value_displays_formed Σ Γ vis S F :
  definitions_ok Σ -> motive_value_ok vis S F ->
  derivable Σ (j_tm Γ (motive_total S F) star) ->
  Forall (derivable Σ) (families_ok Γ (value_families (motive_value_term F))) ->
  Forall (display_derivable Σ) (motive_value_displays Γ F).
Proof.
  intros registry [placed _] typed parts.
  destruct F as [w|w f].
  - exact (value_displays_formed Σ Γ w registry
      (star_term_value_shape _ _ _ _ placed) typed parts).
  - destruct (pull_parameters_readback _ _ _ _ _ _ _ registry typed) as (total & _ & _ & map_typed).
    constructor; [now exists (maps [S] (val_source w))|].
    exact (value_displays_formed Σ Γ w registry
      (star_term_value_shape _ _ _ _ placed) total parts).
Qed.

Theorem natural_data_displays_formed Σ Γ P C D :
  definitions_ok Σ -> derivable Σ (j_natural Γ P C D) ->
  Forall (display_derivable Σ) (natural_data_displays Γ D).
Proof.
  intros registry checked. inversion checked as [J ps row premises]; subst.
  inversion row; subst.
  match goal with valid : displayed_natural _ _ _ |- _ =>
    destruct valid as
      [vis maps sources target | sources d F G vis g h S fixed left right signs sign_left sign_right ends]
  end.
  - constructor.
  - cbn [natural_data_ok natural_families] in premises.
    apply Forall_app in premises as [families totals].
    unfold families_ok in families. cbn [natural_families] in families.
    rewrite flat_map_app in families.
    apply Forall_app in families as [left_parts right_parts].
    apply Forall_app in totals as [source_terms totals].
    cbn [natural_data_displays]. apply Forall_app. split.
    + rewrite Forall_map in source_terms |- *.
      eapply Forall_impl; [|exact source_terms]. intros t typed. now exists star.
    + apply Forall_app. split.
      * exact (motive_value_displays_formed Σ Γ vis S F registry left (Forall_inv totals) left_parts).
      * exact (motive_value_displays_formed Σ Γ vis S G registry right
          (Forall_inv (Forall_inv_tail totals)) right_parts).
Qed.
