(* The chosen arrow with its checked Core and El annotations (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ElFamilyVariableTyping FullStarCoreBoundaries FullStarCoreChosenArrowPlacement
  FullStarCoreChosenArrowTyping FullStarCoreProductTyping ResultTypeFormation ResidualFormation SignatureScope.
Import ListNotations.

Theorem full_star_core_chosen_arrow_exists Σ Γ es hid Z i F :
  definitions_ok Σ ->
  placed FirstOnly [] hid (Some Z) (Sg First es) -> sliced hid Z [] es ->
  Forall (derivable Σ) (sg_ok Γ (Sg First es)) ->
  el_of es i = Some F ->
  exists chosen, full_star_core_chosen_arrow es i = Some chosen /\
    placed FirstOnly [] hid (Some Z) (Sg First chosen) /\ sliced hid Z [] chosen /\
    Forall (derivable Σ) (sg_ok Γ (Sg First chosen)).
Proof.
  intros checked placed_prefix slice derivations lookup.
  destruct (sliced_el_projection_present hid Z es i F slice lookup) as (p & C & projection).
  destruct (SignatureScope.el_family_shape es i F lookup) as (v & s & G & -> & width).
  inversion placed_prefix as [m hidden visible bz P placed_es full es_closed]; subst.
  destruct (projected_el_family_typed Σ Γ es i v s G p C (Forall_inv derivations) projection lookup)
    as (bound & _ & X_type & family & p_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p_type)) as p_formed.
  apply maps_formation_iff in p_formed as [_ [C_type _]].
  assert (present : exists chosen, full_star_core_chosen_arrow es i = Some chosen).
  { unfold full_star_core_chosen_arrow. rewrite projection, lookup.
    destruct (full_star_core_classifier_value _ _ _). eexists; reflexivity. }
  destruct present as [chosen selected].
  destruct (full_star_core_chosen_arrow_placed es hid Z i p C v s G chosen
    placed_es es_closed slice bound projection lookup selected) as [placed_chosen [sliced_chosen closed_chosen]].
  pose proof (full_star_core_chosen_arrow_context_formed Σ Γ es i p C v s G chosen
    checked width projection lookup selected C_type X_type p_type family) as context.
  assert (shape : Forall full_entry chosen /\ entry_premises Γ chosen = entry_premises Γ es).
  { unfold full_star_core_chosen_arrow in selected. rewrite projection, lookup in selected.
    destruct (full_star_core_classifier_value _ _ _). cbv beta iota zeta in selected.
    injection selected as <-. split; [now repeat constructor|reflexivity]. }
  destruct shape as [full_chosen same_premises].
  exists chosen. split; [exact selected|].
  split; [now apply placed_sg|split; [exact sliced_chosen|]].
  constructor; [exact context|].
  change (Forall (derivable Σ) (entry_premises Γ chosen)).
  rewrite same_premises. exact (Forall_inv_tail derivations).
Qed.
