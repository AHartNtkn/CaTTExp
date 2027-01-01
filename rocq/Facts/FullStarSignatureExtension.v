(* The full carrier declarations preserve the existing family premises. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FullStarDeclarations FullStarFillerComparison FullStarFillerPlacement
  FullStarSourceRecords.
Import ListNotations.

Theorem full_star_signature_from_checked_context Σ Γ es i v s G filled d :
  all_entries AnySignature [] [] None es -> closed es -> Forall full_entry es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None -> length G = fib_size ->
  full_star_chosen_entries es i = Some filled ->
  Forall (derivable Σ) (entry_premises Γ es) ->
  derivable Σ (j_ctx (sg_ctx filled ++ Γ)) ->
  any_signature (Sg d filled) /\ closed filled /\ Forall (derivable Σ) (sg_ok Γ (Sg d filled)).
Proof.
  intros placed es_closed full lookup no_proj width selected premises context.
  destruct (full_star_chosen_entries_placed es i v s G filled
    placed es_closed lookup no_proj width selected) as [filled_placed filled_closed].
  assert (rest : Forall full_entry filled /\ entry_premises Γ filled = entry_premises Γ es).
  { unfold full_star_chosen_entries in selected. rewrite lookup in selected.
    destruct (full_star_chosen_arrow es i) as [chosen|] eqn:arrow; [|discriminate].
    injection selected as <-.
    unfold full_star_chosen_arrow in arrow. rewrite lookup in arrow.
    cbv beta iota zeta delta [family_sign] in arrow.
    lazymatch type of arrow with
    | context[full_star_classifier_value ?P ?X ?F] => destruct (full_star_classifier_value P X F)
    end.
    cbv beta iota zeta in arrow. injection arrow as <-.
    unfold full_star_chosen_filler. cbv beta iota zeta.
    destruct (full_star_filler_value v s G (var i) 3 (var 2) (var 1) (var 0)).
    cbv beta iota zeta.
    split; [repeat (apply Forall_cons; [exact I|]); exact full|reflexivity]. }
  destruct rest as [filled_full same].
  split.
  - unfold any_signature. cbn [entries]. split; [now left|].
    destruct filled; [exact I|now inversion filled_full].
  - split; [exact filled_closed|].
    unfold sg_ok. cbn [entries]. constructor; [exact context|now rewrite same].
Qed.
