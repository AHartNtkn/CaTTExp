(* The canonical lift component at a field over a carrier cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierSourceFormation ConeSubstitution FieldMorphismComputation JudgmentPresentations LiftRenaming
  MorphismPrefixFormation PullbackMorphismFormation TermFormation.
Import ListNotations.

Local Definition fields (types : list ty) := map (fun A => field A [Some 1]) types.

Local Lemma mor_type_drop_fields newer tail source target h i :
  i < total mor_size tail ->
  mor_ty Last (fields newer ++ tail) i source target h (one_mor Last (fields newer ++ tail) source) =
  mor_ty Last tail i (skipn (length newer) source) (skipn (length newer) target) h
    (one_mor Last tail (skipn (length newer) source)).
Proof.
  revert source target. induction newer as [|A newer IH]; intros source target bound; [reflexivity|].
  change (mor_ty Last (field A [Some 1] :: (fields newer ++ tail)) i source target h
    (one_mor Last (field A [Some 1] :: (fields newer ++ tail)) source) =
    mor_ty Last tail i (skipn (S (length newer)) source) (skipn (S (length newer)) target) h
      (one_mor Last tail (skipn (S (length newer)) source))).
  assert (before : (total mor_size (fields newer ++ tail) <=? i) = false).
  {
    apply Nat.leb_gt.
    unfold fields; rewrite CarrierSourceFormation.total_app. lia.
  }
  cbn [mor_ty]. rewrite before, skipn_one_mor_entry.

  rewrite IH by exact bound.
  now rewrite !skipn_skipn, Nat.add_1_r.
Qed.

Lemma carrier_cone_lift_component_shape newer A later Z arguments x sigma incoming y tau i :
  length arguments = length newer ->
  length incoming = length newer ->
  carrier_cone (later ++ [carrier]) ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length sigma = S (total entry_size later) ->
  let tail := later ++ [carrier] in
  let P := Sg Last (fields newer ++ field A [Some 1] :: tail) in
  let source := arguments ++ x :: sigma in
  let h := lifts P source i in
  i = total mor_size tail ->
  gens P = incoming ++ y :: tau ->
  let precomposed := pre (last sigma (var 0)) (last h (var 0)) (Cel (view (A[^tau])) y) in
  lift_result_type P source i =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed).
Proof.
  intros args_width incoming_width cone maps sigma_width tail P source h index generated precomposed.
  change (mor_ty Last (fields newer ++ field A [Some 1] :: tail) i source (gens P) h
    (one_mor Last (fields newer ++ field A [Some 1] :: tail) source) =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed)).
  rewrite mor_type_drop_fields by (rewrite index; cbn [total mor_size]; lia).
  assert (src_drop : skipn (length newer) source = x :: sigma).
  { unfold source. rewrite <- args_width, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (tgt_drop : skipn (length newer) (gens P) = y :: tau).
  { rewrite generated, <- incoming_width, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite src_drop, tgt_drop.
  replace i with (total mor_size tail + 0) at 1 by lia.
  rewrite mor_type_at_entry_component.
  change (comp_at self_pull Last tail (atom_of A [Some 1]) sigma tau h
    (skipn (mor_size (field A [Some 1])) (one_mor Last (field A [Some 1] :: tail) (x :: sigma))) x y =
    eqT (ty_of (hom_of precomposed)) (carried_ (part_at P source (length tail)) (h ++ tau)) (term precomposed)).
  rewrite (skipn_one_mor_entry Last tail (field A [Some 1]) (x :: sigma)).
  apply (carrier_cone_morphism_comparison (fields newer) arguments later A Z x sigma y tau h);
    try assumption.
  - unfold fields. now rewrite length_map.
  - unfold h, tail in *. rewrite LiftRenaming.lifts_length, index, CarrierSourceFormation.total_app. cbn. lia.
Qed.

Lemma lift_component_from_carrier_typed Sigma Gamma P source A i :
  i < sg_mor P ->
  derivable Sigma (j_tm Gamma (lft P source 0) A) ->
  derivable Sigma (j_tm Gamma (lft P source i) (lift_result_type P source i)).
Proof.
  intros inside carrier_typed.
  apply term_derivation_iff in carrier_typed as (ps & computed & premises).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  rewrite LiftRenaming.lift_row in premises_eq.
  assert (carrier_inside : (0 <? sg_mor P) = true) by (apply Nat.ltb_lt; lia).
  rewrite carrier_inside in premises_eq. cbn [option_map fst] in premises_eq.
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact premises].
  rewrite LiftRenaming.lift_row. now rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside).
Qed.
