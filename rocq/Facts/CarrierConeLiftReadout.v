(* The canonical lift component at a field over a carrier cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierSourceFormation ConePartsSubstitution ConeSubstitution FieldMorphismComputation JudgmentPresentations LiftRenaming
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

Local Lemma carrier_field_morphism_comparison newer arguments later A Z x σ y τ h :
  length arguments = length newer ->
  cone_ones (later ++ [carrier]) σ = one_mor Last (later ++ [carrier]) σ ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  length σ = S (total entry_size later) ->
  length h = S (total mor_size later) ->
  let es := later ++ [carrier] in
  let P := Sg Last (newer ++ field A [Some 1] :: es) in
  let H := pre (last σ (var 0)) (last h (var 0)) (Cel (view (A[^ τ])) y) in
  comp_at self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) x y =
  eqT (ty_of (hom_of H)) (carried_ (part_at P (arguments ++ x :: σ) (length es)) (h ++ τ)) (term H).
Proof.
  intros arguments_size shape base σ_size h_size es P H.
  unfold comp_at. unfold P.
  rewrite part_at_from_suffix by exact arguments_size.
  assert (along_eq : along self_pull Last es (atom_of A [Some 1]) σ τ h (one_mor Last es σ) y = H).
  { now apply along_from_carrier with (Z := Z). }
  rewrite along_eq. f_equal.
  assert (σ_width : length σ = total entry_size es).
  { unfold es. rewrite carrier_signature_width. cbn [entry_size]. lia. }
  unfold part_at.
  change (length (entries (Sg Last (field A [Some 1] :: es)))) with (S (length es)).
  replace (S (length es) - length es) with 1 by lia.
  cbn [entries Nat.sub nth skipn carried_].
  fold es in shape.
  rewrite shape.
  assert (atom : atom_of A [Some 1] = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold atom_of, inputs. now rewrite base. }
  rewrite atom.
  exact (PullbackMorphismFormation.unary_carried_self self_pull no_self es A (var (total entry_size later)) (Some 1) σ τ h x).
Qed.

Lemma carrier_field_lift_component_shape newer A later Z arguments x sigma incoming y tau i :
  length arguments = length newer ->
  length incoming = length newer ->
  cone_ones (later ++ [carrier]) sigma = one_mor Last (later ++ [carrier]) sigma ->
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
  apply (carrier_field_morphism_comparison (fields newer) arguments later A Z x sigma y tau h);
    try assumption.
  - unfold fields. now rewrite length_map.
  - unfold h, tail in *. rewrite LiftRenaming.lifts_length, index, CarrierSourceFormation.total_app. cbn. lia.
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
  intros args_width incoming_width cone maps sigma_width.
  apply (carrier_field_lift_component_shape newer A later Z); try assumption.
  apply cone_ones_is_identity; [exact cone|].
  rewrite carrier_signature_width. cbn [entry_size]. lia.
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
