(* A left-cone carrier lift preserves its two map coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations LiftCarrierFormation SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftInverse ChiSourceChange LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Section Coordinates.
Context (variance : sign) (side : side) (E T u : tm).
Local Abbreviation L := (Lsg variance side T E u).
Local Definition frame := sg_ctx (entries L).
Local Definition target (first : bool) := if first then T else E.
Local Definition coordinate (first : bool) := if first then v 2 else v 1.
Local Definition projection (first : bool) := if first then gen L 1 else gen L 2.
Local Definition point (first : bool) (t z : tm) := if first then t else z.

Local Lemma coordinate_frame_typed Sigma Gamma first :
  derivable Sigma (j_ctx (frame ++ Gamma)) ->
  derivable Sigma (j_tm (frame ++ Gamma) (coordinate first) (mapT (v 3) (wk 4 (target first)))).
Proof.
  intro context. destruct first; cbn [coordinate target].
  - replace (wk 4 T) with (wk 3 (wk 1 T)) by now rewrite wk_add.
    change (derivable Sigma (j_tm (frame ++ Gamma) (v 2) (wk_ty 3 (mapT (v 0) (wk 1 T))))).
    apply variable_derivable; [exact context|]. unfold frame. now rewrite ChiSourceChange.left_chi_shape.
  - replace (wk 4 E) with (wk 2 (wk 2 E)) by now rewrite wk_add.
    change (derivable Sigma (j_tm (frame ++ Gamma) (v 1) (wk_ty 2 (mapT (v 1) (wk 2 E))))).
    apply variable_derivable; [exact context|]. unfold frame. now rewrite ChiSourceChange.left_chi_shape.
Qed.

Definition left_coordinate_beta first W t z m :=
  let args := [m; z; t; W] in natural_last_map L args (gens L) (lifts L args 4) (target first) (coordinate first).

Theorem left_coordinate_beta_typed Sigma Gamma first W t z m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma (target first) star) ->
  signature_over Sigma Gamma Last (entries L) ->
  derivable Sigma (j_args Gamma [m; z; t; W] frame) ->
  derivable Sigma (j_tm Gamma (left_coordinate_beta first W t z m)
    (eqm W (target first) (thenm W (gen L 0) (target first) (lft L [m; z; t; W] 0) (projection first))
      (point first t z))).
Proof.
  intros registry target_type signature fields.
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m fields) as (_ & t_type & z_type & _).
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries L)) signature) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as context.
  pose proof (coordinate_frame_typed Sigma Gamma first context) as relative.
  pose proof (ChiLeftInverse.left_carrier_shape variance side E T u) as shape.
  unfold identity_chi_left in shape.
  assert (width : sg_size L = 4) by (rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor_width : sg_mor L = 4) by (rewrite ChiSourceChange.left_chi_shape; reflexivity).
  set (args := [m; z; t; W]).
  pose proof (last_relative_map_naturality (ChiLeftInverse.left_fields variance side E T u) Sigma Gamma args
    (target first) (coordinate first) registry) as natural.
  cbv zeta in natural. rewrite shape, width, mor_width in natural.
  assert (point_type : derivable Sigma (j_tm Gamma ((coordinate first)[! args]) (mapT W (target first))))
    by (destruct first; assumption).
  pose proof (natural (identity_chi_left_operations variance side E T u) signature fields target_type point_type relative) as beta.
  assert (generators : gens L = [gen L 3; gen L 2; gen L 1; gen L 0]) by (unfold gens; now rewrite width).
  rewrite generators in beta. unfold args in beta.
  unfold left_coordinate_beta. cbv zeta. rewrite generators.
  now destruct first.
Qed.
Theorem left_lift_coordinate_pair_typed Sigma Gamma W t z m :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma (lft L [m; z; t; W] 0) (mapT W (gen L 0))) ->
  derivable Sigma (j_tm Gamma (left_coordinate_beta true W t z m)
    (eqm W T (thenm W (gen L 0) T (lft L [m; z; t; W] 0) (gen L 1)) t)) /\
  derivable Sigma (j_tm Gamma (left_coordinate_beta false W t z m)
    (eqm W E (thenm W (gen L 0) E (lft L [m; z; t; W] 0) (gen L 2)) z)).
Proof.
  intros registry T_type E_type lift.
  apply term_derivation_iff in lift as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & signature & args).
  exact (conj (left_coordinate_beta_typed Sigma Gamma true W t z m registry T_type signature args)
    (left_coordinate_beta_typed Sigma Gamma false W t z m registry E_type signature args)).
Qed.
End Coordinates.
