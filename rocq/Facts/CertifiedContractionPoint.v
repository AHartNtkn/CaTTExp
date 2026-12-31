From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import CertifiedLiftRow CertifiedMorphismRow ContextIndex Equality LiftRenaming
  MorphismContractionComputation OrderedChecker OrderedDecision OrderedFastPath OrderedSchedule
  PlacementDepthComplete SharedArgumentSubstitution.

Definition prepared_contraction_rows Γ E row suffix : Prop :=
  exists previous width types,
    prepare_contraction Γ E = Some (previous, width, types, row, suffix).

Definition contraction_point_judgment Γ row suffix (j : nat) :=
  let points := suffix j in
  j_tm Γ (hd (var 0) points) (shared_sub_ty (tl points) (row j)).

Local Lemma checked_lift_infers Σ Γ P s i ps inferred :
  OrderedFastPath.shared_rule_tm Σ Γ (lft P s i) = Some (ps, inferred) ->
  inferred = lift_result_type P s i.
Proof.
  rewrite OrderedFastPath.shared_rule_tm_eq, LiftRenaming.lift_row.
  destruct (i <? sg_mor P); now inversion 1.
Qed.

(* The placement and index tests certify the expected type from the same
   preparation that produces the point. The ordinary term rule still supplies
   the actual inferred type and all premises for the normal scheduler. *)
Definition check_contraction_point_stage Σ first_last_b any_b displayed_b fuel Γ E row suffix j
    (_ : prepared_contraction_rows Γ E row suffix) :=
  let ordinary _ :=
    OrderedFastPath.check_ordered_stage Σ first_last_b any_b displayed_b fuel
      (contraction_point_judgment Γ row suffix j) in
  let run t ps inferred :=
    let rule_row := OrderedFastPath.concrete_row Σ first_last_b any_b displayed_b in
    fst (snd (OrderedFastPath.check_scheduled_precomputed_at rule_row
      OrderedFastPath.context_first_schedule OrderedFastPath.concrete_context_move
      fuel (j_tm Γ t inferred, 0) ps)) in
  match fuel with
  | 0 => out_of_fuel
  | S _ =>
      match E with
      | eLift P s =>
          if first_or_last_depth_b P && (j <? sg_mor P) then
            let t := lft P s (sg_mor P - S j) in
            match OrderedFastPath.shared_rule_tm Σ Γ t with
            | Some (ps, inferred) => run t ps inferred
            | None => ordinary tt
            end
          else ordinary tt
      | eMor (Sg d es as P) s =>
          if any_signature_depth_b P && (j <? total mor_size es) then
            let t := hd (var 0) (suffix j) in
            match prepared_mor_point_rule Γ d es s t j with
            | Some (ps, inferred) => run t ps inferred
            | None => ordinary tt
            end
          else ordinary tt
      | _ => ordinary tt
      end
  end.

Theorem check_contraction_point_stage_exact Σ first_last_b any_b displayed_b fuel Γ E row suffix j
    (prepared : prepared_contraction_rows Γ E row suffix) :
  check_contraction_point_stage Σ first_last_b any_b displayed_b fuel Γ E row suffix j prepared =
  OrderedFastPath.check_ordered_stage Σ first_last_b any_b displayed_b fuel
    (contraction_point_judgment Γ row suffix j).
Proof.
  destruct prepared as (previous & width & types & prepared).
  destruct fuel as [|fuel].
  - unfold OrderedFastPath.check_ordered_stage, OrderedFastPath.check_scheduled_fast_at.
    now destruct intern_context_prefix.
  - destruct E as [|P s|[d es] s| |]; try reflexivity.
    + cbn [check_contraction_point_stage].
      destruct (first_or_last_depth_b P && (j <? sg_mor P)) eqn:certified; [|reflexivity].
      apply Bool.andb_true_iff in certified as [placement bound].
      apply first_or_last_depth_b_spec in placement.
      apply Nat.ltb_lt in bound.
      unfold contraction_point_judgment.
      destruct (instantiated_prepared_lift_row Γ P s previous width types row suffix j
        prepared placement bound) as [selected wanted].
      destruct (OrderedFastPath.shared_rule_tm Σ Γ (lft P s (sg_mor P - S j)))
        as [[ps inferred]|] eqn:actual; [|reflexivity].
      rewrite selected. cbn [hd tl]. rewrite wanted.
      rewrite <- (checked_lift_infers _ _ _ _ _ _ _ actual).
      unfold OrderedFastPath.check_ordered_stage.
      apply OrderedFastPath.check_scheduled_precomputed_eq; [reflexivity|].
      cbn [fst]. unfold OrderedFastPath.concrete_row, OrderedFastPath.context_first_row,
        OrderedFastPath.shared_ordered_row.
      now rewrite actual, (Logic.proj2 (eqty_eq inferred inferred) eq_refl).
    + cbn [check_contraction_point_stage].
      destruct (any_signature_depth_b (Sg d es) && (j <? total mor_size es)) eqn:certified;
        [|reflexivity].
      apply Bool.andb_true_iff in certified as [placement bound].
      apply any_signature_depth_b_spec in placement.
      apply Nat.ltb_lt in bound.
      destruct (prepared_mor_point_rule Γ d es s (hd (var 0) (suffix j)) j) as [[ps inferred]|] eqn:selected;
        [|reflexivity].
      destruct (prepared_mor_point_rule_exact Σ Γ d es s row suffix j ps inferred
        (ex_intro _ previous (ex_intro _ width (ex_intro _ types prepared)))
        placement bound selected) as [actual wanted].
      unfold contraction_point_judgment. rewrite <- wanted.
      unfold OrderedFastPath.check_ordered_stage.
      apply OrderedFastPath.check_scheduled_precomputed_eq; [reflexivity|].
      cbn [fst]. unfold OrderedFastPath.concrete_row, OrderedFastPath.context_first_row,
        OrderedFastPath.shared_ordered_row.
      now rewrite OrderedFastPath.shared_rule_tm_eq, actual, (Logic.proj2 (eqty_eq inferred inferred) eq_refl).
Qed.

Definition check_contraction_point Σ first_last_b any_b displayed_b Γ E row suffix j
    (prepared : prepared_contraction_rows Γ E row suffix) :=
  match check_contraction_point_stage Σ first_last_b any_b displayed_b
      OrderedFastPath.ordered_fast_depth Γ E row suffix j prepared with
  | out_of_fuel =>
      check_ordered Σ first_last_b any_b displayed_b (contraction_point_judgment Γ row suffix j)
  | verdict => verdict
  end.

Theorem check_contraction_point_exact Σ first_last_b any_b displayed_b Γ E row suffix j
    (prepared : prepared_contraction_rows Γ E row suffix) :
  check_contraction_point Σ first_last_b any_b displayed_b Γ E row suffix j prepared =
  OrderedFastPath.check_ordered_fast Σ first_last_b any_b displayed_b
    (contraction_point_judgment Γ row suffix j).
Proof.
  unfold check_contraction_point, OrderedFastPath.check_ordered_fast,
    OrderedFastPath.check_ordered_with_fast_depth.
  now rewrite check_contraction_point_stage_exact.
Qed.
