(* Project the left cone of the actual pulled-back lift to the restricted old lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationPremiseTyping
  FibrationUnaryWhiskering PullbackFormation PullbackLiftTotalArrow ProductProjectionTyping
  PullbackChiFrame PullbackChiPrefixProjection FamilyPullbackLiftFields
  SelfPullCellCoherences SelfPullSupportingCoherences UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiLeftConeProjection ChiIdentityMaps ChiLeftRestriction ChiSourceChange FibrationCommaTyping.
Import ListNotations.

Local Strategy 1 [pre_lift_cell post_lift_cell pullback_chi_source_change].
Section LeftProjection.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition a := part_of G 2.
Local Definition o := part_of G 3.
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition V := comma v s U S q 0.
Local Definition T := comma v s E X p 0.
Local Definition h := pullback_comma_map v s E S X p t.
Local Definition a' := pullback_lift_target v s E S X p t a o.
Local Definition comparison := pullback_lift_target_to_total v s E S X p t a o.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition M := pulled_chi_restricted_left v s S X t G.
Local Definition W := gen L 0.
Local Definition u := gen L 1.
Local Definition y := gen L 2.
Local Definition lifted := thenm V T E h a.
Local Definition yE := thenm W U E y e.
Local Definition arrow := pullback_chi_left_cone_arrow v s U E V a' lifted e comparison W u y (gen L 3).

Definition pullback_chi_left_projection :=
  pullback_chi_left_cone_image v s U E V a' lifted e comparison W u y (gen L 3).

Lemma pullback_chi_left_projection_frame_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ U star) /\ derivable Σ (j_tm Γ E star) /\ derivable Σ (j_tm Γ V star) /\
  derivable Σ (j_tm Γ a' (mapT V U)) /\ derivable Σ (j_tm Γ lifted (mapT V E)) /\
  derivable Σ (j_tm Γ e (mapT U E)) /\
  derivable Σ (j_tm Γ comparison (eqm V E (thenm V U E a' e) lifted)).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as fields.
  pose proof (fields 0 ltac:(cbv; lia)) as Et.
  pose proof (fields 1 ltac:(cbv; lia)) as pt.
  pose proof (fields 2 ltac:(cbv; lia)) as atype.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & qt & target_type & _ & comparison_type).
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & _ & _ & _ & ht & _).
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked Et Xt pt) as (Tt & _).
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  pose proof (thenm_typed Σ Γ V T E h a Vt Tt Et ht atype) as ra.
  repeat split; assumption.
Qed.

Theorem pullback_chi_left_projection_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_projection (mapT W (gen M 0))).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed Σ Γ checked St Xt tt family)
    as (Ut & Et & Vt & target_type & ra & et & comparison_type).
  destruct (lax_comma_generators_typed Σ Γ v s V U a' checked Vt Ut target_type)
    as (Wt & ut & yt & mt).
  exact (pullback_chi_left_cone_image_typed v s U E V a' lifted e comparison W u y (gen L 3)
    Σ Γ checked Ut Et Vt target_type ra et comparison_type Wt ut yt mt).
Qed.
End LeftProjection.

Theorem pulled_chi_forward_typed Σ Γ variance s S X t G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X variance s G]) ->
  derivable Σ (j_tm Γ (pulled_chi_forward variance s S X t G)
    (mapT (gen (pulled_chi_left variance s S X t G) 0) (gen (pulled_chi_right variance s S X t G) 0))).
Proof.
  intros checked St Xt tt family.
  destruct (family_pullback_lift_fields_and_comparison_typed variance s S X t G Σ Γ
    checked Xt St tt family) as [fields _].
  pose proof (Forall_inv fields) as Ut.
  pose proof (Forall_inv (Forall_inv_tail fields)) as qt.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail fields))) as target_type.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail fields))))) as lift_type.
  destruct (lax_comma_generators_typed Σ Γ variance s (PullbackChiFrame.U S X t G) S (PullbackChiFrame.q S X t G)
    checked Ut St qt) as (Vt & ut & _).
  exact (chi_map_typed Σ Γ variance s (PullbackChiFrame.U S X t G) S (PullbackChiFrame.q S X t G)
    (PullbackChiFrame.V variance s S X t G) (PullbackChiFrame.u variance s S X t G)
    (PullbackChiFrame.target variance s S X t G) (PullbackChiFrame.lift variance s S X t G)
    checked Ut St qt Vt ut target_type lift_type).
Qed.
