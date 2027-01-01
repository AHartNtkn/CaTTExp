(* Use the same inverse triangle to read both coordinates of the total-side inverse. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FibrationPremiseTyping FibrationUnaryWhiskering
  InverseReadback Presupposition ProductProjectionTyping PullbackChiFrame ResidualFormation ResultTypeFormation TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiBaseTrianglePostcomposition ChiConeStructures ChiForwardNaturality ChiIdentityMaps ChiRestrictionCoordinates
  ChiRightRestrictionTotalCoordinate FamilyChiLeftRestriction FibrationCommaTyping PullbackChiInverseTotal
  PullbackChiInverseTotalTriangle PullbackChiRightProjection PullbackChiRightReadback.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section Coordinates.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (first : bool).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition C := if first then V else E.
Local Definition L := pulled_chi_restricted_left v s S X t G.
Local Definition R := pulled_chi_restricted_right v s S X t G.
Local Definition J := gen L 0.
Local Definition H := gen R 0.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition zE := PullbackChiRightProjection.zE v s S X t G.
Local Definition uE := PullbackChiRightProjection.uE v s S X t G.
Local Definition aE := PullbackChiRightProjection.aE v s S X t G.
Local Definition ellE := PullbackChiRightProjection.ellE v s S X t G.
Local Definition inv := pullback_chi_inverse_total v s S X t G.
Local Definition chi_E := family_restricted_chi v s S X t G.
Local Definition projected := pullback_chi_right_projection v s S X t G.
Local Definition j := if first then 1 else 2.
Local Definition piR := gen R j.
Local Definition piL := gen L j.
Local Definition intended := if first then h else zE.
Local Definition args := chi_arguments v s E X p V uE aE ellE.
Local Definition betaL :=
  if first then chi_first_coordinate v s E X p V uE aE ellE
  else right_total_beta v s E X p V uE aE ellE J (gen L 1) (gen L 2)
    (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)).
Local Definition betaR :=
  if first then pullback_chi_right_comma_readback v s S X t G
  else pullback_chi_right_total_readback v s S X t G.

Definition pullback_chi_inverse_triangle_coordinate :=
  chi_base_triangle_pasting W J H C inv chi_E projected piR piL intended
    (pullback_chi_inverse_total_triangle v s S X t G) betaL betaR.

Local Lemma inverse_triangle_coordinate_data_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ J star) /\
  derivable Σ (j_tm Γ H star) /\
  derivable Σ (j_tm Γ C star) /\
  derivable Σ (j_tm Γ inv (mapT W J)) /\
  derivable Σ (j_tm Γ chi_E (mapT J H)) /\
  derivable Σ (j_tm Γ projected (mapT W H)) /\
  derivable Σ (j_tm Γ piR (mapT H C)) /\
  derivable Σ (j_tm Γ piL (mapT J C)) /\
  derivable Σ (j_tm Γ intended (mapT W C)) /\
  derivable Σ (j_tm Γ (pullback_chi_inverse_total_triangle v s S X t G) (eqm W H (thenm W J H inv chi_E) projected)) /\
  derivable Σ (j_tm Γ betaL (eqm J C (thenm J H C chi_E piR) piL)) /\
  derivable Σ (j_tm Γ betaR (eqm W C (thenm W H C projected piR) intended)).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as atype.
  pose proof (field 4 ltac:(cbv; lia)) as ellt.
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & _ & _).
  destruct (lax_comma_generators_typed Σ Γ v s E X p checked Et Xt pt) as (_ & ut & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t ut) as uEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t atype) as aEt.
  pose proof (pre_lift_cell_typed _ _ v s _ _ _ _ _ _ _ checked Vt Tt Et h0t ut atype ellt) as ellEt.
  destruct (chi_right_structure Σ Γ v s E X p V uE aE ellE checked Et Xt pt Vt uEt aEt ellEt)
    as [signed supplied].
  assert (bl : derivable Σ (j_tm Γ betaL (eqm J C (thenm J H C chi_E piR) piL))).
  { unfold betaL, piR, piL, j, C. destruct first.
    - exact (chi_first_coordinate_typed v s E X p V uE aE ellE Σ Γ Vt checked signed supplied).
    - exact (right_total_beta_typed v s E X p V uE aE ellE Σ Γ J (gen L 1) (gen L 2)
        (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) checked Et signed supplied). }
  destruct (pullback_chi_right_readback_typed v s S X t G Σ Γ checked St Xt tt family) as [rb1 rb2].
  assert (br : derivable Σ (j_tm Γ betaR (eqm W C (thenm W H C projected piR) intended)))
    by (unfold betaR, piR, j, C, intended; destruct first; assumption).
  pose proof (pullback_chi_inverse_total_triangle_typed v s S X t G Σ Γ checked St Xt tt family) as tr.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tr)) as tr_form.
  apply typed_cell_endpoints in tr_form as [_ projected_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projected_t))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as inv_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked inv_t))) as (_ & Jt & _).
  pose proof (chi_map_typed Σ Γ v s E X p V uE aE ellE checked Et Xt pt Vt uEt aEt ellEt) as chi_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked bl)) as bl_form.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked br)) as br_form.
  apply typed_cell_endpoints in bl_form as [_ piL_t].
  apply typed_cell_endpoints in br_form as [_ intended_t].
  pose proof (generated_structure_typed Σ Γ Last (entries R) signed) as all_args.
  change (derivable Σ (j_args Γ (gens R) (sg_ctx (entries R)))) in all_args.
  destruct (ChiRightRestrictionNaturality.right_cone_widths v s E X p V uE aE ellE) as [width _].
  change (sg_size R = 6) in width.
  assert (rows : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0])
    by (unfold gens; now rewrite width).
  rewrite rows in all_args.
  destruct (ChiRightRestrictionPoint.read_right_cone Σ Γ v s E X p V uE aE ellE H
    (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5) all_args) as (left & _).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ v s E V uE H (gen R 1) (gen R 2) (gen R 3) left)
    as (_ & first_t & second_t & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (piR_t : derivable Σ (j_tm Γ piR (mapT H C))) by (unfold piR, j, C; destruct first; assumption).
  repeat first [assumption | split].
Qed.

Theorem pullback_chi_inverse_triangle_coordinate_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_triangle_coordinate (eqm W C (thenm W J C inv piL) intended)).
Proof.
  intros checked St Xt tt family.
  destruct (inverse_triangle_coordinate_data_typed Σ Γ checked St Xt tt family)
    as (Wt & Jt & Ht & Ct & inv_t & chi_t & projected_t & piR_t & piL_t & intended_t & tr & bl & br).
  exact (chi_base_triangle_pasting_typed W J H C inv chi_E projected piR piL intended _ _ _
    Σ Γ checked Wt Jt Ht Ct inv_t chi_t projected_t piR_t piL_t intended_t tr bl br).
Qed.
End Coordinates.

Section Posting.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).

Local Definition posting_W := W v s S X t G.
Local Definition posting_J := J v s S X t G.
Local Definition posting_H := H v s S X t G.
Local Definition posting_E := part_of G 0.
Local Definition posting_p := part_of G 1.
Local Definition at_source := piL v s S X t G false.
Local Definition at_right := piR v s S X t G false.
Local Definition at_target := intended v s S X t G false.

Definition pullback_chi_inverse_triangle_coordinate_posting :=
  chi_base_triangle_postcomposition posting_W posting_J posting_H posting_E X
    (inv v s S X t G) (chi_E v s S X t G) (projected v s S X t G) at_right at_source at_target posting_p
    (pullback_chi_inverse_total_triangle v s S X t G) (betaL v s S X t G false) (betaR v s S X t G false).

Definition pullback_chi_inverse_triangle_coordinate_posting_type :=
  chi_base_triangle_postcomposition_type posting_W posting_J posting_H posting_E X
    (inv v s S X t G) (chi_E v s S X t G) (projected v s S X t G) at_right at_source at_target posting_p
    (pullback_chi_inverse_total_triangle v s S X t G) (betaL v s S X t G false) (betaR v s S X t G false).

Theorem pullback_chi_inverse_triangle_coordinate_posting_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_triangle_coordinate_posting pullback_chi_inverse_triangle_coordinate_posting_type) /\
  derivable Σ (j_tm Γ (piL v s S X t G false) (mapT (J v s S X t G) (part_of G 0))).
Proof.
  intros checked St Xt tt family.
  destruct (inverse_triangle_coordinate_data_typed v s S X t G false Σ Γ checked St Xt tt family)
    as (Wt & Jt & Ht & Ct & inv_t & chi_t & projected_t & piR_t & piL_t & intended_t & tr & bl & br).
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(cbv; lia)) as pt.
  split; [|exact piL_t].
  exact (chi_base_triangle_postcomposition_typed Σ Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Wt Jt Ht Ct Xt inv_t chi_t projected_t piR_t piL_t intended_t pt tr bl br).
Qed.
End Posting.
