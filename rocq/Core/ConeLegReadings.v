(* Compare the two ordinary readings of leg comparisons for comma
   cones and pullback cones. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.Desc
  Core.Structures Core.StructureNames Core.PointMorphisms Core.ConstantTargets.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Section Leg.
Variable signature : Ctx K.
Variable right : bool.
Local Definition i := if right then 7 else 6.
Local Definition target_index := if right then 3 else 0.
Local Definition n := S i.
Local Definition entries := n - 5.
Local Definition E := Brep.take n signature.
Local Definition E0 := Brep.take i E.
Definition leg_morphism_context_for := ncx st cell bare_same (@multimap Empty_set) 5 E n.
Local Definition params := Row 0 5.
Local Definition source := Row 5 entries.
Local Definition target := Row n entries.
Local Definition morphism := Row (n + entries) entries.
Local Definition H : Ty K := ob 5 target_index.
Local Definition codomain := v target_index.
Local Definition selected := v i.
Local Definition t := opP (v 5) (mp (v 5) codomain selected).
Local Definition op := nat_head st cell bare_same (@multimap Empty_set) 5 E i H.
Local Definition original_index := usual_index st cell bare_same (@multimap Empty_set) 5 E i H.
Local Definition op_beta := former (st (mk_st s_nat_beta true 5 0)) op (sub_extend (ids i) t).
Local Definition moved_identity := former (st (mk_st s_nat true 5 0)) op
  (sub_extend (one_sub st cell bare_same (@multimap Empty_set) 5 E i) t).
Local Definition op_unit :=
  trans_eq cell (v 5) codomain moved_identity t selected op_beta
    (unit_swap cell true false (v 5) codomain selected).
Local Definition lhs_of_comparison := former (st (mk_st s_nat true 5 0)) op
  (subs (params ++ firstn (entries - 1) source ++ firstn (entries - 1) target ++ firstn (entries - 1) morphism ++ [t])).
Local Definition comparison_type := eqv H lhs_of_comparison selected.
Local Definition standard := former (st (mk_st s_nat true 5 0)) original_index
  (sub_extend (ids (n + 2 * entries)) op_unit).
Local Definition constant_proof :=
  constant st 5 E0 H (params ++ firstn (entries - 1) source) (firstn (entries - 1) target) (firstn (entries - 1) morphism) t.
Local Definition described := trans_eq cell (v 5) codomain lhs_of_comparison t selected
  constant_proof (pf (one_l cell (mp (v 5) codomain selected))).
Local Definition motive := eqv comparison_type standard described.

Local Definition ones := one_sub st cell bare_same (@multimap Empty_set) 5 E n.
Local Definition standard_beta := former (st (mk_st s_nat_beta true 5 0)) original_index
  (sub_extend (ids n) op_unit).
Local Definition constant_beta := former (st (mk_st s_nat_beta true 5 0))
  (over_frame E0 H (constant_C st 5 E0 H))
  (subs (params ++ firstn (entries - 1) source ++ [t; op_beta])).
Local Definition center :=
  let H0 := ob 0 1 in
  let P := eqv H0 (v 2) (v 3) in
  let Q := eqv H0 (v 2) (v 4) in
  let R := eqv H0 (v 3) (v 4) in
  let middle i := trans_eq cell (v 0) (v 1) (v 2) (v 3) (v 4) (v i) (v 6) in
  FibData.under cell
    [star; star; H0; H0; H0; P; R; P; eqv P (v 7) (v 5); Q; eqv Q (v 9) (middle 5)]
    Q (v 9) (middle 7)
    [v 5; codomain; moved_identity; t; selected; op_beta; pf (one_l cell (mp (v 5) codomain selected));
     subst_tm constant_proof ones; constant_beta; subst_tm standard ones; standard_beta].
Local Definition compare_comparisons := former (st (mk_st s_nat true 5 0)) (d_ctx E [] (d_ty motive d_nil))
  (sub_extend (ids (n + 2 * entries)) center).
Local Definition usual := usual_cell st cell bare_same (@multimap Empty_set) 5 E i H
  (ids n) (tsub 5 n) (hv 5 n) (hv 5 n).
Local Definition displayed := usual_op 5 E i params source target morphism codomain.
Local Definition v_join i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Local Definition join_legs :=
  let H0 := ob 0 1 in
  let F := v_join 2 4 6 in let C := v_join 2 3 7 in let U := v_join 3 4 8 in
  let L := v_join 2 5 9 in
  FibData.under cell [star; star; H0; H0; H0; H0; eq_ty F; eq_ty C; eq_ty U; eq_ty L;
    eqv (eq_ty F) (pf F) (trans_eq cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8))]
    (eq_ty (v_join 4 5 0))
    (back_eq cell (v 0) (v 1) (v 4) (v 2) (v 5) (v 6) (v 9))
    (pf (path cell (turn cell U) [turn cell C; L]))
    [v 5; codomain; lhs_of_comparison; t; selected; rhs displayed; standard; constant_proof;
     pf (one_l cell (mp (v 5) codomain selected)); v (n + 2 * entries - 1); compare_comparisons].
Definition leg_readings_comparison_for := join_legs.
Definition leg_morphism_comparison_type_for := eqv (eq_ty displayed) usual (pf displayed).
End Leg.

Definition leg_morphism_context := leg_morphism_context_for (pull_sig (K := K)).
Definition leg_readings_comparison := leg_readings_comparison_for (pull_sig (K := K)).
Definition leg_morphism_comparison_type := leg_morphism_comparison_type_for (pull_sig (K := K)).

Theorem leg_readings_comparison_ok right :
  ok_tm K bare_kernel (leg_morphism_context right) (leg_readings_comparison right)
    (leg_morphism_comparison_type right).
Proof. destruct right; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions leg_readings_comparison_ok.

Definition cone_signature (directed : bool) :=
  if directed then ext_sig true (K := K) else pull_sig (K := K).
Local Definition index directed := sig_ix (cone_signature directed).
Local Definition generators directed := gen_sub st false 5 (index directed) (cone_signature directed).
Local Definition lift_component directed k :=
  at_head st (if Nat.eqb k 5 then s_lift else s_lift_cell) false 5 k (index directed) (ids 9).
Local Definition lift_arguments directed right :=
  let selected := seq 5 (entries right) in
  subs (Row 0 (n right) ++ map (sub_lookup (generators directed)) selected ++ map (lift_component directed) selected).
Local Lemma lift_arguments_ok directed right :
  ok_sub K bare_kernel (cone_signature directed) (lift_arguments directed right) (leg_morphism_context right).
Proof.
  destruct directed, right; apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)); vm_compute; reflexivity.
Qed.

Definition cone_lift_leg_agreement directed right :=
  subst_tm (leg_readings_comparison right) (lift_arguments directed right).
Local Definition displayed_lift_leg directed right :=
  pf (lk 5 (cone_signature directed) (Row 0 5) (Row 5 4) (i right) (codomain right)).
Local Definition standard_lift_leg directed right :=
  usual_lift_cell st cell bare_same (@multimap Empty_set) false 5 (i right) (index directed).
Local Definition projection_type directed right :=
  let cod := codomain right in
  eqv (hom (v 5) cod) (selected right)
    (comp (v 5) (sub_lookup (generators directed) 5) (lift_component directed 5)
      cod (sub_lookup (generators directed) (i right))).

Theorem cone_lift_leg_agreement_ok directed right :
  ok_tm K bare_kernel (cone_signature directed) (cone_lift_leg_agreement directed right)
    (eqv (projection_type directed right) (standard_lift_leg directed right) (displayed_lift_leg directed right)).
Proof.
  destruct directed, right.
  - exact (tm_subst K bare_kernel _ _ _ (lift_arguments_ok true true) eq_refl _ _ (leg_readings_comparison_ok true)).
  - exact (tm_subst K bare_kernel _ _ _ (lift_arguments_ok true false) eq_refl _ _ (leg_readings_comparison_ok false)).
  - exact (tm_subst K bare_kernel _ _ _ (lift_arguments_ok false true) eq_refl _ _ (leg_readings_comparison_ok true)).
  - exact (tm_subst K bare_kernel _ _ _ (lift_arguments_ok false false) eq_refl _ _ (leg_readings_comparison_ok false)).
Qed.

Print Assumptions cone_lift_leg_agreement_ok.
