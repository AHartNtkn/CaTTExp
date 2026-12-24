(* Convert the compatibility of a pullback lift back to a directed
   comma cone and reconstruct the identity on the comma object. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.Desc Core.LastLifts Core.Subst
  Core.Structures Core.StructureNames Core.GroupoidPullback Core.GroupoidFibrations
  Core.PointMorphisms Core.ArrowOfPath Core.CocartesianForm.
From CaTTExp Require Core.PullLifts.
From CaTTExp Require Import Core.CommaRawMorphism Core.ArrowOfCarriedPath.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation G := groupoid_span_context.
Local Definition span := [A; B; f; R; u].
Local Definition P := pull st A B f R u.
Local Definition E := ext_head st true A B f R u.
Local Definition e := p_up st A B f R u.
Local Definition r := p_down st A B f R u.
Local Definition rho := p_cell st A B f R u.
Local Definition rho_left := comp P A e B f.
Local Definition rho_right := comp P R r B u.
Local Definition rho_arrow := arrow_of cell (hom P B) rho_left rho_right rho.
Local Definition S := ext_sig true (K := K).
Local Definition idx := sig_ix S.
Local Definition entry i := at_head st s_gen false 5 i idx (subs span).
Local Definition left := entry 6.
Local Definition right := entry 7.
Local Definition gamma := entry 8.
Local Definition gamma_left := comp E A left B f.
Local Definition gamma_right := comp E R right B u.
Local Definition conversion_args := subs [B; v 5; v 6; E; gamma_left; gamma_right; gamma].
Local Definition pi := subst_tm phi_bar conversion_args.
Local Definition pi_path := eqn E B gamma_left gamma_right pi.
Local Definition rho_path := eqn P B rho_left rho_right rho.
Local Definition p := mp E P comma_to_pullback.
Local Definition q := mp P E pullback_to_comma.
Local Definition left_change := lk 5 PullLifts.PS span [E; left; right; pi] 6 A.
Local Definition right_change := lk 5 PullLifts.PS span [E; left; right; pi] 7 R.
Local Definition a := side A B f p left_change (mp P A e).
Local Definition b := side R B u p right_change (mp P R r).
Local Definition target_path := buq p rho_path.
Local Definition projection_compatibility := PullLifts.lift_agree span [E; left; right; pi].
Local Definition solved_args := l4 pi_path a b target_path ++ [projection_compatibility].
Local Definition carried_path := cv E B gamma_left gamma_right pi (rhs a) (pf a) (rhs b) (pf b).
Local Definition path_comparison := unsolve solved_args.

Local Definition carries_args :=
  subs [E; B; gamma_left; gamma_right; pi; rhs a; pf a; rhs b; pf b; gamma; subst_tm phi_eq conversion_args].
Local Definition moved_arrow := carry E B (rhs a) (rhs b) gamma_left gamma_right
  (sym_ cell E B gamma_left (rhs a) (pf a)) (sym_ cell E B gamma_right (rhs b) (pf b)) gamma.
Local Definition under_h := lwhisker E P (tm p) B rho_left rho_right rho_arrow.
Local Definition direct := arr (hom E B) (rhs a) (rhs b).
Local Definition as_arrow z := arrow_of cell (hom E B) (rhs a) (rhs b) z.
Local Definition whisker_conversion :=
  let H := arr (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; eqv H (v 4) (v 5)]
    H (v 5) (v 4) [E; B; rhs a; rhs b; under_h; as_arrow (pf target_path);
      subst_tm (@arrow_of_precomposition Empty_set) (subs [P; B; rho_left; rho_right; rho; E; tm p])].

Local Definition path_arrow_eq :=
  let D := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3);
    eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)] in
  let arrow i := arrow_of cell (ob 0 1) (v 2) (v 3) (v i) in
  FibData.under cell D (arr (ob 0 1) (v 2) (v 3)) (arrow 4) (arrow 5)
    [E; B; rhs a; rhs b; carried_path; pf target_path; path_comparison].

Local Definition arrow_comparison :=
  trans_ cell E B (rhs a) (rhs b) moved_arrow (as_arrow carried_path) under_h
    (subst_tm arrow_of_carried_path carries_args)
    (trans_ cell E B (rhs a) (rhs b) (as_arrow carried_path) (as_arrow (pf target_path)) under_h
      path_arrow_eq whisker_conversion).
Local Lemma arrow_comparison_ok :
  ok_tm K bare_kernel G arrow_comparison (eqv direct moved_arrow under_h).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition fusion_prefix := subs
  (span ++ [E; left; right; gamma; P; e; r; rho_arrow; tm p; pf left_change; pf right_change]).
Local Lemma fusion_prefix_ok :
  ok_sub K bare_kernel G fusion_prefix (Brep.take 16 comma_compatibility_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition fusion_args := sub_extend fusion_prefix arrow_comparison.
Local Lemma fusion_args_ok : ok_sub K bare_kernel G fusion_args comma_compatibility_context.
Proof. apply ok_snoc; [exact fusion_prefix_ok|exact arrow_comparison_ok]. Qed.

Local Definition universal_lift :=
  at_head st s_lift false 5 5 idx (subs (span ++ [E; left; right; gamma])).
Local Definition universal_unit := last_unit st cell bare_same (@multimap Empty_set) 5 S span.
Local Lemma universal_unit_ok : ok_tm K bare_kernel G universal_unit
  (eqv (hom E E) universal_lift (unit_ star E)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition join_context :=
  let H := ob 0 0 in ctx_of [star; H; H; eqv H (v 1) (v 2); eqv H (v 2) (unit_ star (v 0))].
Local Definition join_type := eqv (ob 0 0) (v 1) (unit_ star (v 0)).
Local Definition join := coh_ cell join_context join_type (ids 5).
Local Lemma join_ok : ok_tm K bare_kernel join_context join join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix := subs [E; tm (cmp p q); universal_lift].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 3 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition comma_pullback_round_trip :=
  subst_tm join (sub_extend
    (sub_extend join_prefix (subst_tm compatible_comma_cones_fusion fusion_args)) universal_unit).
Theorem comma_pullback_round_trip_ok :
  ok_tm K bare_kernel G comma_pullback_round_trip (eqv (hom E E) (tm (cmp p q)) (unit_ star E)).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_args_ok eq_refl _ _ compatible_comma_cones_fusion_ok) as fused.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend join_prefix (subst_tm compatible_comma_cones_fusion fusion_args)) universal_unit)
    join_context).
  { apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|exact fused]|exact universal_unit_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ join_ok).
Qed.

Print Assumptions comma_pullback_round_trip_ok.
