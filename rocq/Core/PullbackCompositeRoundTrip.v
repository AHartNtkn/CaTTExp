(* Restriction along a composite, followed by the comparison back
   from consecutive restriction, gives the original pullback map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms
  Core.LastLifts Core.PullbackComposition Core.ConeLegReadings Core.CommaPullbackInverse.
From CaTTExp Require Core.CoverPoints Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.PullbackCompositionCoherence Core.PullbackCompositionBoundary.
Import ListNotations.
Module Comp := PullbackComposition.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := consecutive_restriction_context.
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation S := (v 5).
Local Definition p := mp A B (v 2).
Local Definition u := mp R B (v 4).
Local Definition w := mp S R (v 6).
Local Definition P := pull st A B (tm p) R (tm u).
Local Definition a := mp P A (p_up st A B (tm p) R (tm u)).
Local Definition r := mp P R (p_down st A B (tm p) R (tm u)).
Local Definition Q := pull st P R (tm r) S (tm w).
Local Definition q := mp Q P (p_up st P R (tm r) S (tm w)).
Local Definition s := mp Q S (p_down st P R (tm r) S (tm w)).
Local Definition F := pull st A B (tm p) S (tm (cmp w u)).
Local Definition f := mp F A (p_up st A B (tm p) S (tm (cmp w u))).
Local Definition z := mp F S (p_down st A B (tm p) S (tm (cmp w u))).
Local Definition g := mp F P composite_restriction_first_leg.
Local Definition h := mp F Q composite_restriction_map.
Local Definition k := mp Q F consecutive_restriction_map.
Local Definition cP := eqn P B (tm (cmp a p)) (tm (cmp r u))
  (p_cell st A B (tm p) R (tm u)).
Local Definition cQ := eqn Q R (tm (cmp q r)) (tm (cmp s w))
  (p_cell st P R (tm r) S (tm w)).
Local Definition cF := eqn F B (tm (cmp f p)) (tm (cmp z (cmp w u)))
  (p_cell st A B (tm p) S (tm (cmp w u))).

Local Definition inner_span := [A; B; tm p; R; tm u].
Local Definition outer_span := [P; R; tm r; S; tm w].
Local Definition target_span := [A; B; tm p; S; tm (cmp w u)].
Local Definition inner_cone := [F; tm f; tm (cmp z w); Comp.composite_cone].
Local Definition outer_cone := [F; tm g; tm z; Comp.composite_over_R].
Local Definition a_g := lk 5 PullLifts.PS inner_span inner_cone 6 A.
Local Definition r_g := lk 5 PullLifts.PS inner_span inner_cone 7 R.
Local Definition q_h := lk 5 PullLifts.PS outer_span outer_cone 6 P.
Local Definition s_h := lk 5 PullLifts.PS outer_span outer_cone 7 S.
Local Definition r_g_old :=
  eqn F R (lhs r_g) (rhs r_g) (pair_down st cell A B (tm p) R (tm u)
    F (tm f) (tm (cmp z w)) Comp.composite_cone).
Local Definition r_g_change :=
  subst_tm (cone_lift_leg_agreement false true) (subs (inner_span ++ inner_cone)).

Local Definition solved_to_paste c a b d solved :=
  CoverPoints.calc [(0, true, c); (1, true, b); (2, false, d)]
    [(0, 3, a, (fun g _ => path cell (g 0) [g 1; turn cell (g 2)]), solved)]
    (fun g _ => g 0) (fun g s => path cell (s 0) [g 2; turn cell (g 1)]).

Local Definition g_left := side A B (tm p) g a_g a.
Local Definition g_right := side R B (tm u) g r_g r.
Local Definition h_left := side P R (tm r) h q_h q.
Local Definition h_right := side S R (tm w) h s_h s.
Local Definition g_cone := eqn F B (lhs cF) (tm (cmp (cmp z w) u)) Comp.composite_cone.
Local Definition g_paste := path cell g_left [pre_ cell g cP; turn cell g_right].
Local Definition h_cone := eqn F R (rhs r_g_old) (lhs r_g_old) Comp.composite_over_R.
Local Definition h_paste := path cell h_left [pre_ cell h cQ; turn cell h_right].
Local Definition g_compatibility := solved_to_paste g_cone g_left g_right
  (buq g cP) (PullLifts.lift_agree inner_span inner_cone).
Local Definition h_compatibility := solved_to_paste h_cone h_left h_right
  (buq h cQ) (PullLifts.lift_agree outer_span outer_cone).

Local Definition inverse_leg_comparison :=
  let H := ob 0 1 in let l := eqvv 0 1 (v 2) (v 3) 4 in let r0 := eqvv 0 1 (v 2) (v 3) 5 in
  FibData.under cell [star; star; H; H; eq_ty l; eq_ty r0; eqv (eq_ty l) (pf l) (pf r0)]
    (eq_ty (turn cell l)) (pf (turn cell r0)) (pf (turn cell l))
    [F; R; lhs r_g; rhs r_g; pf r_g_old; pf r_g; r_g_change].
Local Definition compatibility_h :=
  PullbackCompositionBoundary.join (turn cell r_g) h_cone h_paste inverse_leg_comparison h_compatibility.

Local Definition coherence_args :=
  subs [A; B; R; S; P; Q; F; tm p; tm u; tm w; tm a; tm r; tm q; tm s; tm f; tm z; tm g; tm h;
    pf cP; pf cQ; pf cF; pf a_g; pf r_g; pf q_h; pf s_h; g_compatibility; compatibility_h].
Local Lemma coherence_args_ok : ok_sub K bare_kernel G coherence_args consecutive_comparison_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition first_leg := path cell a_g [post_ cell q_h a; assoc cell h q a].
Local Definition second_leg := s_h.
Local Definition target_cone := pf Comp.consecutive_cone.
Local Definition fusion_prefix :=
  subs (target_span ++ [F; tm f; tm z; pf cF; Q; tm (cmp q a); tm s; target_cone;
    tm h; pf first_leg; pf second_leg]).
Local Definition comparison := subst_tm consecutive_comparison coherence_args.
Local Definition expanded_cone_path :=
  let H := ob 0 1 in let e i j k := eqvv 0 1 (v i) (v j) k in
  let A0 := e 2 3 8 in let B0 := e 3 4 9 in let C0 := e 4 5 10 in
  let D0 := e 6 5 11 in let E0 := e 7 6 12 in
  let start := path cell (thn cell A0 B0) [C0; turn cell (thn cell E0 D0)] in
  let finish := path cell A0 [B0; C0; turn cell D0; turn cell E0] in
  FibData.under cell [star; star; H; H; H; H; H; H;
    eq_ty A0; eq_ty B0; eq_ty C0; eq_ty D0; eq_ty E0]
    (eq_ty start) (pf start) (pf finish)
    [F; B; lhs (post_ cell first_leg p); rhs (post_ cell first_leg p);
      tm (cmp h (cmp (cmp q a) p)); tm (cmp h (cmp s (cmp w u)));
      rhs (post_ cell second_leg (cmp w u)); rhs cF;
      pf (post_ cell first_leg p); pf (assoc cell h (cmp q a) p);
      pf (pre_ cell h Comp.consecutive_cone); pf (assoc cell h s (cmp w u));
      pf (post_ cell second_leg (cmp w u))].
Local Definition moved_cone :=
  subst_tm (pf PullbackCompositionCoherence.desired) coherence_args.

Local Definition fusion_context := ctx_of PullLiftLoops.Ms.
Local Lemma fusion_prefix_ok : ok_sub K bare_kernel G fusion_prefix (ctx_of PullLifts.Mg1).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma expanded_cone_path_ok :
  ok_tm K bare_kernel G expanded_cone_path (eqv (eq_ty cF) moved_cone (subst_tm (pf PullLiftLoops.Fsol) fusion_prefix)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition join_context :=
  let P := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; P; P; P; eqv P (v 4) (v 5); eqv P (v 5) (v 6)].
Local Definition join_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6).
Local Definition join := coh_ cell join_context join_type (ids 9).
Local Lemma join_ok : ok_tm K bare_kernel join_context join join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition join_prefix :=
  subs [F; B; lhs cF; rhs cF; pf cF; moved_cone; subst_tm (pf PullLiftLoops.Fsol) fusion_prefix].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 7 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Definition compatibility :=
  subst_tm join (sub_extend (sub_extend join_prefix comparison) expanded_cone_path).
Local Lemma compatibility_ok :
  ok_tm K bare_kernel G compatibility
    (eqv (eq_ty cF) (pf cF) (subst_tm (pf PullLiftLoops.Fsol) fusion_prefix)).
Proof.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend join_prefix comparison) expanded_cone_path) join_context).
  { apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|]|exact expanded_cone_path_ok].
    exact (tm_subst K bare_kernel _ _ _ coherence_args_ok eq_refl _ _ consecutive_comparison_ok). }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ join_ok).
Qed.

Local Definition canonical := pair_ st A B (tm p) S (tm (cmp w u)) F (tm f) (tm z) (pf cF).
Local Definition typed_fusion_args := sub_extend fusion_prefix compatibility.
Local Definition fusion := subst_tm PullLiftLoops.PFs typed_fusion_args.
Local Lemma typed_fusion_args_ok : ok_sub K bare_kernel G typed_fusion_args fusion_context.
Proof. apply ok_snoc; [exact fusion_prefix_ok|exact compatibility_ok]. Qed.
Local Definition unit := last_unit st cell bare_same (@multimap Empty_set) 5 PullLifts.PS target_span.
Local Definition first_path := eqn F F (tm (cmp h k)) canonical fusion.
Local Definition second_path := eqn F F canonical (unit_ star F) unit.
Local Lemma unit_ok : ok_tm K bare_kernel G unit (eq_ty second_path).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition final_context := CommaPullbackInverse.join_context.
Local Definition final_join_type := CommaPullbackInverse.join_type.
Local Definition final_join := pf (thn cell
  (eqn (v 0) (v 0) (v 1) (v 2) (v 3)) (eqn (v 0) (v 0) (v 2) (unit_ star (v 0)) (v 4))).
Local Lemma final_join_ok : ok_tm K bare_kernel final_context final_join final_join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition final_prefix := subs [F; tm (cmp h k); canonical].
Local Lemma final_prefix_ok : ok_sub K bare_kernel G final_prefix (Brep.take 3 final_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Definition composite_pullback_round_trip := pf (thn cell first_path second_path).

Theorem composite_pullback_round_trip_ok :
  ok_tm K bare_kernel G composite_pullback_round_trip
    (eqv (hom F F) (tm (cmp h k)) (unit_ star F)).
Proof.
  pose proof (tm_subst K bare_kernel _ _ _ typed_fusion_args_ok eq_refl _ _ CommaPullbackInverse.fusion_rule_ok) as fused.
  assert (args : ok_sub K bare_kernel G (sub_extend (sub_extend final_prefix fusion) unit) final_context).
  { apply ok_snoc; [apply ok_snoc; [exact final_prefix_ok|exact fused]|exact unit_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ final_join_ok).
Qed.

Print Assumptions composite_pullback_round_trip_ok.
