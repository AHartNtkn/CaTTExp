(* Pulling back the identity gives an inverse to the projection. The
   other triangle is checked directly by comparing the two cones. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.Desc Core.Subst
  Core.UniverseDeclarations Core.UniverseClosureChecking Core.LastLifts.
From CaTTExp Require Core.Fill Core.PullLifts Core.PullLiftLoops.
Import ListNotations.
Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation cell := (@rule declaration_name).
Local Abbreviation v := (@var K).
Local Abbreviation ordinary := (fun k => include_fill (Fill.into k)).
Local Abbreviation B := (v 0).
Local Abbreviation R := (v 1).
Local Definition u := mp R B (v 2).
Local Definition identity := id_ B.
Local Definition U := pull st B B (tm identity) R (tm u).
Local Definition left := mp U B (p_up st B B (tm identity) R (tm u)).
Local Definition projection := mp U R (p_down st B B (tm identity) R (tm u)).
Definition identity_projection_context := ctx_of (K := K) [star; star; ob 1 0].
Local Definition cone :=
  eqn U B (tm (cmp left identity)) (tm (cmp projection u))
    (p_cell st B B (tm identity) R (tm u)).
Local Definition section_cone := thn cell (one_r cell u) (turn cell (one_l cell u)).
Local Definition section :=
  mp R U (pair_ st B B (tm identity) R (tm u) R (tm u) (tm (id_ R)) (pf section_cone)).
Local Definition section_over :=
  turn cell (eqn R R (tm (id_ R)) (tm (cmp section projection))
    (pair_down st cell B B (tm identity) R (tm u) R (tm u) (tm (id_ R)) (pf section_cone))).
Local Lemma section_over_ok : ok_tm K T identity_projection_context (pf section_over) (eq_ty section_over).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition first_leg_path := thn cell (turn cell (one_r cell left)) cone.
Local Definition second_leg_path := turn cell (one_r cell projection).

(* Leave the intermediate arrow b independent of a ; 1. This makes
   both path inputs contractible in the generic coherence pattern. *)
Local Definition cone_compatibility (d j : eq_ (K := K)) (r u : map_ (K := K)) :=
  let r0 := mp (v 0) (v 1) (v 3) in
  let u0 := mp (v 1) (v 2) (v 4) in
  let a := mp (v 0) (v 2) (v 5) in
  let b := mp (v 0) (v 2) (v 6) in
  let j0 := eqn (v 0) (v 2) (tm b) (tm a) (v 7) in
  let d0 := eqn (v 0) (v 2) (tm b) (tm (cmp r0 u0)) (v 8) in
  let iB := id_ (v 2) in
  let iR := id_ (v 1) in
  let section_path := thn cell (one_r cell u0) (turn cell (one_l cell u0)) in
  let first := thn cell (turn cell j0) d0 in
  let second := turn cell (one_r cell r0) in
  let solved := path cell (post_ cell first iB)
    [assoc cell r0 u0 iB; pre_ cell r0 section_path; turn cell (assoc cell r0 iR u0);
      turn cell (post_ cell second u0)] in
  let simple := path cell (one_r cell a) [turn cell j0; d0] in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 0 2; ob 0 2; eq_ty j0; eq_ty d0]
    (eq_ty simple) (pf simple) (pf solved)
    [dom r; cod_ r; cod_ u; tm r; tm u; rhs j; lhs j; pf j; pf d].

Local Definition cone_after := path cell (one_r cell left) [turn cell (one_r cell left); cone].
Local Definition repeated_unit (d : eq_ (K := K)) (f : map_ (K := K)) :=
  let f0 := mp (v 0) (v 1) (v 2) in
  let k := eqn (v 0) (v 1) (lhs (one_r cell f0)) (v 3) (v 4) in
  let simple := path cell (one_r cell f0) [turn cell (one_r cell f0); k] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty k]
    (eq_ty k) (pf k) (pf simple)
    [dom f; cod_ f; tm f; rhs d; pf d].
Local Definition concatenate (d : eq_ (K := K)) b c p q :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 5) (v 6)]
    H (v 4) (v 6) [from d; to d; lhs d; rhs d; pf d; b; c; p; q].

Local Definition solved_cone :=
  path cell (post_ cell first_leg_path identity)
    [assoc cell projection u identity; pre_ cell projection section_cone;
     turn cell (assoc cell projection (id_ R) u); turn cell (post_ cell second_leg_path u)].
Local Definition fusion_comparison :=
  concatenate cone (pf cone_after) (pf solved_cone)
    (repeated_unit cone left) (cone_compatibility cone (one_r cell left) projection u).

Local Definition fusion_arguments :=
  subs [B; B; tm identity; R; tm u; U; tm left; tm projection; pf cone;
    R; tm u; tm (id_ R); pf section_cone; tm projection; pf first_leg_path; pf second_leg_path;
    fusion_comparison].
Local Definition lifted_universal :=
  pair_ st B B (tm identity) R (tm u) U (tm left) (tm projection) (pf cone).
Local Definition round_trip := cmp projection section.
Local Definition fusion :=
  eqn U U (tm round_trip) lifted_universal
    (subst_tm (relabel_tm ordinary PullLiftLoops.PFs) fusion_arguments).
Local Definition unit :=
  eqn U U lifted_universal (tm (id_ U))
    (last_unit st cell (same_head declaration_eqb) (@multimap declaration_name)
      5 pull_sig [B; B; tm identity; R; tm u]).
Local Definition other_triangle := thn cell fusion unit.
Local Lemma fusion_arguments_ok :
  ok_sub K T identity_projection_context fusion_arguments
    (relabel_ctx ordinary (ctx_of PullLiftLoops.Ms)).
Proof.
  apply (check_sub_sound K T (check_premises K T 60)
    (check_premises_sound K T 60)). vm_compute. reflexivity.
Qed.

Local Definition generic_pull :=
  Desc.pull (@structure Empty_set) (var 0) (var 1) (var 2) (var 3) (var 4).
Local Definition fusion_type :=
  @eqv (head Empty_set) (hom (var 5) generic_pull)
    (comp (var 5) (var 9) (var 13) generic_pull
      (pair_ (@structure Empty_set) (var 0) (var 1) (var 2) (var 3) (var 4)
        (var 9) (var 10) (var 11) (var 12)))
    (pair_ (@structure Empty_set) (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8)).
Local Lemma generic_fusion_ok :
  ok_tm K T (relabel_ctx ordinary (ctx_of PullLiftLoops.Ms))
    (relabel_tm ordinary PullLiftLoops.PFs) (relabel_ty ordinary fusion_type).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma fusion_ok : ok_tm K T identity_projection_context (pf fusion) (eq_ty fusion).
Proof. exact (tm_subst K T _ _ _ fusion_arguments_ok eq_refl _ _ generic_fusion_ok). Qed.
Local Lemma unit_ok : ok_tm K T identity_projection_context (pf unit) (eq_ty unit).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition join_a := eqn (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition join_b := eqn (v 0) (v 1) (v 3) (v 5) (v 6).
Local Definition join_context := ctx_of [star; star; ob 0 1; ob 0 1; eq_ty join_a; ob 0 1; eq_ty join_b].
Local Lemma join_ok : ok_tm K T join_context (pf (thn cell join_a join_b)) (eqv (ob 0 1) (v 2) (v 5)).
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma join_arguments_ok :
  ok_sub K T identity_projection_context
    (subs [U; U; lhs fusion; rhs fusion; pf fusion; rhs unit; pf unit]) join_context.
Proof.
  apply ok_snoc; [|exact unit_ok].
  apply ok_snoc; [|].
  2: { refine (infer_sound K T (check_premises K T 60)
      (check_premises_sound K T 60) _ _ _ _). vm_compute. reflexivity. }
  apply ok_snoc; [|exact fusion_ok].
  apply (check_sub_sound K T (check_premises K T 60)
    (check_premises_sound K T 60)). vm_compute. reflexivity.
Qed.
Local Lemma other_triangle_ok : ok_tm K T identity_projection_context (pf other_triangle) (eq_ty other_triangle).
Proof. exact (tm_subst K T _ _ _ join_arguments_ok eq_refl _ _ join_ok). Qed.

Local Definition inverse_context :=
  ctx_of (K := K) [star; star; ob 0 1; ob 1 0;
    eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1));
    eqv (ob 0 0) (comp (v 0) (v 1) (v 2) (v 0) (v 3)) (unit_ star (v 0))].
Local Definition inverse_term := inverse_of cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5).
Local Lemma inverse_term_ok : ok_tm K T inverse_context inverse_term (eqv star (v 0) (v 1)).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition inverse_arguments :=
  subs [U; R; tm projection; tm section; pf section_over; pf other_triangle].
Local Lemma inverse_arguments_ok : ok_sub K T identity_projection_context inverse_arguments inverse_context.
Proof.
  apply ok_snoc; [|exact other_triangle_ok].
  apply ok_snoc; [|exact section_over_ok].
  apply (check_sub_sound K T (check_premises K T 60)
    (check_premises_sound K T 60)). vm_compute. reflexivity.
Qed.
Definition identity_projection_inverse := subst_tm inverse_term inverse_arguments.
Theorem identity_projection_inverse_ok :
  ok_tm K T identity_projection_context identity_projection_inverse (eqv star U R).
Proof. exact (tm_subst K T _ _ _ inverse_arguments_ok eq_refl _ _ inverse_term_ok). Qed.

Print Assumptions identity_projection_inverse_ok.
