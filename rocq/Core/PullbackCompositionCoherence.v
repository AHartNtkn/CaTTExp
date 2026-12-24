(* Ordinary cone calculation for the round trip through consecutive
   pullbacks, using the compatibility of the two paired cones. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms.
From CaTTExp Require Core.CoverPoints.
From CaTTExp Require Import Core.PullbackCompositionBoundary.
From CaTTExp Require Core.PathAssociativity.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 2).
Local Abbreviation S := (v 3).
Local Abbreviation P := (v 4).
Local Abbreviation Q := (v 5).
Local Abbreviation F := (v 6).
Local Definition p := mp A B (v 7).
Local Definition u := mp R B (v 8).
Local Definition w := mp S R (v 9).
Local Definition a := mp P A (v 10).
Local Definition r := mp P R (v 11).
Local Definition q := mp Q P (v 12).
Local Definition s := mp Q S (v 13).
Local Definition f := mp F A (v 14).
Local Definition z := mp F S (v 15).
Local Definition g := mp F P (v 16).
Local Definition h := mp F Q (v 17).
Local Definition cP := eqn P B (tm (cmp a p)) (tm (cmp r u)) (v 18).
Local Definition cQ := eqn Q R (tm (cmp q r)) (tm (cmp s w)) (v 19).
Local Definition cF := eqn F B (tm (cmp f p)) (tm (cmp z (cmp w u))) (v 20).
Local Definition a_g := eqn F A (tm f) (tm (cmp g a)) (v 21).
Local Definition r_g := eqn F R (tm (cmp z w)) (tm (cmp g r)) (v 22).
Local Definition q_h := eqn F P (tm g) (tm (cmp h q)) (v 23).
Local Definition s_h := eqn F S (tm z) (tm (cmp h s)) (v 24).
Local Definition g_cone := thn cell cF (turn cell (assoc cell z w u)).
Local Definition h_cone := turn cell r_g.

Local Definition g_compatibility :=
  path cell (side A B (tm p) g a_g a) [pre_ cell g cP; turn cell (side R B (tm u) g r_g r)].
Local Definition h_compatibility :=
  path cell (side P R (tm r) h q_h q) [pre_ cell h cQ; turn cell (side S R (tm w) h s_h s)].
Local Definition consecutive_cone :=
  path cell (assoc cell q a p)
    [pre_ cell q cP; turn cell (assoc cell q r u); post_ cell cQ u; assoc cell s w u].
Local Definition first :=
  path cell a_g [post_ cell q_h a; assoc cell h q a].
Local Definition desired :=
  path cell (side A B (tm p) h first (cmp q a))
    [pre_ cell h consecutive_cone; turn cell (side S B (tm (cmp w u)) h s_h s)].

Local Definition normalized :=
  path cell (side A B (tm p) g a_g a)
    [pre_ cell g cP; turn cell (assoc cell g r u);
     post_ cell h_compatibility u; assoc cell z w u].
Definition pullback_composition_cone_context :=
  ctx_of ([star; star; star; star; star; star; star] ++
    [ob 0 1; ob 2 1; ob 3 2; ob 4 0; ob 4 2; ob 5 4; ob 5 3; ob 6 0; ob 6 3; ob 6 4; ob 6 5] ++
    [eq_ty cP; eq_ty cQ; eq_ty cF; eq_ty a_g; eq_ty r_g; eq_ty q_h; eq_ty s_h]).

Local Abbreviation cp := (Equations.path cell).
Local Abbreviation ct := (Equations.turn cell).
Local Abbreviation cpre := (Equations.pre_ cell).
Local Abbreviation cpost := (Equations.post_ cell).
Local Abbreviation ca := (Equations.assoc cell).
Local Definition left_g := side A B (tm p) g a_g a.
Local Definition right_g := side R B (tm u) g r_g r.
Local Definition left_h := side P R (tm r) h q_h q.
Local Definition right_h := side S R (tm w) h s_h s.
Local Definition first_side := side A B (tm p) h first (cmp q a).
Local Definition last_side := ct (side S B (tm (cmp w u)) h s_h s).
Local Definition assoc_a := ca q a p.
Local Definition assoc_r := ca q r u.
Local Definition assoc_s := ca s w u.
Local Definition pre_assoc_a := cpre h assoc_a.
Local Definition pre_assoc_r := cpre h (ct assoc_r).
Local Definition pre_assoc_s := cpre h assoc_s.
Local Definition pre_r := cpre h (cpre q cP).
Local Definition pre_s := cpre h (cpost cQ u).
Local Definition pre_consecutive := cpre h consecutive_cone.
Local Definition p_a := cpost q_h (cmp a p).
Local Definition p_r := cpost q_h (cmp r u).
Local Definition q_a := ca h q (cmp a p).
Local Definition q_r := ca h q (cmp r u).
Local Definition h_a := ca h (cmp q r) u.
Local Definition h_b := ca h (cmp s w) u.
Local Definition b_a := ct (ca g r u).
Local Definition b_b := cpost left_h u.
Local Definition b_c := cpost (cpre h cQ) u.
Local Definition b_d := cpost (ct right_h) u.
Local Definition b_e := ca z w u.
Local Definition inverse_pre_s := cpre h (ct assoc_s).
Local Definition pre_g_cell := cpre g cP.

Local Definition pre_naturality :=
  subst_tm PathAssociativity.RightNaturality.assoc_right_naturality
    (subs [F; Q; P; B; tm h; tm q; lhs cP; rhs cP; pf cP]).
Local Definition post_interchange :=
  subst_tm PathAssociativity.Interchange.comparison
    (subs [F; P; B; tm g; tm (cmp h q); pf q_h; lhs cP; rhs cP; pf cP]).
Local Definition central_after := cpre (cmp h q) cP.
Local Definition after_a := ca h q (lhs_m cP).
Local Definition after_b := ca h q (rhs_m cP).

(* Abstracting the right hand side as an input allows the leading
   comparison to cancel in an ordinary contraction. *)
Local Definition move_central :=
  let pair_right := cp central_after [after_b] in
  let front_compare := PullbackCompositionBoundary.cancel_prefix p_a central_after (cp pre_g_cell [p_r]) post_interchange in
  let nat_back := reverse_equality (cp central_after [after_b]) (cp after_a [pre_r]) pre_naturality in
  let between := PullbackCompositionBoundary.cancel_prefix after_a pre_r pair_right nat_back in
  let change :=
    let H := ob 0 1 in
    let x := eqvv 0 1 (v 2) (v 3) 7 in let y := eqvv 0 1 (v 3) (v 4) 8 in
    let z := eqvv 0 1 (v 4) (v 5) 9 in let w := eqvv 0 1 (v 5) (v 6) 10 in
    let r := eqvv 0 1 (v 2) (v 5) 11 in
    let top := cp r [w] in let bottom := cp x [cp y [z]; w] in
    FibData.under cell [star; star; H; H; H; H; H; eq_ty x; eq_ty y; eq_ty z; eq_ty w; eq_ty r;
      eqv (eq_ty r) (pf r) (pf (cp x [cp y [z]]))] (eq_ty top) (pf top) (pf bottom)
      [F; B; lhs (ct p_a); rhs (ct p_a); rhs pre_g_cell; rhs p_r; rhs after_b;
       pf (ct p_a); pf pre_g_cell; pf p_r; pf after_b; pf central_after; front_compare] in
  let combine :=
    let H := ob 0 1 in
    let f := eqvv 0 1 (v 2) (v 3) 8 in let g := eqvv 0 1 (v 3) (v 4) 9 in
    let j := eqvv 0 1 (v 4) (v 5) 10 in let k := eqvv 0 1 (v 5) (v 6) 11 in
    let l := eqvv 0 1 (v 6) (v 7) 12 in let m := eqvv 0 1 (v 3) (v 7) 13 in
    let left := cp f [m] in let right := cp f [cp g [cp j [k]; l]] in
    FibData.under cell [star; star; H; H; H; H; H; H; eq_ty f; eq_ty g; eq_ty j; eq_ty k; eq_ty l; eq_ty m;
      eqv (eq_ty m) (pf m) (pf (cp g [cp j [k]; l]))] (eq_ty left) (pf left) (pf right)
      [F; B; rhs after_a; lhs after_a; rhs (ct p_a); rhs pre_g_cell; rhs p_r; rhs after_b;
       pf (ct after_a); pf (ct p_a); pf pre_g_cell; pf p_r; pf after_b; pf pair_right; change] in
  PullbackCompositionBoundary.join pre_r (cp (ct after_a) [pair_right]) (cp (ct after_a) [cp (ct p_a) [cp pre_g_cell [p_r]; after_b]]) between combine.

Local Definition move_tail :=
  let bottom := cp b_a [b_b; h_a] in
  let first_two := cp p_r [q_r] in
  let moved := PullbackCompositionBoundary.cancel_prefix first_two pre_assoc_r bottom
    (subst_tm PathAssociativity.MoveAssociator.comparison
      (subs [F; Q; P; R; B; tm g; tm h; tm q; tm r; tm u; pf q_h])) in
  let H := ob 0 1 in
  let x := eqvv 0 1 (v 2) (v 3) 8 in let y := eqvv 0 1 (v 3) (v 4) 9 in
  let a := eqvv 0 1 (v 2) (v 5) 10 in let b := eqvv 0 1 (v 5) (v 6) 11 in
  let c := eqvv 0 1 (v 6) (v 7) 12 in
  let start := cp (ct (cp x [y])) [cp a [b; c]] in
  let finish := cp (ct y) [ct x; a; b; c] in
  let rebracket :=
    FibData.under cell [star; star; H; H; H; H; H; H; eq_ty x; eq_ty y; eq_ty a; eq_ty b; eq_ty c]
      (eq_ty start) (pf start) (pf finish)
      [F; B; lhs p_r; rhs p_r; rhs q_r; rhs b_a; rhs b_b; rhs h_a;
       pf p_r; pf q_r; pf b_a; pf b_b; pf h_a] in
  PullbackCompositionBoundary.join pre_assoc_r (cp (ct first_two) [bottom]) (cp (ct q_r) [ct p_r; b_a; b_b; h_a])
    moved rebracket.

Local Definition move_square :=
  let top := cp b_c [h_b] in let bottom := cp h_a [pre_s] in
  let natural :=
    subst_tm PathAssociativity.MiddleNaturality.assoc_middle_naturality
      (subs [F; Q; R; B; tm h; lhs cQ; rhs cQ; pf cQ; tm u]) in
  PullbackCompositionBoundary.cancel_prefix h_a pre_s top (reverse_equality top bottom natural).

Local Definition move_start :=
  subst_tm consecutive_boundary_left (subs [F; Q; P; A; B; tm f; tm h; tm q; tm a; tm p; tm g; pf a_g; pf q_h]).
Local Definition move_finish :=
  subst_tm RightBoundary.consecutive_boundary_right
    (subs [F; Q; S; R; B; tm z; tm h; tm s; tm w; tm u; pf s_h]).

Local Definition distribute :=
  let ordinary := pre_five h assoc_a (Equations.pre_ cell q cP) (ct assoc_r) (cpost cQ u) assoc_s in
  let r := pre_reverse h assoc_s in
  let rev := reverse_path inverse_pre_s in
  let turn_rel :=
    let H := ob 0 1 in let a := eqvv 0 1 (v 2) (v 3) 4 in let b := eqvv 0 1 (v 2) (v 3) 5 in
    FibData.under cell [star; star; H; H; eq_ty a; eq_ty b; eqv (eq_ty a) (pf a) (pf b)]
      (eq_ty (ct a)) (pf (ct a)) (pf (ct b)) [F; B; lhs inverse_pre_s; rhs inverse_pre_s;
        pf inverse_pre_s; pf (ct pre_assoc_s); r] in
  let new_edge := PullbackCompositionBoundary.join pre_assoc_s (ct (ct pre_assoc_s)) (ct inverse_pre_s)
    (reverse_path pre_assoc_s)
    (reverse_equality (ct inverse_pre_s) (ct (ct pre_assoc_s)) turn_rel) in
  let edge_types :=
    let H := ob 0 1 in
    [star; star; H; H; H; H; H; H; eqv H (v 2) (v 3); eqv H (v 3) (v 4);
     eqv H (v 4) (v 5); eqv H (v 5) (v 6); eqv H (v 6) (v 7); eqv H (v 6) (v 7);
     eqv (eqv H (v 6) (v 7)) (v 12) (v 13)] in
  let e i j k := eqvv 0 1 (v i) (v j) k in
  let set_last i := cp (e 2 3 8) [e 3 4 9; e 4 5 10; e 5 6 11; e 6 7 i] in
  let replace_last := FibData.under cell edge_types (eq_ty (set_last 12))
    (pf (set_last 12)) (pf (set_last 13))
    [F; B; lhs pre_assoc_a; rhs pre_assoc_a; rhs pre_r; rhs pre_assoc_r; rhs pre_s; rhs pre_assoc_s;
     pf pre_assoc_a; pf pre_r; pf pre_assoc_r; pf pre_s; pf pre_assoc_s; pf (ct inverse_pre_s); new_edge] in
  PullbackCompositionBoundary.join pre_consecutive (cp pre_assoc_a [pre_r; pre_assoc_r; pre_s; pre_assoc_s])
    (cp pre_assoc_a [pre_r; pre_assoc_r; pre_s; ct inverse_pre_s]) ordinary replace_last.

Local Definition h_projected := cpost h_compatibility u.
Local Definition h_project_move :=
  PullbackCompositionBoundary.post_three left_h (cpre h cQ) (ct right_h) u.

Local Definition expanded_paths :=
  CoverPoints.calc
    [(0, true, left_g); (1, true, pre_g_cell); (2, true, b_a); (3, true, b_b);
     (4, true, b_c); (5, true, b_d); (6, true, b_e);
     (1, true, p_a); (8, true, q_a); (9, false, pre_assoc_a);
     (2, true, p_r); (11, true, q_r);
     (4, true, h_a); (5, true, h_b); (14, false, inverse_pre_s)]
    [(0, 10, first_side, (fun g _ => cp (g 0) [g 7; g 8; ct (g 9)]), move_start);
     (9, 12, pre_r, (fun g _ => cp (ct (g 8)) [cp (ct (g 7)) [cp (g 1) [g 10]; g 11]]), move_central);
     (12, 13, pre_assoc_r, (fun g _ => cp (ct (g 11)) [ct (g 10); g 2; g 3; g 12]), move_tail);
     (13, 14, pre_s, (fun g _ => cp (ct (g 12)) [cp (g 4) [g 13]]), move_square);
     (15, 7, last_side, (fun g _ => cp (g 14) [ct (g 13); g 5; g 6]), move_finish);
     (10, 15, pre_consecutive, (fun g s => cp (g 9) [s 1; s 2; s 3; ct (g 14)]), distribute);
     (3, 6, h_projected, (fun g _ => cp (g 3) [g 4; g 5]), h_project_move)]
    (fun _ s => cp (s 0) [s 5; s 4])
    (fun g s => cp (g 0) [g 1; g 2; s 6; g 6]).

Definition pullback_composition_cone_type := eqv (eq_ty desired) (pf desired) (pf normalized).
Definition pullback_composition_cone_path := expanded_paths.
Theorem pullback_composition_cone_path_ok :
  ok_tm K bare_kernel pullback_composition_cone_context pullback_composition_cone_path
    pullback_composition_cone_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions pullback_composition_cone_path_ok.

Local Definition cancel_suffix x a c compared :=
  let e := eqvv 0 1 (v 2) (v 3) 5 in let d := eqvv 0 1 (v 4) (v 3) 6 in
  let p := eqvv 0 1 (v 2) (v 4) 7 in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty e; eq_ty d; eq_ty p;
    eqv (eq_ty p) (pf (cp e [ct d])) (pf p)] (eq_ty e) (pf e) (pf (cp p [d]))
    [from x; to x; lhs x; rhs x; lhs a; pf x; pf a; pf c; compared].

Local Definition invert_two a b :=
  let x := eqvv 0 1 (v 2) (v 3) 5 in let y := eqvv 0 1 (v 3) (v 4) 6 in
  let left := ct (cp x [y]) in let right := cp (ct y) [ct x] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty x; eq_ty y]
    (eq_ty left) (pf left) (pf right) [from a; to a; lhs a; rhs a; rhs b; pf a; pf b].

Local Definition reverse_post a p :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let m := mpv 1 5 6 in
  let left := ct (cpost x m) in let right := cpost (ct x) m in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x; star; ob 1 5]
    (eq_ty left) (pf left) (pf right)
    [from a; to a; lhs a; rhs a; pf a; cod_ p; tm p].

Local Definition compare_post a b p compared :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let y := eqvv 0 1 (v 2) (v 3) 5 in
  let m := mpv 1 7 8 in
  let left := cpost x m in let right := cpost y m in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x; eq_ty y;
    eqv (eq_ty x) (pf x) (pf y); star; ob 1 7]
    (eq_ty left) (pf left) (pf right)
    [from a; to a; lhs a; rhs a; pf a; pf b; compared; cod_ p; tm p].

Local Definition right_comparison :=
  let edge := ct (cpost r_g u) in let flipped := cpost (ct r_g) u in
  let moved := PullbackCompositionBoundary.join edge flipped h_projected
    (reverse_post r_g u) (compare_post (ct r_g) h_compatibility u (v 26)) in
  CoverPoints.calc [(0, true, b_a); (1, true, h_projected)] 
    [(1, 2, edge, (fun g _ => g 1), moved);
     (0, 2, ct right_g, (fun g s => cp (g 0) [s 0]), invert_two (cpost r_g u) (ca g r u))]
    (fun _ s => s 1) (fun g _ => cp (g 0) [g 1]).

Local Definition finish_normalization :=
  let packed := cp g_compatibility [b_e] in
  let after :=
    CoverPoints.calc [(0, true, left_g); (1, true, pre_g_cell); (2, true, b_a);
        (3, true, h_projected); (4, true, b_e)]
      [(2, 4, ct right_g, (fun g _ => cp (g 2) [g 3]), right_comparison)]
      (fun g s => cp (g 0) [g 1; s 0; g 4])
      (fun g _ => cp (g 0) [g 1; g 2; g 3; g 4]) in
  PullbackCompositionBoundary.join cF packed normalized (cancel_suffix cF b_e g_compatibility (v 25)) after.

Definition consecutive_comparison_context :=
  extend (extend pullback_composition_cone_context (eqv (eq_ty g_cone) (pf g_cone) (pf g_compatibility)))
    (eqv (eq_ty h_cone) (pf h_cone) (pf h_compatibility)).
Definition consecutive_comparison :=
  PullbackCompositionBoundary.join cF normalized desired finish_normalization
    (reverse_equality desired normalized pullback_composition_cone_path).
Definition consecutive_comparison_type := eqv (eq_ty cF) (pf cF) (pf desired).
Theorem consecutive_comparison_ok :
  ok_tm K bare_kernel consecutive_comparison_context consecutive_comparison consecutive_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions consecutive_comparison_ok.
