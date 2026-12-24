(* Project the conjugation of a section action to its fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Subst Core.FibData Core.Equations.
From CaTTExp Require Core.CoverPoints Core.PathAssociativity.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition X := v 0.
Local Definition C := v 1.
Local Definition D := v 2.
Local Definition T := v 3.
Local Definition R := v 4.
Local Definition q := mp X C (v 5).
Local Definition h := mp C D (v 6).
Local Definition i := mp D T (v 7).
Local Definition j := mp C T (v 8).
Local Definition k := mp X T (v 9).
Local Definition p := mp T R (v 10).
Local Definition e := mp X R (v 11).
Local Definition l := mp C R (v 12).
Local Definition l' := mp D R (v 13).
Local Definition d_i := eqn D R (tm l') (tm (cmp i p)) (v 14).
Local Definition d_h := eqn C R (tm l) (tm (cmp h l')) (v 15).
Local Definition d_q := eqn X R (tm e) (tm (cmp q l)) (v 16).
Local Definition d_j := eqn C R (tm l) (tm (cmp j p)) (v 17).
Local Definition d_k := eqn X R (tm e) (tm (cmp k p)) (v 18).
Local Definition chi := eqn C T (tm (cmp h i)) (tm j) (v 19).
Local Definition tau := eqn X T (tm (cmp q j)) (tm k) (v 20).
Local Definition chi_projected :=
  path cell (assoc cell h i p) [pre_ cell h (turn cell d_i); turn cell d_h; d_j].
Local Definition tau_projected :=
  path cell (assoc cell q j p) [pre_ cell q (turn cell d_j); turn cell d_q; d_k].
Definition section_action_projection_join_context :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 1 3; ob 0 3; ob 3 4;
    ob 0 4; ob 1 4; ob 2 4; eq_ty d_i; eq_ty d_h; eq_ty d_q; eq_ty d_j; eq_ty d_k;
    eq_ty chi; eq_ty tau; eqv (eq_ty chi_projected) (pf (post_ cell chi p)) (pf chi_projected);
    eqv (eq_ty tau_projected) (pf (post_ cell tau p)) (pf tau_projected)].
Local Definition start := assoc cell q h i.
Local Definition middle := pre_ cell q chi.
Local Definition comparison := path cell start [middle; tau].
Local Definition projected := post_ cell comparison p.
Local Definition computed :=
  path cell (assoc cell (cmp q h) i p)
    [pre_ cell (cmp q h) (turn cell d_i); assoc cell q h l'; pre_ cell q (turn cell d_h);
      turn cell d_q; d_k].
Definition section_action_projection_join_type :=
  eqv (eq_ty projected) (pf projected) (pf computed).

Local Definition shuffle (f g : map_ (K := K)) (d : eq_ (K := K)) :=
  let f0 := mp (v 0) (v 1) (v 4) in let g0 := mp (v 1) (v 2) (v 5) in
  let d0 := eqn (v 2) (v 3) (v 6) (v 7) (v 8) in
  let lhs0 := pre_ cell f0 (pre_ cell g0 d0) in
  let rhs0 := path cell (turn cell (assoc cell f0 g0 (lhs_m d0)))
    [pre_ cell (cmp f0 g0) d0; assoc cell f0 g0 (rhs_m d0)] in
  FibData.under cell [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eq_ty d0]
    (eq_ty lhs0) (pf lhs0) (pf rhs0)
    [dom f; cod_ f; cod_ g; to d; tm f; tm g; lhs d; rhs d; pf d].
Local Definition swap (f p : map_ (K := K)) (d : eq_ (K := K)) :=
  let f0 := mp (v 0) (v 1) (v 4) in let p0 := mp (v 2) (v 3) (v 5) in
  let d0 := eqn (v 1) (v 2) (v 6) (v 7) (v 8) in
  let lhs0 := post_ cell (pre_ cell f0 d0) p0 in
  let rhs0 := path cell (assoc cell f0 (lhs_m d0) p0)
    [pre_ cell f0 (post_ cell d0 p0); turn cell (assoc cell f0 (rhs_m d0) p0)] in
  FibData.under cell [star; star; star; star; ob 0 1; ob 2 3; ob 1 2; ob 1 2; eq_ty d0]
    (eq_ty lhs0) (pf lhs0) (pf rhs0)
    [dom f; cod_ f; to d; cod_ p; tm f; tm p; lhs d; rhs d; pf d].
Local Definition distribute :=
  let f := mp (v 0) (v 1) (v 3) in let o := ob 1 2 in
  let d a b k := eqn (v 1) (v 2) (v a) (v b) (v k) in
  let a := d 4 5 6 in let b := d 5 7 8 in let c := d 7 9 10 in let e := d 9 11 12 in
  let j := d 4 11 13 in
  let grouped := path cell a [b; c; e] in
  let lhs0 := pre_ cell f j in
  let rhs0 := path cell (pre_ cell f a) [pre_ cell f b; pre_ cell f c; pre_ cell f e] in
  FibData.under cell [star; star; star; ob 0 1; o; o; eq_ty a; o; eq_ty b; o; eq_ty c;
    o; eq_ty e; eq_ty j; eqv (eq_ty j) (pf j) (pf grouped)] (eq_ty lhs0) (pf lhs0) (pf rhs0)
    [X; C; R; tm q; lhs chi_projected; tm (cmp h (cmp i p)); pf (assoc cell h i p);
      tm (cmp h l'); pf (pre_ cell h (turn cell d_i)); tm l; pf (turn cell d_h);
      rhs chi_projected; pf d_j; pf (post_ cell chi p); v 21].

Local Definition post_all :=
  let f := mp (v 1) (v 2) (v 3) in let o := ob 0 1 in
  let d a b k := eqn (v 0) (v 1) (v a) (v b) (v k) in
  let a := d 4 5 6 in let b := d 5 7 8 in let c := d 7 9 10 in
  let lhs0 := post_ cell (path cell a [b; c]) f in
  let rhs0 := path cell (post_ cell a f) [post_ cell b f; post_ cell c f] in
  FibData.under cell [star; star; star; ob 1 2; o; o; eq_ty a; o; eq_ty b; o; eq_ty c]
    (eq_ty lhs0) (pf lhs0) (pf rhs0)
    [X; T; R; tm p; lhs start; rhs start; pf start; rhs middle; pf middle; rhs tau; pf tau].

Local Definition pentagon_top := assoc cell (cmp q h) i p.
Local Definition pentagon_across := assoc cell q h (cmp i p).
Local Definition pentagon_front := post_ cell start p.
Local Definition pentagon_middle := assoc cell q (cmp h i) p.
Local Definition pentagon_back := pre_ cell q (assoc cell h i p).
Local Definition pentagon_bottom := path cell pentagon_front [pentagon_middle; pentagon_back].
Local Definition pentagon_law :=
  subst_tm PathAssociativity.Pentagon.assoc_pentagon (subs [X; C; D; T; R; tm q; tm h; tm i; tm p]).
Local Definition pentagon_cancel :=
  let H := ob 0 1 in
  let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  let a := e 2 3 5 in let b := e 3 4 6 in let c := e 2 4 7 in
  FibData.under cell [star; star; H; H; H; eq_ty a; eq_ty b; eq_ty c;
    eqv (eq_ty c) (pf (thn cell a b)) (pf c)]
    (eq_ty b) (pf b) (pf (thn cell (turn cell a) c))
    [X; R; lhs pentagon_top; rhs pentagon_top; rhs pentagon_across; pf pentagon_top;
      pf pentagon_across; pf pentagon_bottom; pentagon_law].
Local Definition pentagon_merged := thn cell (turn cell pentagon_top) pentagon_bottom.
Local Definition pentagon_expanded :=
  path cell (turn cell pentagon_top) [pentagon_front; pentagon_middle; pentagon_back].
Local Definition pentagon_flatten :=
  let H := ob 0 1 in
  let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  let a := e 2 3 7 in let c := e 2 4 8 in let d := e 4 5 9 in let f := e 5 6 10 in
  FibData.under cell [star; star; H; H; H; H; H; eq_ty a; eq_ty c; eq_ty d; eq_ty f]
    (eq_ty (thn cell (turn cell a) (path cell c [d; f])))
    (pf (thn cell (turn cell a) (path cell c [d; f])))
    (pf (path cell (turn cell a) [c; d; f]))
    [X; R; lhs pentagon_top; rhs pentagon_top; rhs pentagon_front; rhs pentagon_middle;
      rhs pentagon_back; pf pentagon_top; pf pentagon_front; pf pentagon_middle; pf pentagon_back].
Local Definition pentagon_reverse_left :=
  let H := ob 0 1 in let B := eqv H (v 2) (v 3) in
  FibData.under cell [star; star; H; H; B; B; B; eqv B (v 4) (v 5); eqv B (v 5) (v 6)]
    B (v 4) (v 6) [X; R; lhs pentagon_across; rhs pentagon_across; pf pentagon_across;
      pf pentagon_merged; pf pentagon_expanded; pentagon_cancel; pentagon_flatten].

Local Definition pre_inverse :=
  let f := mp (v 0) (v 1) (v 3) in
  let x := eqn (v 1) (v 2) (v 4) (v 5) (v 6) in
  let H := ob 1 2 in
  let a := pre_ cell f (turn cell x) in
  FibData.under cell [star; star; star; ob 0 1; H; H; eq_ty x]
    (eq_ty a) (pf a) (pf (turn cell (pre_ cell f x)))
    [X; C; R; tm q; lhs d_j; rhs d_j; pf d_j].

Local Definition edges : list CoverPoints.edge :=
  [(0, true, assoc cell (cmp q h) i p); (1, true, pre_ cell (cmp q h) (turn cell d_i));
   (2, true, assoc cell q h l'); (3, true, pre_ cell q (turn cell d_h));
   (4, true, turn cell d_q); (5, true, d_k);
   (0, true, post_ cell start p); (7, true, assoc cell q (cmp h i) p);
   (8, true, pre_ cell q (assoc cell h i p)); (4, true, pre_ cell q d_j);
   (10, false, assoc cell q j p)].
Local Definition reductions : list CoverPoints.solved_ :=
  [(1, 9, assoc cell q h (cmp i p), (fun g _ => path cell (turn cell (g 0)) [g 6; g 7; g 8]), pentagon_reverse_left);
   (9, 3, pre_ cell q (pre_ cell h (turn cell d_i)),
      (fun g s => path cell (turn cell (s 0)) [g 1; g 2]), shuffle q h (turn cell d_i));
   (8, 10, pre_ cell q (post_ cell chi p), (fun g s => path cell (g 8) [s 1; g 3; g 9]), distribute);
   (7, 11, post_ cell middle p, (fun g s => path cell (g 7) [s 2; turn cell (g 10)]), swap q p chi);
   (10, 4, pre_ cell q (turn cell d_j), (fun g _ => turn cell (g 9)), pre_inverse);
   (11, 6, post_ cell tau p, (fun g s => path cell (g 10) [s 4; g 4; g 5]), v 22);
   (0, 6, projected, (fun g s => path cell (g 6) [s 3; s 5]), post_all)].
Definition section_action_projection_join :=
  CoverPoints.calc edges reductions (fun _ s => s 6)
    (fun g _ => path cell (g 0) [g 1; g 2; g 3; g 4; g 5]).
Theorem section_action_projection_join_ok :
  ok_tm K bare_kernel section_action_projection_join_context section_action_projection_join section_action_projection_join_type.
Proof. refine (snd (checks_sound K bare_kernel 85 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions section_action_projection_join_ok.
