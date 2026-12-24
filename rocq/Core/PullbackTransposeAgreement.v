(* The old-base triangle of the other pullback round trip. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations
  Core.PointMorphisms Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.PullbackTransposeForward Core.PullbackTransposition.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

(* Keep arbitrary paths as variables when normalizing the path algebra. *)
Local Definition first_id_context : Ctx K := ctx_of [star; star; star; ob 0 1; ob 1 2].
Local Definition identity_post :=
  post_ cell (Equations.same cell (mp (v 0) (v 1) (v 3))) (mp (v 1) (v 2) (v 4)).
Local Definition identity_comp := Equations.same cell (cmp (mp (v 0) (v 1) (v 3)) (mp (v 1) (v 2) (v 4))).
Local Definition first_id_type := eqv (eq_ty identity_post) (pf identity_post) (pf identity_comp).
Local Definition first_id := coh_ cell first_id_context first_id_type (ids 5).
Local Lemma first_id_ok : ok_tm K bare_kernel first_id_context first_id first_id_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition double_context : Ctx K :=
  ctx_of [star; star; star; ob 0 1; ob 0 1; ob 1 2; eqv (ob 0 1) (v 3) (v 4)].
Local Definition double_beta := eqn (v 0) (v 1) (v 3) (v 4) (v 6).
Local Definition double_post := post_ cell (turn cell (turn cell double_beta)) (mp (v 1) (v 2) (v 5)).
Local Definition direct_post := post_ cell double_beta (mp (v 1) (v 2) (v 5)).
Local Definition double_type := eqv (eq_ty direct_post) (pf double_post) (pf direct_post).
Local Definition double := coh_ cell double_context double_type (ids 7).
Local Lemma double_ok : ok_tm K bare_kernel double_context double double_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition norm_path i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Local Definition normal_context : Ctx K :=
  let H := ob 0 1 in
  let x := norm_path 2 2 7 in let y := norm_path 5 5 8 in
  let r := norm_path 6 5 12 in let r' := norm_path 6 5 13 in
  ctx_of [star; star; H; H; H; H; H; eq_ty x; eq_ty y;
    eq_ty (norm_path 2 3 9); eq_ty (norm_path 3 4 10); eq_ty (norm_path 5 4 11);
    eq_ty r; eq_ty r';
    eqv (eq_ty x) (pf x) (pf (Equations.same cell (mp (v 0) (v 1) (v 2))));
    eqv (eq_ty y) (pf y) (pf (Equations.same cell (mp (v 0) (v 1) (v 5))));
    eqv (eq_ty r) (pf r) (pf r')].
Local Definition normalized_lhs :=
  let e := norm_path 2 2 7 in
  let c := path cell e [norm_path 2 3 9; norm_path 3 4 10; turn cell (norm_path 5 4 11);
    turn cell (norm_path 5 5 8)] in
  path cell e [c; turn cell (norm_path 6 5 12)].
Local Definition normalized_rhs :=
  path cell (norm_path 2 3 9) [norm_path 3 4 10; turn cell (norm_path 5 4 11); turn cell (norm_path 6 5 13)].
Local Definition normalize_type := eqv (eq_ty normalized_lhs) (pf normalized_lhs) (pf normalized_rhs).
Local Definition normalize := coh_ cell normal_context normalize_type (ids 17).
Local Lemma normalize_ok : ok_tm K bare_kernel normal_context normalize normalize_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition ep i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
Local Definition alpha := ep 2 3 8.
Local Definition beta_left := ep 2 4 9.
Local Definition beta_right := ep 3 5 10.
Local Definition assoc_left := ep 4 6 11.
Local Definition assoc_right := ep 5 7 12.
Local Definition projected := ep 6 7 13.
Local Definition side_left := ep 2 6 14.
Local Definition side_right := ep 3 7 15.
Local Definition buq := ep 6 7 16.
Local Definition algebra_context : Ctx K :=
  let H := ob 0 1 in
  ctx_of [star; star; H; H; H; H; H; H; eq_ty alpha;
    eq_ty beta_left; eq_ty beta_right; eq_ty assoc_left; eq_ty assoc_right; eq_ty projected;
    eq_ty side_left; eq_ty side_right; eq_ty buq;
    eqv (eq_ty side_left) (pf side_left) (pf (thn cell beta_left assoc_left));
    eqv (eq_ty side_right) (pf side_right) (pf (thn cell beta_right assoc_right));
    eqv (eq_ty buq) (pf buq) (pf projected);
    eqv (eq_ty side_left) (pf side_left) (pf (path cell alpha [side_right; turn cell buq]))].
Local Definition alg_from :=
  path cell assoc_left [projected; turn cell assoc_right; turn cell beta_right].
Local Definition alg_to := thn cell (turn cell beta_left) alpha.
Local Definition algebra_type := eqv (eq_ty alg_from) (pf alg_from) (pf alg_to).
Local Definition alg_suffix := path cell projected [turn cell assoc_right; turn cell beta_right].
Local Definition glue middle := path cell (turn cell beta_left) [middle; alg_suffix].
Local Definition glue_top :=
  [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
   eq_ty (ep 2 3 6); eq_ty (ep 3 4 7); eq_ty (ep 3 4 8); eq_ty (ep 4 5 9);
   eqv (eq_ty (ep 3 4 7)) (v 7) (v 8)].
Local Definition middle_change_type :=
  eqv (eq_ty (path cell (ep 2 3 6) [ep 3 4 7; ep 4 5 9]))
    (pf (path cell (ep 2 3 6) [ep 3 4 7; ep 4 5 9]))
    (pf (path cell (ep 2 3 6) [ep 3 4 8; ep 4 5 9])).
Local Definition middle_change := coh_ cell (ctx_of glue_top) middle_change_type (ids 11).
Local Definition glue_change x y evidence :=
  subst_tm middle_change (subs [v 0; v 1; v 4; v 2; v 6; v 3; pf (turn cell beta_left); pf x; pf y;
    pf alg_suffix; evidence]).
Local Definition inserted_left := thn cell beta_left assoc_left.
Local Definition inserted_right := thn cell beta_right assoc_right.
Local Definition after_reading := path cell alpha [side_right; turn cell buq].
Local Definition fully_read := path cell alpha [inserted_right; turn cell projected].
Local Definition insert_type :=
  eqv (eq_ty alg_from) (pf alg_from) (pf (glue inserted_left)).
Local Definition bare_context := Brep.take 14 algebra_context.
(* Use precisely the variables of each path calculation. For example
   insertion uses the path tree with the original triangle removed. *)
Local Fixpoint position_in x (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | y :: tail => if Nat.eqb x y then 0 else S (position_in x tail)
  end.
Local Definition coherence_on (G : Ctx K) (A : Ty K) indices :=
  let rename := subs (map (fun i => v (position_in i indices)) (seq 0 (len G))) in
  let shortened := ctx_of (map (fun i => subst_ty ((match lookup G i with Some B => B | None => star end)) rename) indices) in
  coh_ cell shortened (subst_ty A rename) (subs (map v indices)).
Local Definition insert_path := coherence_on bare_context insert_type (seq 0 8 ++ seq 9 5).
Local Definition reading_type := eqv (eq_ty after_reading) (pf after_reading) (pf fully_read).
Local Definition reading_prefix :=
  extend (Brep.take 17 algebra_context)
    (eqv (eq_ty side_right) (pf side_right) (pf inserted_right)).
Local Definition reading_context :=
  extend reading_prefix (eqv (eq_ty buq) (pf buq) (pf projected)).
Local Definition move_readings := coherence_on reading_context reading_type [0; 1; 2; 3; 5; 6; 7; 8; 10; 12; 13; 15; 16; 17; 18].
Local Definition collapse_type := eqv (eq_ty alg_to) (pf (glue fully_read)) (pf alg_to).
Local Definition collapse := coherence_on bare_context collapse_type (seq 0 11 ++ [12; 13]).
Local Definition algebra :=
  tr2 (v 0) (v 1) (v 4) (v 3)
    (pf alg_from) (pf (glue side_left)) (pf alg_to)
    (tr2 (v 0) (v 1) (v 4) (v 3) (pf alg_from) (pf (glue inserted_left)) (pf (glue side_left))
      insert_path (glue_change inserted_left side_left (csy side_left inserted_left (v 17))))
    (tr2 (v 0) (v 1) (v 4) (v 3) (pf (glue side_left)) (pf (glue fully_read)) (pf alg_to)
      (tr2 (v 0) (v 1) (v 4) (v 3) (pf (glue side_left)) (pf (glue after_reading)) (pf (glue fully_read))
        (glue_change side_left after_reading (v 20))
        (glue_change after_reading fully_read (subst_tm move_readings (subs (map v (seq 0 17) ++ [v 18; v 19])))))
      collapse).
Local Lemma algebra_ok : ok_tm K bare_kernel algebra_context algebra algebra_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Abbreviation G := pullback_transpose_context.
Local Abbreviation A := (v 0).
Local Abbreviation S0 := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Definition P := pull st A S0 f R u.
Local Definition q := mp W P transpose_map.
Local Definition up := mp P A (p_up st A S0 f R u).
Local Definition down := mp P R (p_down st A S0 f R u).
Local Definition f_map := mp A S0 f.
Local Definition u_map := mp R S0 u.
Local Definition a := mp W A (v 6).
Local Definition w := mp W R (v 7).
Local Definition triangle := eqn W S0 (tm (cmp a f_map)) (tm (cmp w u_map)) (v 8).
Local Definition display_triangle := eqn P S0 (tm (cmp up f_map)) (tm (cmp down u_map)) (p_cell st A S0 f R u).
Local Definition left_projection := eqn W A (tm a) (tm (cmp q up)) transpose_map_left.
Local Definition right_projection := eqn W R (tm w) (tm (cmp q down)) transpose_map_over.
Local Definition left_end := assoc cell q up f_map.
Local Definition right_end := assoc cell q down u_map.
Local Definition left_path := post_ cell left_projection f_map.
Local Definition right_path := post_ cell right_projection u_map.
Local Definition projected_cell := pre_ cell q display_triangle.
Local Definition left_side := PointMorphisms.side A S0 f q left_projection up.
Local Definition right_side := PointMorphisms.side R S0 u q right_projection down.
Local Definition moved_cell := PointMorphisms.buq q display_triangle.
Local Definition restore_args := subs [A; S0; f; R; u; W; transpose_map; v 7; pf (turn cell right_projection)].
Local Definition restored_triangle :=
  eqn W S0 (lhs left_end) (tm (cmp w u_map)) (subst_tm untransposed_pullback_triangle restore_args).
Local Definition short_triangle := path cell left_end [projected_cell; turn cell right_end; turn cell right_path].
Local Definition shifted_triangle := thn cell (turn cell left_path) triangle.

Local Definition normalize_args :=
  subs [W; S0; lhs left_end; rhs left_end; rhs right_end; lhs right_end; tm (cmp w u_map);
    pf (post_ cell (Equations.same cell (cmp q up)) f_map);
    pf (post_ cell (Equations.same cell (cmp q down)) u_map);
    pf left_end; pf projected_cell; pf right_end;
    pf (post_ cell (turn cell (turn cell right_projection)) u_map); pf right_path;
    subst_tm first_id (subs [W; A; S0; tm (cmp q up); f]);
    subst_tm first_id (subs [W; R; S0; tm (cmp q down); u]);
    subst_tm double (subs [W; R; S0; v 7; tm (cmp q down); u; pf right_projection])].
Local Definition compare_buq :=
  let H := ob 1 2 in
  let q := mp (v 0) (v 1) (v 3) in
  let z := eqn (v 1) (v 2) (v 4) (v 5) (v 6) in
  let a := PointMorphisms.buq q z in let b := pre_ cell q z in
  FibData.under cell [star; star; star; ob 0 1; H; H; eq_ty z] (eq_ty a) (pf a) (pf b)
    [W; P; S0; transpose_map; lhs display_triangle; rhs display_triangle; pf display_triangle].
Local Definition algebra_prefix :=
  subs [W; S0; lhs triangle; rhs triangle; lhs left_end; lhs right_end; rhs left_end; rhs right_end;
    pf triangle; pf left_path; pf right_path; pf left_end; pf right_end; pf projected_cell;
    pf left_side; pf right_side; pf moved_cell;
    PullLiftLoops.sdq (v 6) transpose_map (tm up) f transpose_map_left [W; P; A; S0];
    PullLiftLoops.sdq (v 7) transpose_map (tm down) u transpose_map_over [W; P; R; S0];
    compare_buq].
Local Definition algebra_args :=
  sub_extend algebra_prefix (PullLifts.lift_agree [A; S0; f; R; u] [W; v 6; v 7; v 8]).
Definition pullback_transpose_triangle :=
  tr2 W S0 (lhs left_end) (tm (cmp w u_map))
    (pf restored_triangle) (pf short_triangle) (pf shifted_triangle)
    (subst_tm normalize normalize_args) (subst_tm algebra algebra_args).
Theorem pullback_transpose_triangle_ok :
  ok_tm K bare_kernel G pullback_transpose_triangle
    (eqv (eq_ty restored_triangle) (pf restored_triangle) (pf shifted_triangle)).
Proof.
  assert (norm : ok_sub K bare_kernel G normalize_args normal_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  assert (alg : ok_sub K bare_kernel G algebra_args algebra_context).
  { apply ok_snoc; [|exact PullLifts.pull_agree].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)). vm_compute. reflexivity. }
  let D := constr:(ctx_of [star; star; ob 0 1; ob 0 1;
    eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3);
    eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 6)]) in
  let j := constr:(tr2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) in
  assert (join : ok_tm K bare_kernel D j (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6))) by
    (refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity);
  let prefix := constr:(subs [W; S0; lhs left_end; tm (cmp w u_map);
    pf restored_triangle; pf short_triangle; pf shifted_triangle]) in
  let args := constr:(sub_extend (sub_extend prefix (subst_tm normalize normalize_args)) (subst_tm algebra algebra_args)) in
  assert (typed : ok_sub K bare_kernel G args D) by
    (apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ alg eq_refl _ _ algebra_ok)];
     apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ norm eq_refl _ _ normalize_ok)];
     apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity);
  exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ join).
Qed.
Print Assumptions pullback_transpose_triangle_ok.
