(* The reconstruction path of a pullback map retains the ordinary
   lift comparison on its right projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.Structures Core.StructureNames Core.LastLifts Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms
  Core.PullbackReconstruction
  Core.PathAssociativity Core.PullbackCompositionBoundary.
From CaTTExp Require Import Core.ConeUnitProjection Core.ProjectedPathJoin.
From CaTTExp Require Core.CoverPoints Core.PullLifts Core.PullLiftLoops.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cp := (path cell).
Local Abbreviation ct := (turn cell).
Local Abbreviation ca := (assoc cell).
Local Abbreviation cpre := (pre_ cell).
Local Abbreviation cpost := (post_ cell).

(* Push the path from q to q ; l through the projection. *)
Module ProjectBridge.
Local Definition q := mpv 0 1 3.
Local Definition l := mpv 1 1 4.
Local Definition p := mpv 1 2 5.
Local Definition rho := eqvv 1 1 (tm l) (unit_ star (v 1)) 6.
Local Definition b := eqvv 1 2 (tm p) (tm (cmp l p)) 7.
Local Definition rho_at_base := cpost rho p.
Local Definition D : list (Ty K) :=
  [star; star; star; ob 0 1; ob 1 1; ob 1 2; eq_ty rho; eq_ty b;
    eqv (eq_ty rho_at_base) (pf rho_at_base) (pf (cp (ct b) [ct (one_l cell p)]))].
Local Definition idp := id_ (v 1).
Local Definition hop := cp (ct (one_r cell q)) [ct (cpre q rho)].
Local Definition bind := cp (cpre q b) [ct (ca q l p)].
Local Definition hop_at_base := cpost hop p.

Local Definition start := cpost (ct (one_r cell q)) p.
Local Definition fold := ca q idp p.
Local Definition prep := cpre q (ct (one_l cell p)).
Local Definition mid := cpost (ct (cpre q rho)) p.
Local Definition triangle :=
  let f := mpv 0 1 3 in let g := mpv 1 2 4 in
  let left := cpost (ct (one_r cell f)) g in
  let right := cp (cpre f (ct (one_l cell g))) [ct (ca f (id_ (v 1)) g)] in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2]
    (eq_ty left) (pf left) (pf right) [v 0; v 1; v 2; tm q; tm p].

Local Definition mid_raw := cpost (cpre q rho) p.
Local Definition mid_front := ca q l p.
Local Definition mid_back := cpre q rho_at_base.
Local Definition naturally :=
  subst_tm PathAssociativity.MiddleNaturality.assoc_middle_naturality
    (subs [v 0; v 1; v 1; v 2; tm q; tm l; tm idp; pf rho; tm p]).
Local Definition raw_normal :=
  let H := ob 0 1 in
  let f := eqvv 0 1 (v 2) (v 3) 5 in let g := eqvv 0 1 (v 3) (v 4) 6 in
  let x := eqvv 0 1 (v 2) (v 4) 7 in
  FibData.under cell [star; star; H; H; H; eq_ty f; eq_ty g; eq_ty x;
    eqv (eq_ty x) (pf (cp f [g])) (pf x)] (eq_ty f) (pf f) (pf (cp x [ct g]))
    [v 0; v 2; lhs mid_raw; rhs mid_raw; rhs fold; pf mid_raw; pf fold; pf (cp mid_front [mid_back]); naturally].

Local Definition unwhisker_inv :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let a := mpv 5 0 6 in let m := mpv 1 7 8 in
  let left := cpost (ct (cpre a x)) m in let right := ct (cpost (cpre a x) m) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x; star; ob 5 0; star; ob 1 7]
    (eq_ty left) (pf left) (pf right)
    [v 1; v 1; lhs rho; rhs rho; pf rho; v 0; tm q; v 2; tm p].

Local Definition prep_back := cpre q (ct b).
Local Definition move_unit :=
  let x := eqvv 1 2 (v 4) (v 5) 7 in let y := eqvv 1 2 (v 5) (v 6) 8 in
  let a := mpv 0 1 3 in let d := eqvv 1 2 (v 4) (v 6) 9 in
  let moved := cpre a d in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 1 2;
    eq_ty x; eq_ty y; eq_ty d; eqv (eq_ty d) (pf d) (pf (cp x [y]))]
    (eq_ty moved) (pf moved) (pf (cp (cpre a x) [cpre a y]))
    [v 0; v 1; v 2; tm q; lhs rho_at_base; tm p; rhs rho_at_base;
     pf (ct b); pf (ct (one_l cell p)); pf rho_at_base; v 8].

Local Definition move_reverse :=
  let H := ob 0 1 in
  let x := eqvv 0 1 (v 2) (v 3) 5 in let y := eqvv 0 1 (v 3) (v 4) 6 in
  let z := eqvv 0 1 (v 2) (v 4) 7 in
  let D := [star; star; H; H; H; eq_ty x; eq_ty y; eq_ty z; eqv (eq_ty z) (pf z) (pf (cp x [y]))] in
  FibData.under cell D (eq_ty (ct z)) (pf (ct z)) (pf (cp (ct y) [ct x]))
    [v 0; v 2; lhs prep_back; rhs prep_back; rhs prep;
      pf prep_back; pf prep; pf mid_back; move_unit].

Local Definition inversion :=
  let H := ob 0 1 in
  let e := eqvv 0 1 (v 2) (v 3) 4 in let f := eqvv 0 1 (v 2) (v 3) 5 in
  let normalized := cp mid_front [mid_back; ct fold] in
  let expanded := cp fold [ct mid_back; ct mid_front] in
  let invert := FibData.under cell [star; star; H; H; eq_ty e; eq_ty f; eqv (eq_ty e) (pf e) (pf f)]
    (eq_ty (ct e)) (pf (ct e)) (pf (ct f))
    [v 0; v 2; lhs mid_raw; rhs mid_raw; pf mid_raw; pf normalized; raw_normal] in
  let a := eqvv 0 1 (v 2) (v 3) 6 in let b0 := eqvv 0 1 (v 3) (v 4) 7 in
  let c := eqvv 0 1 (v 5) (v 4) 8 in
  let left := ct (cp a [b0; ct c]) in let right := cp c [ct b0; ct a] in
  let rebracket := FibData.under cell [star; star; H; H; H; H; eq_ty a; eq_ty b0; eq_ty c]
    (eq_ty left) (pf left) (pf right)
    [v 0; v 2; lhs mid_front; rhs mid_front; rhs mid_back; lhs fold; pf mid_front; pf mid_back; pf fold] in
  PullbackCompositionBoundary.join (ct mid_raw) (ct normalized) expanded invert rebracket.

Local Definition mid_expanded :=
  let step := cp fold [ct mid_back; ct mid_front] in
  let expected := cp fold [ct prep; ct prep_back; ct mid_front] in
  let move_middle :=
    CoverPoints.calc [(0, true, fold); (1, true, ct prep); (2, true, ct prep_back); (3, true, ct mid_front)]
      [(1, 3, ct mid_back, (fun g _ => cp (g 1) [g 2]), move_reverse)]
      (fun g s => cp (g 0) [s 0; g 3])
      (fun g _ => cp (g 0) [g 1; g 2; g 3]) in
  PullbackCompositionBoundary.join mid (ct mid_raw) expected unwhisker_inv
    (PullbackCompositionBoundary.join (ct mid_raw) step expected inversion move_middle).

Local Definition normalize_hop :=
  let e := eqvv 0 1 (v 2) (v 3) 6 in let f := eqvv 0 1 (v 3) (v 4) 7 in
  let k := mpv 1 5 8 in
  let left := cpost (cp e [f]) k in let right := cp (cpost e k) [cpost f k] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; star; eq_ty e; eq_ty f; ob 1 5]
    (eq_ty left) (pf left) (pf right)
    [v 0; v 1; lhs (ct (one_r cell q)); rhs (ct (one_r cell q)); lhs (cpre q rho); v 2;
     pf (ct (one_r cell q)); pf (ct (cpre q rho)); tm p].

Local Definition prep_beta := cpre q b.
Local Definition inv_prep_back :=
  let r := pre_reverse q b in
  let expected := ct (ct prep_beta) in
  let H := ob 0 1 in let x := eqvv 0 1 (v 2) (v 3) 4 in let y := eqvv 0 1 (v 2) (v 3) 5 in
  let moved := FibData.under cell [star; star; H; H; eq_ty x; eq_ty y; eqv (eq_ty x) (pf x) (pf y)]
    (eq_ty (ct x)) (pf (ct x)) (pf (ct y))
    [v 0; v 2; lhs prep_back; rhs prep_back; pf prep_back; pf (ct prep_beta); r] in
  PullbackCompositionBoundary.join (ct prep_back) expected prep_beta
    moved (reverse_equality prep_beta expected (reverse_path prep_beta)).
Definition bridge_before_fusion :=
  CoverPoints.calc [(0, true, prep_beta); (1, true, ct mid_front); (0, true, prep); (3, false, fold)]
    [(0, 4, start, (fun g _ => cp (g 2) [ct (g 3)]), triangle);
     (0, 1, ct prep_back, (fun g _ => g 0), inv_prep_back);
     (4, 2, mid, (fun g s => cp (g 3) [ct (g 2); s 1; g 1]), mid_expanded);
     (0, 2, hop_at_base, (fun _ s => cp (s 0) [s 2]), normalize_hop)]
    (fun _ s => s 3) (fun g _ => cp (g 0) [g 1]).
Theorem bridge_before_fusion_ok :
  ok_tm K bare_kernel (ctx_of D) bridge_before_fusion
    (eqv (eq_ty hop_at_base) (pf hop_at_base) (pf bind)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ProjectBridge.
Print Assumptions ProjectBridge.bridge_before_fusion_ok.

Module Reconstruct.
Local Abbreviation G := pullback_reconstruction_context.
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation W := (v 5).
Local Definition p := (v 2).
Local Definition u := (v 4).
Local Definition P := pull st A B p R u.
Local Definition q := mp W P (v 6).
Local Definition l := mp P A (p_up st A B p R u).
Local Definition r := mp P R (p_down st A B p R u).
Local Definition r0 := cmp q r.
Local Definition span := [A; B; p; R; u].
Local Definition cone := [W; reconstructed_left; reconstructed_right; reconstructed_cell].
Local Definition generators := [P; tm l; tm r; p_cell st A B p R u].
Local Definition canonical := mp P P (pair_ st A B p R u P (tm l) (tm r) (p_cell st A B p R u)).
Local Definition unit := eqn P P (tm canonical) (tm (id_ P))
  (last_unit st cell bare_same (@multimap Empty_set) 5 PullLifts.PS span).
Local Definition base_beta := lk 5 PullLifts.PS span generators 7 R.
Local Definition base_args :=
  subs [W; P; R; tm q; tm canonical; tm r; pf unit; pf base_beta;
    subst_tm (generated_cone_unit_projection false true) (ids 5)].
Local Definition first := cp (ct (one_r cell q)) [ct (cpre q unit)].
Local Definition first_base := cpost first r.
Local Definition overlap := cp (cpre q base_beta) [ct (ca q canonical r)].
Local Definition front := same cell r0.
Local Definition before_fusion :=
  subst_tm ProjectBridge.bridge_before_fusion base_args.
Local Definition first_projected :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let y := eqvv 0 1 (v 2) (v 3) 5 in
  let D := [star; star; ob 0 1; ob 0 1; eq_ty x; eq_ty y; eqv (eq_ty x) (pf x) (pf y)] in
  FibData.under cell D (eq_ty x) (pf x) (pf (cp (same cell (lhs_m x)) [y]))
    [W; R; lhs first_base; rhs first_base; pf first_base; pf overlap; before_fusion].

Local Definition compatibility := eqv (hom W B)
  (comp W A reconstructed_left B p) (comp W R reconstructed_right B u).
Local Definition fusion_args := subs (span ++ cone ++ generators ++
  [tm q; pf (same cell (cmp q l)); pf front; refl_ cell compatibility reconstructed_cell]).
Local Definition middle := mp W P reconstructed_map.
Local Definition fusion := eqn W P (tm (cmp q canonical)) (tm middle) (subst_tm PullLiftLoops.PFs fusion_args).
Local Definition back := lk 5 PullLifts.PS span cone 7 R.
Local Definition FKK := sub_extend (ids 16) PullLiftLoops.FKK.
Local Definition fused_projected :=
  subst_tm (subst_tm PullLifts.PAd FKK) fusion_args.
Local Definition q_turn := cpre q (ct base_beta).
Local Definition in_middle := cp (ca q canonical r) [q_turn].
Local Definition concat_inv :=
  let H := ob 0 1 in let x := eqvv 0 1 (v 2) (v 3) 5 in let y := eqvv 0 1 (v 4) (v 3) 6 in
  let z := eqvv 0 1 (v 3) (v 2) 7 in
  let left := cp y [z] in let right := ct (cp x [ct y]) in
  FibData.under cell [star; star; H; H; H; eq_ty x; eq_ty y; eq_ty z;
    eqv (eq_ty z) (pf z) (pf (ct x))]
    (eq_ty left) (pf left) (pf right)
    [W; R; lhs (cpre q base_beta); rhs (cpre q base_beta); lhs (ca q canonical r);
      pf (cpre q base_beta); pf (ca q canonical r); pf q_turn; pre_reverse q base_beta].
Local Definition second_projected :=
  let projected := cpost fusion r in
  CoverPoints.calc [(0, true, ca q canonical r); (1, true, q_turn); (2, true, back)]
    [(0, 2, ct overlap, (fun g _ => cp (g 0) [g 1]),
       reverse_equality in_middle (ct overlap) concat_inv);
     (0, 3, projected, (fun g _ => cp (g 0) [g 1; ct (same cell (rhs_m (g 1))); g 2]),
       fused_projected)]
    (fun _ s => s 1) (fun g s => cp (s 0) [g 2]).

Local Definition arguments :=
  subs [W; P; R; tm r; tm q; tm (cmp q canonical); tm middle; pf first; pf fusion;
    tm r0; pf front; pf overlap; pf back; first_projected; second_projected].
Local Definition projected := cpost (eqn W P (tm q) reconstructed_map pullback_reconstruction) r.
Local Definition remove_identity :=
  let H := ob 0 1 in let a := eqvv 0 1 (v 2) (v 3) 4 in
  FibData.under cell [star; star; H; H; eq_ty a]
    (eq_ty a) (pf (cp (same cell (lhs_m a)) [a])) (pf a)
    [W; R; lhs back; rhs back; pf back].
Definition reconstructed_right_projection :=
  PullbackCompositionBoundary.join projected (cp front [back]) back
    (subst_tm projected_path_join arguments) remove_identity.
Definition reconstructed_right_projection_type :=
  eqv (eq_ty projected) (pf projected) (pf back).

Theorem reconstructed_right_projection_ok :
  ok_tm K bare_kernel G reconstructed_right_projection reconstructed_right_projection_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Reconstruct.

Print Assumptions Reconstruct.reconstructed_right_projection_ok.
