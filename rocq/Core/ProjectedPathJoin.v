(* Cancel the intermediate projection path when joining two paths
   of maps. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Definition p := mp (v 1) (v 2) (v 3).
Local Definition f := mp (v 0) (v 1) (v 4).
Local Definition g := mp (v 0) (v 1) (v 5).
Local Definition h := mp (v 0) (v 1) (v 6).
Local Definition e := eqn (v 0) (v 1) (tm f) (tm g) (v 7).
Local Definition d := eqn (v 0) (v 1) (tm g) (tm h) (v 8).
Local Definition front := eqn (v 0) (v 2) (tm (cmp f p)) (v 9) (v 10).
Local Definition overlap := eqn (v 0) (v 2) (v 9) (tm (cmp g p)) (v 11).
Local Definition back := eqn (v 0) (v 2) (v 9) (tm (cmp h p)) (v 12).
Local Definition projected_e := post_ cell e p.
Local Definition projected_d := post_ cell d p.
Local Definition projected_join := post_ cell (thn cell e d) p.

Definition projected_path_join_context :=
  ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; eq_ty e; eq_ty d; ob 0 2;
    eq_ty front; eq_ty overlap; eq_ty back;
    eqv (eq_ty projected_e) (pf projected_e) (pf (thn cell front overlap));
    eqv (eq_ty projected_d) (pf projected_d) (pf (thn cell (turn cell overlap) back))].
Definition projected_path_join_type :=
  eqv (eq_ty projected_join) (pf projected_join) (pf (thn cell front back)).
Local Definition post_composite :=
  thn cell projected_e projected_d.
Local Definition distribute :=
  FibData.under cell
    [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; eq_ty e; eq_ty d]
    (eq_ty projected_join) (pf projected_join) (pf post_composite) (map v (seq 0 9)).

Local Definition cancel_overlap :=
  let H := ob 0 1 in
  let p i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  let a := p 2 3 6 in let b := p 3 4 7 in let c := p 3 5 8 in
  let l := p 2 4 9 in let r := p 4 5 10 in
  FibData.under cell [star; star; H; H; H; H; eq_ty a; eq_ty b; eq_ty c; eq_ty l; eq_ty r;
    eqv (eq_ty l) (pf l) (pf (thn cell a b));
    eqv (eq_ty r) (pf r) (pf (thn cell (turn cell b) c))]
    (eqv H (v 2) (v 5)) (pf (thn cell l r)) (pf (thn cell a c))
    [v 0; v 2; lhs front; lhs overlap; rhs overlap; rhs back;
     pf front; pf overlap; pf back; pf projected_e; pf projected_d; v 13; v 14].

Definition projected_path_join :=
  let H := ob 0 1 in let T := eqv H (v 2) (v 3) in
  FibData.under cell
    [star; star; H; H; T; T; T; eqv T (v 4) (v 5); eqv T (v 5) (v 6)] T (v 4) (v 6)
    [v 0; v 2; lhs front; rhs back; pf projected_join; pf post_composite;
      pf (thn cell front back); distribute; cancel_overlap].

Theorem projected_path_join_ok :
  ok_tm K bare_kernel projected_path_join_context projected_path_join projected_path_join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions projected_path_join_ok.
