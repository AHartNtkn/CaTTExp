(* The image of a map with a section is everything: for a : G → H and s : H → G with s ; a ≡ 1, the map
   Im(a) → H is invertible ([inv_c_ok], [inv_d_ok]), in the table of Core/Fill.v. The inverse is s ; η. One composite is
   s ; a ≡ 1. The other is a map Im(a) → Im(a) over H, so it is joined to 1 by the entry t of Im. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.Equations Core.LastLifts Core.Fill.
Import ListNotations.
Local Abbreviation K := Fill.K. Local Abbreviation T := Fill.T.
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Local Notation cell := (@rule fill_name). Local Notation st := (@structure fill_name).
Local Notation path := (path cell). Local Notation turn := (turn cell). Local Notation pre_ := (pre_ cell). Local Notation post_ := (post_ cell).
Local Notation assoc := (assoc cell). Local Notation one_l := (one_l cell). Local Notation one_r := (one_r cell).
Definition Dim : Ctx K := ctx [star; star; ob 0 1; ob 1 0; eqv (ob 1 1) (comp (v 1) (v 0) (v 3) (v 1) (v 2)) (unit_ star (v 1))].
Definition I := Im (v 0) (v 1) (v 2). Definition t_ := to_ (v 0) (v 1) (v 2).
Definition s_ := mp (v 1) (v 0) (v 3). Definition a_ := mp (v 0) (v 1) (v 2).
Definition eta_ := mp (v 0) I (im im_eta (v 0) (v 1) (v 2)).
Definition back := cmp s_ eta_.
(* back ; t ≡ 1 *)
Definition back_t := path (assoc s_ eta_ t_) [pre_ s_ (eqn (v 0) (v 1) (tm (cmp eta_ t_)) (v 2) (im im_eta_over (v 0) (v 1) (v 2))); eqn (v 1) (v 1) (tm (cmp s_ a_)) (unit_ star (v 1)) (v 4)].
(* t ; back ≡ 1: both are maps over H, so they are joined *)
Definition a1 := cmp t_ back. Definition i1 := id_ (K := K) I.
Definition cc_ := path (assoc t_ back t_) [pre_ t_ back_t; one_r t_; turn (one_l t_)].
Definition PP := pull st I (v 1) (tm t_) I (tm t_).
Definition pr := mp I PP (pair_ st I (v 1) (tm t_) I (tm t_) I (tm a1) (tm i1) (pf cc_)).
Definition up := mp PP I (p_up st I (v 1) (tm t_) I (tm t_)). Definition down := mp PP I (p_down st I (v 1) (tm t_) I (tm t_)).
Definition t_back := path (eqn I I (tm a1) (tm (cmp pr up)) (pair_up st cell I (v 1) (tm t_) I (tm t_) I (tm a1) (tm i1) (pf cc_)))
  [pre_ pr (eqn PP I (tm up) (tm down) (im im_join (v 0) (v 1) (v 2)));
   turn (eqn I I (tm i1) (tm (cmp pr down)) (pair_down st cell I (v 1) (tm t_) I (tm t_) I (tm a1) (tm i1) (pf cc_)))].
Definition inv_c := inverse_of cell I (v 1) (tm t_) (tm back) (pf back_t) (pf t_back).
Definition inv_d := inverse_arrow cell I (v 1) (tm t_) (tm back) (pf back_t) (pf t_back).
Example back_t_ok : checks Dim (pf back_t) (eq_ty back_t) = true. Proof. vm_compute. reflexivity. Qed.
Example t_back_ok : checks Dim (pf t_back) (eqv (hom I I) (tm (cmp t_ back)) (unit_ star I)) = true. Proof. vm_compute. reflexivity. Qed.
Example inv_c_ok : checks Dim inv_c (eqv star I (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example inv_d_ok : checks Dim inv_d (eqv (hom I (v 1)) (bar_ I (v 1) inv_c) (tm t_)) = true. Proof. vm_compute. reflexivity. Qed.
