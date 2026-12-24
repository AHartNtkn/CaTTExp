(* Read the raw comparison of a first-signature loop after
   postcomposition, retaining its comparison at the single endpoint. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.StructureNames Core.PointMorphisms Core.ConstantTargets Core.GroupoidFibrations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation W := (v 0).
Local Abbreviation A := (v 1).
Local Abbreviation B := (v 4).
Local Abbreviation f := (v 2).
Local Abbreviation g := (v 5).
Local Abbreviation h := (v 6).
Local Definition H := hom W A.
Local Definition alpha := arr H f f.
Definition loop_signature := ctx_of [star; star; H; alpha].
Local Abbreviation E := loop_signature.
Local Definition prefix := Brep.take 3 E.
Local Definition point_prefix := Brep.take 2 E.
Local Definition point_src := [W; A].
Local Definition point_tgt := [B].
Local Definition point_map := [h].
Local Definition transported_point_type := hom W (v 2).
Local Definition point_natural :=
  along st 1 point_prefix transported_point_type point_src point_tgt point_map f.
Local Definition point_carried :=
  carried st cell 1 point_prefix W 1 point_src point_tgt point_map f [unit_ star A].
Local Definition point_ar := eqn W B point_natural (comp W A f B h) point_carried.
Local Definition point_cmp := eqn W B point_natural g (v 7).
Definition loop_morphism_point := thn cell (turn cell point_ar) point_cmp.
Local Definition carried_loop :=
  whisker W A f f (v 3) B h.
Local Definition moved_loop := carry W B g g (rhs point_ar) (rhs point_ar)
  (pf (turn cell loop_morphism_point)) (pf (turn cell loop_morphism_point)) carried_loop.

Local Definition lhs_loop := raw_c 1 E 3.
Local Definition typ_loop := raw_t 1 E 3.
Local Definition motive := eqv typ_loop lhs_loop moved_loop.
Local Definition framed_index := over_frame prefix alpha motive.
Local Definition id_args := subs (Row 0 4 ++ Row 1 2 ++ PointMorphisms.ones 1 E 3).
Local Definition at_id t := subst_tm t id_args.
Local Definition id_h := unit_ star A.
Local Definition id_carried_pt := comp W A f A id_h.
Local Definition point_beta :=
  along_one st 1 point_prefix transported_point_type point_src f.
Local Definition constant_point_beta :=
  kn_beta 1 (over_frame point_prefix H (carried_C st 1 point_prefix W 1))
    (point_src ++ [f; then_one cell W A (at_id point_natural) f point_beta]).
Local Definition point_at_id :=
  eqn W A id_carried_pt f (at_id (pf loop_morphism_point)).
Local Definition right_unit := one_r cell (mp W A f).
Local Definition normalize_point :=
  let H0 := ob 0 1 in
  let f0 := mp (v 0) (v 1) (v 3) in
  let i := tm (cmp f0 (id_ (v 1))) in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let q := eqn (v 0) (v 1) (v 2) i (v 5) in
  let raw := thn cell (turn cell q) p in
  FibData.under cell
    [star; star; H0; H0; eq_ty p; eq_ty q;
      eqv (eq_ty q) (pf q) (then_one cell (v 0) (v 1) (v 2) (v 3) (v 4))]
    (eq_ty raw) (pf raw) (pf (one_r cell f0))
    [W; A; at_id point_natural; f; point_beta; at_id point_carried; constant_point_beta].

Local Definition at_id_loop := whisker W A f f (v 3) A id_h.
Local Definition unit_transported :=
  carry W A f f id_carried_pt id_carried_pt
    (pf (turn cell right_unit)) (pf (turn cell right_unit)) at_id_loop.
Local Definition normalize_arrow :=
  let f0 := mp (v 0) (v 1) (v 2) in
  let g0 := mp (v 0) (v 1) (v 3) in
  let p := eqn (v 0) (v 1) (tm (cmp f0 (id_ (v 1)))) (tm f0) (v 5) in
  let q := eqn (v 0) (v 1) (tm (cmp g0 (id_ (v 1)))) (tm g0) (v 6) in
  let H0 := ob 0 1 in let T := arr H0 (tm f0) (tm g0) in
  let a := whisker (v 0) (v 1) (tm f0) (tm g0) (v 4) (v 1) (tm (id_ (v 1))) in
  let move p q := carry (v 0) (v 1) (rhs p) (rhs q) (lhs p) (lhs q)
    (pf (turn cell p)) (pf (turn cell q)) a in
  FibData.under cell [star; star; H0; H0; T; eq_ty p; eq_ty q;
     eqv (eq_ty p) (pf p) (pf (one_r cell f0));
     eqv (eq_ty q) (pf q) (pf (one_r cell g0))]
    T (move (one_r cell f0) (one_r cell g0)) (move p q)
    [W; A; f; f; v 3; pf point_at_id; pf point_at_id; normalize_point; normalize_point].
Local Definition identity_arrow :=
  let f0 := mp (v 0) (v 1) (v 2) in
  let g0 := mp (v 0) (v 1) (v 3) in
  let p := one_r cell f0 in let q := one_r cell g0 in
  let H0 := ob 0 1 in let T := arr H0 (tm f0) (tm g0) in
  let a := whisker (v 0) (v 1) (tm f0) (tm g0) (v 4) (v 1) (tm (id_ (v 1))) in
  FibData.under cell [star; star; H0; H0; T] T (v 4)
    (carry (v 0) (v 1) (rhs p) (rhs q) (lhs p) (lhs q) (pf (turn cell p)) (pf (turn cell q)) a) [W; A; f; f; v 3].
Local Definition arrow_beta :=
  kn_beta 1 (raw_head 1 E 3 alpha) (Row 0 3 ++ [v 3]).
Local Definition join_arrows W A f g x y z p q :=
  let T := arr (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; T; T; T; eqv T (v 4) (v 5); eqv T (v 5) (v 6)]
    T (v 4) (v 6) [W; A; f; g; x; y; z; p; q].
Local Definition centre :=
  join_arrows W A f f (at_id lhs_loop) (v 3) (at_id moved_loop) arrow_beta
    (join_arrows W A f f (v 3) unit_transported (at_id moved_loop) identity_arrow normalize_arrow).
Local Lemma centre_ok : ok_tm K bare_kernel E centre (subst_ty motive id_args).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition read_component k :=
  comp_ty st cell bare_same mm 1 E k (match lookup E k with Some t => t | None => star end)
    (ids 4) (subs [W; B; g]) (fun i => v (6 + (i - 1))) (fun i => v (6 + (i - 1))).
Definition loop_comparison_context :=
  fold_left (@extend K) [star; hom W B; hom A B; read_component 2] E.
Definition loop_raw_comparison :=
  former (st (mk_st s_nat true 1 0)) framed_index (sub_extend (ids 8) centre).
Theorem loop_raw_comparison_ok :
  ok_tm K bare_kernel loop_comparison_context loop_raw_comparison motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions loop_raw_comparison_ok.
