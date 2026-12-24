(* Reflection into groupoids, with the comparison of two maps and its
   prescribed projection along the unit. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Cells Core.Subst Core.Equations Core.CarrierData
  Core.Structures Core.StructureNames Core.StructuresGrpd.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Definition mpv a b f := mp (v a) (v b) (v f).

Local Definition prefix := ctx_of (K := K) [star; star; ob 0 1].
Local Definition data := ctx_of [datum_c st (v 1); datum_r st cell (v 1) 3].
Definition free_groupoid_signature := app_ctx prefix data.
Local Abbreviation E := free_groupoid_signature.
Local Definition ix := d_ctx prefix [] (d_ctx data [] d_nil).

Definition free_groupoid_object X := at_head st s_form true 1 1 ix (subs [X]).
Definition free_groupoid_unit X := at_head st s_gen true 1 2 ix (subs [X]).
Definition free_groupoid_comparison X := at_head st s_gen true 1 3 ix (subs [X]).
Definition free_groupoid_arrow_law X := at_head st s_gen true 1 4 ix (subs [X]).
Definition free_groupoid_factor s := at_head st s_lift true 1 1 ix s.

(* The comparison of the raw naturality of a map with postcomposition
   only needs the two object entries. The map itself is held in the frame. *)
Local Definition object_signature := ctx_of (K := K) [star; star].
Local Definition map_frame := ctx_of (K := K) [star; star; ob 0 1].
Local Definition map_naturality_index :=
  nat_head st cell bare_same (@multimap Empty_set) 1 object_signature 2 (ob 0 1).
Local Definition carried X Y Z a h :=
  former (st (mk_st s_nat true 1 0)) map_naturality_index (subs [X; Y; Z; h; a]).
Local Definition generic_move_type :=
  eqv (ob 0 3) (carried (v 0) (v 1) (v 3) (v 2) (v 4))
    (comp (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Definition move_index := d_ctx object_signature []
  (d_ctx map_frame [] (d_sub (ids 2) (d_ty generic_move_type d_nil))).
Local Definition map_move_centre :=
  let a := mpv 0 1 2 in
  let A := eqn (v 0) (v 1) (carried (v 0) (v 1) (v 1) (v 2) (tm (id_ (v 1)))) (v 2)
    (former (st (mk_st s_nat_beta true 1 0)) map_naturality_index (ids 3)) in
  pf (thn cell A (turn cell (one_r cell a))).
Local Definition generic_move :=
  former (st (mk_st s_nat true 1 0)) move_index (sub_extend (ids 5) map_move_centre).
Local Definition move a h :=
  subst_tm generic_move (subs [dom a; cod_ a; tm a; cod_ h; tm h]).

Local Definition move_context := ctx_of (K := K) [star; star; ob 0 1; star; ob 1 3].
Local Lemma generic_move_ok : ok_tm K bare_kernel move_context generic_move generic_move_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition X := v 0.
Local Definition F := free_groupoid_object X.
Local Definition Y := v 1.
Local Definition eta := mp X F (free_groupoid_unit X).
Local Definition lifting := free_groupoid_factor (ids 5).
Local Definition raw_lift_law := at_head st s_lift_cell true 1 2 ix (ids 5).
Local Definition normal_component (h : map_ (K := K)) (raw : Tm K) :=
  let raw_source := carried X F Y (tm eta) (tm h) in
  let old := eqn X Y raw_source (v 2) raw in
  let move_law := eqn X Y raw_source (tm (cmp eta h)) (move eta h) in
  pf (thn cell (turn cell move_law) old).
Definition free_groupoid_factor_comparison := normal_component (mp F Y lifting) raw_lift_law.
Local Definition lift_over := eqn X Y (tm (cmp eta (mp F Y lifting))) (v 2) free_groupoid_factor_comparison.

Theorem free_groupoid_factor_law_ok :
  ok_tm K bare_kernel E free_groupoid_factor_comparison (eq_ty lift_over).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition C := eqv (hom F Y) (v 5) lifting.
Local Definition unit_ix := d_ctx prefix [] (d_ctx data [] (d_ty C d_nil)).
Local Definition centre := refl_ cell (hom F Y) lifting.
Local Definition contraction := lift_sub_d st true 1 ix E 3.
Local Definition free_unit := former (st (mk_st s_unit true 1 0)) unit_ix (sub_extend (ids 7) centre).
Local Definition unit_beta := former (st (mk_st s_unit_beta true 1 0)) unit_ix (sub_extend (ids 5) centre).
Definition free_groupoid_map_cone_context := ucx_d st cell bare_same (@multimap Empty_set) true 1 ix E 3.

Theorem free_groupoid_map_unit_ok :
  ok_tm K bare_kernel free_groupoid_map_cone_context free_unit C.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition h := mp F Y (v 5).
Local Definition source_over := eqn X Y (tm (cmp eta h)) (v 2) (normal_component h (v 6)).
Local Definition unit_eq := eqn F Y (tm h) lifting free_unit.
Local Definition projected := pre_ cell eta unit_eq.
Local Definition expected := thn cell source_over (turn cell lift_over).
Definition free_groupoid_unit_over_type :=
  eqv (eq_ty projected) (pf projected) (pf expected).

Local Definition centre_over_comparison :=
  let g := mpv 0 1 3 in
  let b := mpv 1 2 4 in
  let r := eqn (v 1) (v 2) (v 4) (v 4) (v 5) in
  let L := eqn (v 0) (v 2) (tm (cmp g b)) (v 7) (v 8) in
  let d := pre_ cell g r in
  let expect := thn cell L (turn cell L) in
  FibData.under cell
    [star; star; star; ob 0 1; ob 1 2; eq_ty r;
      eqv (eq_ty r) (pf r) (refl_ cell (ob 1 2) (v 4)); ob 0 2; eq_ty L]
    (eq_ty d) (pf d) (pf expect)
    [X; F; Y; tm eta; lifting; subst_tm free_unit contraction; unit_beta; v 2; free_groupoid_factor_comparison].

Definition free_groupoid_map_unit_over :=
  former (st (mk_st s_unit true 1 0))
    (d_ctx prefix [] (d_ctx data [] (d_ty free_groupoid_unit_over_type d_nil)))
    (sub_extend (ids 7) centre_over_comparison).

Theorem free_groupoid_map_unit_over_ok :
  ok_tm K bare_kernel free_groupoid_map_cone_context free_groupoid_map_unit_over
    free_groupoid_unit_over_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions generic_move_ok.
Print Assumptions free_groupoid_factor_law_ok.
Print Assumptions free_groupoid_map_unit_ok.
Print Assumptions free_groupoid_map_unit_over_ok.

(* Two maps into a groupoid are joined by a prescribed path after
   restriction to the ungraded source. *)
Local Definition g := mp F Y (v 5).
Local Definition agreement := eqn X Y (tm (cmp eta (mp F Y (v 4)))) (tm (cmp eta g)) (v 6).
Definition free_groupoid_maps_context :=
  ctx_of [star; star; datum_c st Y; datum_r st cell Y 2; hom F Y; hom F Y; eq_ty agreement].
Local Definition f := mp F Y (v 4).
Local Definition centre_map := tm (cmp eta g).
Local Definition centre_arguments := subs [X; Y; centre_map; v 2; v 3].
Local Definition lifted_map := free_groupoid_factor centre_arguments.
Local Definition lifted_over :=
  subst_tm free_groupoid_factor_comparison centre_arguments.

Local Definition raw_component a (p : eq_ (K := K)) :=
  let moved := eqn X Y (carried X F Y (tm eta) (tm a)) (tm (cmp eta a)) (move eta a) in
  pf (thn cell moved p).
Local Definition same_ := Equations.same cell (cmp eta g).
Local Definition first_arguments :=
  subs [X; Y; centre_map; v 2; v 3; tm f; raw_component f agreement].
Local Definition second_arguments :=
  subs [X; Y; centre_map; v 2; v 3; tm g; raw_component g same_].
Local Definition first_unit := eqn F Y (tm f) lifted_map (subst_tm free_unit first_arguments).
Local Definition second_unit := eqn F Y (tm g) lifted_map (subst_tm free_unit second_arguments).
Definition free_groupoid_maps_path := pf (thn cell first_unit (turn cell second_unit)).
Local Definition maps_path := eqn F Y (tm f) (tm g) free_groupoid_maps_path.
Local Definition maps_path_over := pre_ cell eta maps_path.

Local Definition pre_cancel (h : map_ (K := K)) (a b : eq_ (K := K)) :=
  let h0 := mpv 0 1 3 in
  let a0 := eqn (v 1) (v 2) (v 4) (v 5) (v 7) in
  let b0 := eqn (v 1) (v 2) (v 6) (v 5) (v 8) in
  let before := pre_ cell h0 (thn cell a0 (turn cell b0)) in
  let after := thn cell (pre_ cell h0 a0) (turn cell (pre_ cell h0 b0)) in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 1 2; eq_ty a0; eq_ty b0]
    (eq_ty before) (pf before) (pf after)
    [dom h; cod_ h; to a; tm h; lhs a; rhs a; lhs b; pf a; pf b].

Local Definition raw_normalizes a (d : eq_ (K := K)) :=
  let k := mpv 0 1 2 in
  let l := mpv 0 1 3 in
  let moved := eqn (v 0) (v 1) (tm k) (tm l) (v 4) in
  let path := eqn (v 0) (v 1) (tm l) (v 5) (v 6) in
  let comparison := thn cell (turn cell moved) (thn cell moved path) in
  let m := carried X F Y (tm eta) (tm a) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty moved; ob 0 1; eq_ty path]
    (eq_ty comparison) (pf comparison) (pf path)
    [X; Y; m; tm (cmp eta a); move eta a; rhs d; pf d].

Local Definition normalize_over (p q z l : eq_ (K := K))
    (p_normal q_normal pn qn p_law q_law : Tm K) :=
  let z0 := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let l0 := eqn (v 0) (v 1) (v 4) (v 3) (v 6) in
  let n0 := eqn (v 0) (v 1) (v 2) (v 3) (v 7) in
  let n1 := eqn (v 0) (v 1) (v 3) (v 3) (v 8) in
  let p0 := eqn (v 0) (v 1) (v 2) (v 4) (v 11) in
  let q0 := eqn (v 0) (v 1) (v 3) (v 4) (v 12) in
  let composed := thn cell p0 (turn cell q0) in
  FibData.under cell
    [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty z0; eq_ty l0; eq_ty n0; eq_ty n1;
     eqv (eq_ty n0) (pf n0) (pf z0);
     eqv (eq_ty n1) (pf n1) (refl_ cell (ob 0 1) (v 3));
     eq_ty p0; eq_ty q0;
     eqv (eq_ty p0) (pf p0) (pf (thn cell n0 (turn cell l0)));
     eqv (eq_ty q0) (pf q0) (pf (thn cell n1 (turn cell l0)))]
    (eq_ty composed) (pf composed) (pf z0)
    [from p; to p; lhs p; lhs q; rhs p; pf z; pf l; p_normal; q_normal; pn; qn;
     pf p; pf q; p_law; q_law].

Local Definition join_cells (a b c alpha beta : Tm K) (q : eq_ (K := K)) :=
  let H0 := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H0; H0; H0;
    eqv H0 (v 4) (v 5); eqv H0 (v 5) (v 6)]
    H0 (v 4) (v 6) [from q; to q; lhs q; rhs q; a; b; c; alpha; beta].

Definition free_groupoid_maps_path_over :=
  let p := pre_ cell eta first_unit in
  let q := pre_ cell eta second_unit in
  let l := eqn X Y (tm (cmp eta (mp F Y lifted_map))) centre_map lifted_over in
  let h := thn cell p (turn cell q) in
  let projected := pre_cancel eta first_unit second_unit in
  let normalized := normalize_over p q agreement l
    (subst_tm (pf source_over) first_arguments) (subst_tm (pf source_over) second_arguments)
    (raw_normalizes f agreement) (raw_normalizes g same_)
    (subst_tm free_groupoid_map_unit_over first_arguments)
    (subst_tm free_groupoid_map_unit_over second_arguments) in
  join_cells (pf maps_path_over) (pf h) (pf agreement) projected normalized agreement.

Theorem free_groupoid_maps_path_ok :
  ok_tm K bare_kernel free_groupoid_maps_context free_groupoid_maps_path (eq_ty maps_path).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem free_groupoid_maps_path_over_ok :
  ok_tm K bare_kernel free_groupoid_maps_context free_groupoid_maps_path_over
    (eqv (eq_ty agreement) (pf maps_path_over) (pf agreement)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions free_groupoid_maps_path_ok.
Print Assumptions free_groupoid_maps_path_over_ok.
