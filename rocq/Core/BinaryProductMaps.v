(* Compare maps into the ordinary binary-product last structure from
   paths of their two projections. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Cells Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.PointMorphisms Core.ConstantTargets Core.CarrierData Core.GroupoidFibrations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation E := (prod_sig (K := K)).
Local Abbreviation ix := (sig_ix E).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation W := (v 2).
Local Definition P := at_head st s_form false 2 2 ix (ids 2).
Local Definition leg n := at_head st s_gen false 2 n ix (ids 2).
Local Definition left := mp P A (leg 3).
Local Definition right := mp P B (leg 4).
Local Definition h := mp W P (v 5).
Local Definition h' := mp W P (v 6).
Local Definition left_comparison := eqn W A (tm (cmp h left)) (tm (cmp h' left)) (v 7).
Local Definition right_comparison := eqn W B (tm (cmp h right)) (tm (cmp h' right)) (v 8).

Definition binary_product_map_context :=
  ctx_of [star; star; star; ob 2 0; ob 2 1; hom W P; hom W P;
    eq_ty left_comparison; eq_ty right_comparison].

Local Definition lifting source f g :=
  at_head st s_lift false 2 2 ix (subs [A; B; source; f; g]).
Local Definition target := [P; tm left; tm right].
Local Definition cone := [W; rhs left_comparison; rhs right_comparison].
Local Definition lifted := lifting W (rhs left_comparison) (rhs right_comparison).
Local Definition reconstruction_motive :=
  eqv (hom W P) (v 5) (at_head st s_lift false 2 2 ix (ids 5)).

Local Definition leg_component k (f : map_ (K := K)) (d : eq_ (K := K))
    (prefix : list (Tm K)) :=
  let E0 := Brep.take k E in
  let sg := [A; B] ++ firstn (k - 2) cone in
  let ta := firstn (k - 2) target in
  let p := tm (cmp (id_ W) f) in
  pf (path cell
    (eqn W (cod_ f) (along st 2 E0 (ob 2 (if Nat.eqb k 3 then 0 else 1)) sg ta prefix p)
      p (constant st 2 E0 (ob 2 (if Nat.eqb k 3 then 0 else 1)) sg ta prefix p))
    [one_l cell f; turn cell d]).

Local Definition reconstruction (g : map_ (K := K)) (l r : eq_ (K := K)) :=
  let a := leg_component 3 (rhs_m l) l [tm g] in
  let b := leg_component 4 (rhs_m r) r [tm g; a] in
  former (st (mk_st s_unit false 2 0)) (d_ctx E [] (d_ty reconstruction_motive d_nil))
    (subs ([A; B] ++ cone ++ [tm g; a; b; refl_ cell (hom W P) lifted])).
Local Definition to_lift := eqn W P (tm h) lifted (reconstruction h left_comparison right_comparison).
Local Definition from_other := eqn W P (tm h') lifted
  (reconstruction h' (Equations.same cell (rhs_m left_comparison)) (Equations.same cell (rhs_m right_comparison))).

Definition binary_product_map_comparison := pf (thn cell to_lift (turn cell from_other)).
Theorem binary_product_map_comparison_ok :
  ok_tm K bare_kernel binary_product_map_context binary_product_map_comparison
    (eqv (hom W P) (tm h) (tm h')).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions binary_product_map_comparison_ok.


(* Groupoid data on the factors turn the projected arrows into paths.
   The resulting path in the product still needs its arrow comparison
   to give the full groupoid datum of the product. *)
Local Definition f := mp W P (v 3).
Local Definition g := mp W P (v 4).
Definition product_factor_groupoids_context :=
  ctx_of [star; star; star; hom W P; hom W P; arr (hom W P) (tm f) (tm g);
    datum_c st A; datum_r st cell A 6; datum_c st B; datum_r st cell B 8].
Local Definition projected_arrow (q : map_ (K := K)) :=
  whisker W P (tm f) (tm g) (v 5) (cod_ q) (tm q).
Local Definition factor_path_arguments q a b :=
  subs [cod_ q; v a; v b; W; tm (cmp f q); tm (cmp g q); projected_arrow q].
Local Definition left_path := subst_tm phi_bar (factor_path_arguments left 6 7).
Local Definition right_path := subst_tm phi_bar (factor_path_arguments right 8 9).
Local Definition factor_path_input :=
  subs [A; B; W; tm (cmp f left); tm (cmp f right); tm f; tm g; left_path; right_path].
Definition product_path_from_projected_arrows :=
  subst_tm binary_product_map_comparison factor_path_input.
Theorem product_path_from_projected_arrows_ok :
  ok_tm K bare_kernel product_factor_groupoids_context product_path_from_projected_arrows
    (eqv (hom W P) (tm f) (tm g)).
Proof.
  assert (args : ok_sub K bare_kernel product_factor_groupoids_context
    factor_path_input binary_product_map_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ binary_product_map_comparison_ok).
Qed.

Print Assumptions product_path_from_projected_arrows_ok.

(* Project the comparison supplied by (unit) to either operation of the
   product signature. At the canonical lift this is cancellation of
   the usual lift cell with itself, using (unit-beta). *)
Local Definition product_unit_context := ucx st cell bare_same (@multimap Empty_set) false 2 ix E.
Local Definition product_lift_substitution := lift_sub st false 2 ix E.
Local Definition canonical_refl := refl_ cell (hom W P) (at_head st s_lift false 2 2 ix (ids 5)).
Local Definition unit_ix := d_ctx E [] (d_ty reconstruction_motive d_nil).
Local Definition product_unit := former (st (mk_st s_unit false 2 0)) unit_ix
  (sub_extend (ids 8) canonical_refl).
Local Definition product_unit_beta := former (st (mk_st s_unit_beta false 2 0)) unit_ix
  (sub_extend (ids 5) canonical_refl).
Local Definition cone_here := [W; v 3; v 4].
Local Definition components := [v 5; v 6; v 7].
Local Definition cod j := if Nat.eqb j 3 then A else B.
Local Definition component j := PointMorphisms.usual_op 2 E j [A; B] cone_here target components (cod j).
Local Definition component_at_lift j := PointMorphisms.se_ (component j) (sub_list product_lift_substitution).

Local Definition centre_projection_comparison (j : nat) :=
  let f := mp W P (at_head st s_lift false 2 2 ix (ids 5)) in
  let g := mp P (cod j) (leg j) in
  let r := eqn W P (tm f) (tm f) (subst_tm product_unit product_lift_substitution) in
  let canonical := component_at_lift j in
  let f0 := mp (v 0) (v 1) (v 3) in
  let g0 := mp (v 1) (v 2) (v 4) in
  let r0 := eqn (v 0) (v 1) (v 3) (v 3) (v 5) in
  let L := eqn (v 0) (v 2) (v 7) (tm (cmp f0 g0)) (v 8) in
  let H := eq_ty r0 in
  let expected := thn cell (turn cell L) L in
  let projected := post_ cell r0 g0 in
  FibData.under cell
    [star; star; star; ob 0 1; ob 1 2; H;
     eqv H (pf r0) (refl_ cell (ob 0 1) (v 3)); ob 0 2; eq_ty L]
    (eq_ty projected) (pf projected) (pf expected)
    [W; P; cod j; tm f; tm g; pf r; product_unit_beta; lhs canonical; pf canonical].

Local Definition product_unit_at_leg_type j :=
  let d := post_ cell (eqn W P (v 5) (at_head st s_lift false 2 2 ix (ids 5)) product_unit)
    (mp P (cod j) (leg j)) in
  eqv (eq_ty d) (pf d)
    (pf (thn cell (turn cell (component j)) (component_at_lift j))).
Definition product_unit_at_leg j :=
  former (st (mk_st s_unit false 2 0)) (d_ctx E [] (d_ty (product_unit_at_leg_type j) d_nil))
    (sub_extend (ids 8) (centre_projection_comparison j)).

Theorem product_unit_at_left_ok :
  ok_tm K bare_kernel product_unit_context (product_unit_at_leg 3) (product_unit_at_leg_type 3).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem product_unit_at_right_ok :
  ok_tm K bare_kernel product_unit_context (product_unit_at_leg 4) (product_unit_at_leg_type 4).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions product_unit_at_left_ok.
Print Assumptions product_unit_at_right_ok.
