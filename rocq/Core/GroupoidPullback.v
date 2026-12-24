(* The two comparison maps between a comma extension and a pullback
   over a groupoid. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Structures Core.StructureNames
  Core.Cells Core.GroupoidFibrations Core.CarrierData Core.Subst Core.KernelCells Core.Definitions.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).

Definition groupoid_span_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; datum_c st B; datum_r st cell B 5].
Local Definition E := ext_head st true A B f R u.
Local Definition P := pull st A B f R u.
Local Definition index := sig_ix (ext_sig true (K := K)).
Local Definition params := [A; B; f; R; u].
Local Definition leg j := at_head st s_gen false 5 j index (subs params).
Local Definition lhs := comp E A (leg 6) B f.
Local Definition rhs := comp E R (leg 7) B u.
Local Definition arrow_args := subs [B; v 5; v 6; E; lhs; rhs; leg 8].
Local Definition converted_cell := subst_tm phi_bar arrow_args.

Local Definition pullback_left := p_up st A B f R u.
Local Definition pullback_right := p_down st A B f R u.
Local Definition pullback_arrow :=
  arrow_of cell (hom P B) (comp P A pullback_left B f) (comp P R pullback_right B u)
    (p_cell st A B f R u).
Local Definition lift_arguments := subs (params ++ [P; pullback_left; pullback_right; pullback_arrow]).

Definition comma_to_pullback :=
  pair_ st A B f R u E (leg 6) (leg 7) converted_cell.
Definition pullback_to_comma :=
  at_head st s_lift false 5 5 index lift_arguments.

Theorem comma_to_pullback_ok :
  ok_tm K bare_kernel groupoid_span_context comma_to_pullback (hom E P).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem pullback_to_comma_ok :
  ok_tm K bare_kernel groupoid_span_context pullback_to_comma (hom P E).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_to_pullback_ok.
Print Assumptions pullback_to_comma_ok.

Definition comma_to_pullback_left :=
  pair_up st cell A B f R u E (leg 6) (leg 7) converted_cell.
Definition comma_to_pullback_right :=
  pair_down st cell A B f R u E (leg 6) (leg 7) converted_cell.
Definition pullback_to_comma_left :=
  usual_lift_cell_at st cell bare_same (@multimap Empty_set)
    false 5 6 index lift_arguments.
Definition pullback_to_comma_right :=
  usual_lift_cell_at st cell bare_same (@multimap Empty_set)
    false 5 7 index lift_arguments.

Theorem comma_to_pullback_left_ok :
  ok_tm K bare_kernel groupoid_span_context comma_to_pullback_left
    (eqv (hom E A) (leg 6) (comp E P comma_to_pullback A pullback_left)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_to_pullback_right_ok :
  ok_tm K bare_kernel groupoid_span_context comma_to_pullback_right
    (eqv (hom E R) (leg 7) (comp E P comma_to_pullback R pullback_right)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem pullback_to_comma_left_ok :
  ok_tm K bare_kernel groupoid_span_context pullback_to_comma_left
    (eqv (hom P A) pullback_left (comp P E pullback_to_comma A (leg 6))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem pullback_to_comma_right_ok :
  ok_tm K bare_kernel groupoid_span_context pullback_to_comma_right
    (eqv (hom P R) pullback_right (comp P E pullback_to_comma R (leg 7))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_to_pullback_left_ok.
Print Assumptions comma_to_pullback_right_ok.
Print Assumptions pullback_to_comma_left_ok.
Print Assumptions pullback_to_comma_right_ok.

(* Converting an arrow back to a path is inverse to taking the arrow of
   a path. The comparison is supplied by the ordinary same-arrow theorem. *)
Definition groupoid_path_context : Ctx K :=
  extend (Brep.take 6 Gp) (eqv (ob 3 0) (v 4) (v 5)).
Local Definition path_arrow := arrow_of cell (ob 3 0) (v 4) (v 5) (v 6).
Local Definition round_trip_arguments := sub_extend (ids 6) path_arrow.
Definition groupoid_path_round_trip := subst_tm phi_bar round_trip_arguments.

Theorem groupoid_path_round_trip_ok :
  { p : Tm K & ok_tm K bare_kernel groupoid_path_context p
      (eqv (eqv (ob 3 0) (v 4) (v 5)) groupoid_path_round_trip (v 6)) }.
Proof.
  assert (args : ok_sub K bare_kernel groupoid_path_context round_trip_arguments Gp).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  destruct every_cell_invertible as [[formed converted] arrow_comparison].
  pose proof (ctx_scope K bare_kernel _ formed) as scope.
  pose proof (tm_subst K bare_kernel _ _ _ args scope _ _ converted) as path_ok.
  pose proof (tm_subst K bare_kernel _ _ _ args scope _ _ arrow_comparison) as arrow_ok.
  assert (empty_defs : separate bare_kernel (fun _ => None)).
  { split; [reflexivity|discriminate]. }
  refine (@cell_same_arrow Empty_set _ _ _ _ empty_defs groupoid_path_context
    (ob 3 0) (v 4) (v 5) groupoid_path_round_trip (v 6)
    (subst_tm phi_eq round_trip_arguments) _ eq_refl _ _ _ path_ok _ arrow_ok).
  - intros a. destruct a.
  - apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity.
  - now apply ok_var.
  - now apply ok_var.
  - now apply ok_var.
Qed.

Print Assumptions groupoid_path_round_trip_ok.

(* The component at the directed arrow is a dependent comparison. It
   uses the raw morphism components at both projection entries. *)
Local Definition comma_signature := ext_sig true (K := K).
Local Definition pullback_cone_arrow_type :=
  arr (hom (v 5) (v 1))
    (comp (v 5) (v 0) (v 6) (v 1) (v 2))
    (comp (v 5) (v 3) (v 7) (v 1) (v 4)).
Local Definition lift_map k := at_head st s_lift false 5 k index (ids 9).
Local Definition lift_cell k := at_head st s_lift_cell false 5 k index (ids 9).
Definition pullback_to_comma_arrow_type :=
  subst_ty
    (comp_ty st cell bare_same (@multimap Empty_set) 5 comma_signature 8
      pullback_cone_arrow_type (ids 9) (gen_sub st false 5 index comma_signature)
      lift_map lift_cell)
    lift_arguments.
Definition pullback_to_comma_arrow_comparison :=
  subst_tm (lift_cell 8) lift_arguments.

Theorem pullback_to_comma_arrow_comparison_ok :
  ok_tm K bare_kernel groupoid_span_context pullback_to_comma_arrow_comparison
    pullback_to_comma_arrow_type.
Proof.
  assert (at_signature :
    ok_tm K bare_kernel comma_signature (lift_cell 8)
      (comp_ty st cell bare_same (@multimap Empty_set) 5 comma_signature 8
        pullback_cone_arrow_type (ids 9) (gen_sub st false 5 index comma_signature)
        lift_map lift_cell)).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (args : ok_sub K bare_kernel groupoid_span_context lift_arguments comma_signature).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ at_signature).
Qed.

Print Assumptions pullback_to_comma_arrow_comparison_ok.

Local Definition pullback_index := sig_ix (pull_sig (K := K)).
Local Definition comma_cone_path_type :=
  eqv (hom (v 5) (v 1))
    (comp (v 5) (v 0) (v 6) (v 1) (v 2))
    (comp (v 5) (v 3) (v 7) (v 1) (v 4)).
Local Definition pullback_lift_map k :=
  at_head st s_lift false 5 k pullback_index (ids 9).
Local Definition pullback_lift_cell k :=
  at_head st s_lift_cell false 5 k pullback_index (ids 9).
Local Definition cone_path_arguments :=
  subs (params ++ [E; leg 6; leg 7; converted_cell]).
Local Definition pullback_cone_cell_type :=
  comp_ty st cell bare_same (@multimap Empty_set) 5 pull_sig 8
    comma_cone_path_type (ids 9) (gen_sub st false 5 pullback_index pull_sig)
    pullback_lift_map pullback_lift_cell.
Definition comma_to_pullback_path_type := subst_ty pullback_cone_cell_type cone_path_arguments.
Definition comma_to_pullback_path_comparison :=
  subst_tm (pullback_lift_cell 8) cone_path_arguments.

Theorem comma_to_pullback_path_comparison_ok :
  ok_tm K bare_kernel groupoid_span_context comma_to_pullback_path_comparison
    comma_to_pullback_path_type.
Proof.
  assert (at_signature : ok_tm K bare_kernel pull_sig (pullback_lift_cell 8) pullback_cone_cell_type).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  assert (args : ok_sub K bare_kernel groupoid_span_context cone_path_arguments pull_sig).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ at_signature).
Qed.

Print Assumptions comma_to_pullback_path_comparison_ok.
