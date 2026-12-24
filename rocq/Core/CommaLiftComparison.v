(* The normalized comma comparisons specialize to an ordinary last lift. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Structures Core.StructureNames Core.Subst
  Core.CarrierData Core.GroupoidFibrations.
From CaTTExp Require Import Core.CommaMorphismComparison.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition signature := ext_sig true (K := K).
Local Definition index := sig_ix signature.
Local Definition source : Sub K := ids 9.
Local Definition generated := gen_sub st false 5 index signature.
Local Definition lift := at_head st s_lift false 5 5 index source.
Local Definition component i := at_head st s_lift_cell false 5 i index source.

Definition groupoid_comma_lift_context :=
  extend (extend signature (datum_c st (v 1))) (datum_r st cell (v 1) 9).
Local Definition arguments := subs
  (map v (seq 0 9) ++ map (sub_lookup generated) [5; 6; 7; 8] ++
    [lift; component 6; component 7; component 8; v 9; v 10]).

Local Lemma arguments_ok :
  ok_sub K bare_kernel groupoid_comma_lift_context arguments groupoid_comma_morphism_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition groupoid_comma_lift_carried_path := subst_tm comma_morphism_precomposed_path arguments.
Definition groupoid_comma_lift_converted_path := subst_tm comma_morphism_converted_path arguments.

Definition groupoid_comma_lift_left := subst_tm comma_left_leg_comparison arguments.
Definition groupoid_comma_lift_right := subst_tm comma_right_leg_comparison arguments.

Local Definition source_left := comp (v 5) (v 0) (v 6) (v 1) (v 2).
Local Definition source_right := comp (v 5) (v 3) (v 7) (v 1) (v 4).
Local Definition comparison_type A original i :=
  eqv (hom (v 5) A) original
    (comp (v 5) (sub_lookup generated 5) lift A (sub_lookup generated i)).
Theorem groupoid_comma_lift_legs_ok :
  (ok_tm K bare_kernel groupoid_comma_lift_context groupoid_comma_lift_left
    (comparison_type (v 0) (v 6) 6) *
   ok_tm K bare_kernel groupoid_comma_lift_context groupoid_comma_lift_right
    (comparison_type (v 3) (v 7) 7))%type.
Proof.
  split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity.
Qed.

Theorem groupoid_comma_lift_comparison :
  { p : Tm K & ok_tm K bare_kernel groupoid_comma_lift_context p
      (eqv (eqv (ob 5 1) source_left source_right)
        groupoid_comma_lift_carried_path groupoid_comma_lift_converted_path) }.
Proof.
  destruct comma_morphism_precomposed_path_comparison as [p typed].
  exact (existT _ _ (tm_subst K bare_kernel _ _ _ arguments_ok eq_refl _ _ typed)).
Qed.

Print Assumptions groupoid_comma_lift_legs_ok.
Print Assumptions groupoid_comma_lift_comparison.
