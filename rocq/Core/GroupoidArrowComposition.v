(* Converting directed arrows into paths in a groupoid preserves their
   composition, with the intermediate map and both endpoints fixed. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.CarrierData Core.GroupoidFibrations
  Core.ArrowOfPath Core.KernelCells Core.Definitions Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation X := (v 0).
Local Abbreviation W := (v 3).
Local Abbreviation a := (v 4).
Local Abbreviation b := (v 5).
Local Abbreviation c := (v 7).
Local Abbreviation alpha := (v 6).
Local Abbreviation beta := (v 8).

Definition groupoid_arrow_composition_context : Ctx K :=
  ctx_of [star; datum_c st X; datum_r st cell X 1; star; ob 3 0; ob 3 0;
    arr (ob 3 0) a b; ob 3 0; arr (ob 3 0) b c].
Local Abbreviation G := groupoid_arrow_composition_context.
Local Abbreviation H := (hom W X).
Local Definition args f g arrow := subs [X; v 1; v 2; W; f; g; arrow].
Local Definition first_args := args a b alpha.
Local Definition second_args := args b c beta.
Local Definition first_path := subst_tm phi_bar first_args.
Local Definition second_path := subst_tm phi_bar second_args.
Local Definition composed_path :=
  pf (thn cell (eqn W X a b first_path) (eqn W X b c second_path)).
Local Definition composed_arrow := comp2 W X a b alpha c beta.
Local Definition composed_args := args a c composed_arrow.
Local Definition converted_composite := subst_tm phi_bar composed_args.
Local Definition first_arrow := arrow_of cell H a b first_path.
Local Definition second_arrow := arrow_of cell H b c second_path.
Local Definition arrow_of_composed := arrow_of cell H a c composed_path.
Local Definition arrow_of_converted := arrow_of cell H a c converted_composite.
Local Definition arrow_of_composition_args := subs [W; X; a; b; first_path; c; second_path].
Local Definition arrow_of_composition_law :=
  subst_tm (@arrow_of_composition Empty_set) arrow_of_composition_args.

Local Definition comparison_arguments : list (Ty K) :=
  let H0 := ob 0 1 in
  let P := arr H0 (v 2) (v 3) in
  let Q := arr H0 (v 3) (v 4) in
  let Out := arr H0 (v 2) (v 4) in
  let compose f g := comp2 (v 0) (v 1) (v 2) (v 3) (v f) (v 4) (v g) in
  [star; star; H0; H0; H0; P; P; eqv P (v 5) (v 6);
    Q; Q; eqv Q (v 8) (v 9); Out; Out;
    eqv Out (compose 5 8) (v 11); eqv Out (v 12) (compose 6 9)].

Local Definition arrow_comparison :=
  FibData.under cell comparison_arguments (arr (ob 0 1) (v 2) (v 4)) (v 11) (v 12)
    [W; X; a; b; c; first_arrow; alpha; subst_tm phi_eq first_args;
     second_arrow; beta; subst_tm phi_eq second_args; arrow_of_composed; arrow_of_converted;
     arrow_of_composition_law; subst_tm phi_eq composed_args].

Local Lemma arrow_comparison_ok :
  ok_tm K bare_kernel G arrow_comparison
    (eqv (arr H a c) arrow_of_composed arrow_of_converted).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem groupoid_arrow_composition_ok :
  { path : Tm K & ok_tm K bare_kernel G path
    (eqv (eqv H a c) composed_path converted_composite) }.
Proof.
  assert (empty_defs : separate bare_kernel (fun _ => None)) by (split; [reflexivity|discriminate]).
  refine (@cell_same_arrow Empty_set _ _ _ _ empty_defs G H a c composed_path
    converted_composite arrow_comparison _ eq_refl _ _ _ _ _ arrow_comparison_ok).
  - intros impossible. destruct impossible.
  - apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - now apply ok_var.
  - now apply ok_var.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
Qed.

Print Assumptions groupoid_arrow_composition_ok.
