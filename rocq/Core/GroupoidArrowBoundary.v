(* Changing the endpoints of a directed arrow and then converting it
   gives the path with the corresponding endpoint comparisons. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.CarrierData Core.GroupoidFibrations
  Core.ArrowOfPath Core.CocartesianForm Core.KernelCells Core.Definitions Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation X := (v 0).
Local Abbreviation W := (v 3).
Local Abbreviation a := (v 4).
Local Abbreviation b := (v 5).
Local Abbreviation c := (v 6).
Local Abbreviation d := (v 7).
Local Abbreviation H := (hom W X).
Local Definition first := eqn W X a b (v 8).
Local Definition last := eqn W X c d (sym_ cell W X d c (v 10)).
Local Definition direct s t := arr H s t.
Local Definition first_arrow := arrow_of cell H a b (pf first).
Local Definition last_arrow := arrow_of cell H c d (pf last).
Local Definition move f := carry W X a d b c (pf first) (v 10) f.
Local Definition source_args := subs [X; v 1; v 2; W; b; c; v 9].
Local Definition middle := eqn W X b c (subst_tm phi_bar source_args).
Local Definition last_two := thn cell middle last.
Definition path_with_endpoint_changes W X a b c d left middle right :=
  pf (thn cell (eqn W X a b left)
    (thn cell (eqn W X b c middle) (eqn W X c d (sym_ cell W X d c right)))).
Local Definition moved_path :=
  path_with_endpoint_changes W X a b c d (pf first) (pf middle) (v 10).
Local Definition target_args := subs [X; v 1; v 2; W; a; d; v 11].
Local Definition converted := subst_tm phi_bar target_args.
Local Definition middle_arrow := arrow_of cell H b c (pf middle).
Local Definition last_two_arrow := arrow_of cell H b d (pf last_two).
Local Definition moved_path_arrow := arrow_of cell H a d moved_path.
Local Definition converted_arrow := arrow_of cell H a d converted.

Definition groupoid_arrow_boundary_context :=
  ctx_of [star; datum_c st X; datum_r st cell X 1; star;
    H; H; H; H; eq_ty first; direct b c; eqv H d c; direct a d;
    eqv (direct a d) (v 11) (move (v 9))].
Local Abbreviation G := groupoid_arrow_boundary_context.

Local Definition comparison_arguments : list (Ty K) :=
  let H0 := ob 0 1 in
  let P := arr H0 (v 2) (v 3) in
  let Q := arr H0 (v 3) (v 4) in
  let R := arr H0 (v 4) (v 5) in
  let M := arr H0 (v 3) (v 5) in
  let Out := arr H0 (v 2) (v 5) in
  let append f := comp2 (v 0) (v 1) (v 3) (v 4) f (v 5) (v 7) in
  let prefix f := comp2 (v 0) (v 1) (v 2) (v 3) (v 6) (v 5) f in
  [star; star; H0; H0; H0; H0; P; R; Q; Q; M; Out; Out; Out;
   eqv Q (v 8) (v 9); eqv M (append (v 8)) (v 10);
   eqv Out (prefix (v 10)) (v 11);
   eqv Out (v 12) (prefix (append (v 9))); eqv Out (v 13) (v 12)].

Local Definition comparison :=
  FibData.under cell comparison_arguments (arr (ob 0 1) (v 2) (v 5)) (v 11) (v 13)
    [W; X; a; b; c; d; first_arrow; last_arrow; middle_arrow; v 9; last_two_arrow;
     moved_path_arrow; v 11; converted_arrow; subst_tm phi_eq source_args;
     subst_tm (@arrow_of_composition Empty_set) (subs [W; X; b; c; pf middle; d; pf last]);
     subst_tm (@arrow_of_composition Empty_set) (subs [W; X; a; b; pf first; d; pf last_two]);
     v 12; subst_tm phi_eq target_args].

Local Lemma comparison_ok :
  ok_tm K bare_kernel G comparison (eqv (direct a d) moved_path_arrow converted_arrow).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition groupoid_moved_path := moved_path.
Definition groupoid_converted_boundary := converted.

Theorem groupoid_arrow_boundary_ok :
  { path : Tm K & ok_tm K bare_kernel G path
    (eqv (eqv H a d) groupoid_moved_path groupoid_converted_boundary) }.
Proof.
  assert (empty_defs : separate bare_kernel (fun _ => None)) by (split; [reflexivity|discriminate]).
  refine (@cell_same_arrow Empty_set _ _ _ _ empty_defs G H a d moved_path
    converted comparison _ eq_refl _ _ _ _ _ comparison_ok).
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

Print Assumptions groupoid_arrow_boundary_ok.
