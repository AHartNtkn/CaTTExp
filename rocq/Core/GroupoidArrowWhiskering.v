(* Converting a directed arrow into a path in a groupoid commutes with
   precomposition and with postcomposition into another groupoid. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.CarrierData Core.GroupoidFibrations
  Core.ArrowOfPath Core.KernelCells Core.Definitions Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Section Postcomposition.
Local Abbreviation X := (v 0).
Local Abbreviation Y := (v 3).
Local Abbreviation W := (v 7).
Local Abbreviation a := (v 8).
Local Abbreviation b := (v 9).
Local Abbreviation alpha := (v 10).
Local Definition h := mp X Y (v 6).

Definition groupoid_arrow_whiskering_context : Ctx K :=
  ctx_of [star; datum_c st X; datum_r st cell X 1; star; datum_c st Y; datum_r st cell Y 4;
    ob 0 3; star; ob 7 0; ob 7 0; arr (ob 7 0) a b].
Local Abbreviation G := groupoid_arrow_whiskering_context.
Local Definition og := subs [X; v 1; v 2; W; a; b; alpha].
Local Definition original_path := subst_tm phi_bar og.
Local Definition post_path := post_ cell (eqn W X a b original_path) h.
Local Definition lhs' := lhs post_path.
Local Definition rhs' := rhs post_path.
Local Definition whiskered := whisker W X a b alpha Y (tm h).
Local Definition target_args := subs [Y; v 4; v 5; W; lhs'; rhs'; whiskered].
Local Definition conversion_after := subst_tm phi_bar target_args.
Local Definition target_type := arr (hom W Y) lhs' rhs'.
Local Definition supplied_arrow := arrow_of cell (hom W X) a b original_path.
Local Definition arrow_after_conversion := arrow_of cell (hom W Y) lhs' rhs' conversion_after.
Local Definition arrow_after_post := arrow_of cell (hom W Y) lhs' rhs' (pf post_path).
Local Definition whiskered_supplied := whisker W X a b supplied_arrow Y (tm h).
Local Definition arrow_after_post_arguments := subs [W; X; a; b; original_path; Y; tm h].
Local Definition arrow_after_post_law :=
  subst_tm (@arrow_of_postcomposition Empty_set) arrow_after_post_arguments.

Local Definition whisker_respects_path : Tm K :=
  let arrow_type := arr (ob 0 1) (v 2) (v 3) in
  let left := whisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8) in
  let right := whisker (v 0) (v 1) (v 2) (v 3) (v 5) (v 7) (v 8) in
  let out := arr (ob 0 7)
    (comp (v 0) (v 1) (v 2) (v 7) (v 8))
    (comp (v 0) (v 1) (v 3) (v 7) (v 8)) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; arrow_type; arrow_type;
    eqv arrow_type (v 4) (v 5); star; ob 1 7] out left right
    [W; X; a; b; supplied_arrow; alpha; subst_tm phi_eq og; Y; tm h].

Local Definition comparison_arguments : list (Ty K) :=
  let H := arr (ob 0 1) (v 2) (v 3) in
  [star; star; ob 0 1; ob 0 1; H; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 4) (v 6); eqv H (v 7) (v 6)].
Local Definition arrow_comparison :=
  FibData.under cell comparison_arguments (arr (ob 0 1) (v 2) (v 3)) (v 5) (v 7)
    [W; Y; lhs'; rhs'; whiskered_supplied; arrow_after_post; whiskered;
     arrow_after_conversion; arrow_after_post_law; whisker_respects_path; subst_tm phi_eq target_args].

Local Lemma arrow_comparison_ok :
  ok_tm K bare_kernel G arrow_comparison (eqv target_type arrow_after_post arrow_after_conversion).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem groupoid_arrow_whiskering_ok :
  { path : Tm K & ok_tm K bare_kernel G path
    (eqv (eqv (hom W Y) lhs' rhs') (pf post_path) conversion_after) }.
Proof.
  assert (empty_defs : separate bare_kernel (fun _ => None)) by (split; [reflexivity|discriminate]).
  refine (@cell_same_arrow Empty_set _ _ _ _ empty_defs G
    (hom W Y) lhs' rhs' (pf post_path) conversion_after arrow_comparison _
    eq_refl _ _ _ _ _ arrow_comparison_ok).
  - intros impossible. destruct impossible.
  - apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
Qed.

End Postcomposition.

Module Precomposition.
Local Abbreviation X := (v 0).
Local Abbreviation W := (v 3).
Local Abbreviation source := (v 7).
Local Abbreviation a := (v 4).
Local Abbreviation b := (v 5).
Local Abbreviation alpha := (v 6).
Local Definition h := mp source W (v 8).

Definition groupoid_arrow_precomposition_context : Ctx K :=
  ctx_of [star; datum_c st X; datum_r st cell X 1; star; ob 3 0; ob 3 0;
    arr (ob 3 0) a b; star; ob 7 3].
Local Abbreviation G := groupoid_arrow_precomposition_context.
Local Definition og := subs [X; v 1; v 2; W; a; b; alpha].
Local Definition original_path := subst_tm phi_bar og.
Local Definition pre_path := pre_ cell h (eqn W X a b original_path).
Local Definition lhs' := lhs pre_path.
Local Definition rhs' := rhs pre_path.
Local Definition whiskered := lwhisker source W (tm h) X a b alpha.
Local Definition target_args := subs [X; v 1; v 2; source; lhs'; rhs'; whiskered].
Local Definition conversion_after := subst_tm phi_bar target_args.
Local Definition target_type := arr (hom source X) lhs' rhs'.
Local Definition supplied_arrow := arrow_of cell (hom W X) a b original_path.
Local Definition arrow_after_conversion := arrow_of cell (hom source X) lhs' rhs' conversion_after.
Local Definition arrow_after_pre := arrow_of cell (hom source X) lhs' rhs' (pf pre_path).
Local Definition whiskered_supplied := lwhisker source W (tm h) X a b supplied_arrow.
Local Definition arrow_after_pre_arguments := subs [W; X; a; b; original_path; source; tm h].
Local Definition arrow_after_pre_law :=
  subst_tm (@arrow_of_precomposition Empty_set) arrow_after_pre_arguments.

Local Definition whisker_respects_path : Tm K :=
  let arrow_type := arr (ob 0 1) (v 2) (v 3) in
  let left := lwhisker (v 7) (v 0) (v 8) (v 1) (v 2) (v 3) (v 4) in
  let right := lwhisker (v 7) (v 0) (v 8) (v 1) (v 2) (v 3) (v 5) in
  let out := arr (ob 7 1)
    (comp (v 7) (v 0) (v 8) (v 1) (v 2))
    (comp (v 7) (v 0) (v 8) (v 1) (v 3)) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; arrow_type; arrow_type;
    eqv arrow_type (v 4) (v 5); star; ob 7 0] out left right
    [W; X; a; b; supplied_arrow; alpha; subst_tm phi_eq og; source; tm h].

Local Definition arrow_comparison :=
  FibData.under cell comparison_arguments (arr (ob 0 1) (v 2) (v 3)) (v 5) (v 7)
    [source; X; lhs'; rhs'; whiskered_supplied; arrow_after_pre; whiskered;
     arrow_after_conversion; arrow_after_pre_law; whisker_respects_path; subst_tm phi_eq target_args].

Local Lemma arrow_comparison_ok :
  ok_tm K bare_kernel G arrow_comparison (eqv target_type arrow_after_pre arrow_after_conversion).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem groupoid_arrow_precomposition_ok :
  { path : Tm K & ok_tm K bare_kernel G path
    (eqv (eqv (hom source X) lhs' rhs') (pf pre_path) conversion_after) }.
Proof.
  assert (empty_defs : separate bare_kernel (fun _ => None)) by (split; [reflexivity|discriminate]).
  refine (@cell_same_arrow Empty_set _ _ _ _ empty_defs G
    (hom source X) lhs' rhs' (pf pre_path) conversion_after arrow_comparison _
    eq_refl _ _ _ _ _ arrow_comparison_ok).
  - intros impossible. destruct impossible.
  - apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity.
Qed.
End Precomposition.

Print Assumptions groupoid_arrow_whiskering_ok.
Print Assumptions Precomposition.groupoid_arrow_precomposition_ok.
