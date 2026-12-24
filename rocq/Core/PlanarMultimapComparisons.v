(* Compare planar composites after substituting into their two input slots. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).

Local Definition on_inputs A B Ap Bp C f g operation :=
  ConeLists.after mm cell 1 [B] [A] [] Bp C g
    (ConeLists.after mm cell 1 [A] [] [Bp] Ap C f operation).

Local Definition multi_post A B C D m h :=
  ConeLists.after mm cell 2 [A; B] [] [] C D m h.

Definition multimap_postcompose_context : Ctx K :=
  ctx_of [star; star; star; star; star; star; ob 0 2; ob 1 3;
    hom (inputs [v 2; v 3]) (v 4); ob 4 5].
Local Definition composed_multimap := on_inputs (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) (v 8).
Local Definition postcomposed_lhs :=
  multi_post (v 0) (v 1) (v 4) (v 5) composed_multimap (v 9).
Local Definition postcomposed_rhs :=
  on_inputs (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7)
    (multi_post (v 2) (v 3) (v 4) (v 5) (v 8) (v 9)).
Local Definition postcompose_type := eqv (hom (inputs [v 0; v 1]) (v 5)) postcomposed_lhs postcomposed_rhs.

Definition multimap_postcompose_inputs :=
  coh_ cell multimap_postcompose_context postcompose_type (ids 10).
Theorem multimap_postcompose_inputs_ok :
  ok_tm K bare_kernel multimap_postcompose_context multimap_postcompose_inputs postcompose_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition multimap_input_comparison_context : Ctx K :=
  let D := hom (inputs [v 2; v 3]) (v 4) in
  ctx_of [star; star; star; star; star; ob 0 2; ob 1 3; D; D; eqv D (v 7) (v 8)].
Local Definition front m := on_inputs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) m.
Local Definition input_comparison_type :=
  eqv (hom (inputs [v 0; v 1]) (v 4)) (front (v 7)) (front (v 8)).
Definition multimap_input_comparison := coh_ cell multimap_input_comparison_context input_comparison_type (ids 10).
Theorem multimap_input_comparison_ok :
  ok_tm K bare_kernel multimap_input_comparison_context multimap_input_comparison input_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition multimap_input_composition_context : Ctx K :=
  ctx_of [star; star; star; star; star; star; star;
    ob 0 2; ob 1 3; ob 2 4; ob 3 5; hom (inputs [v 4; v 5]) (v 6)].
Local Definition composition_lhs :=
  on_inputs (v 0) (v 1) (v 2) (v 3) (v 6) (v 7) (v 8)
    (on_inputs (v 2) (v 3) (v 4) (v 5) (v 6) (v 9) (v 10) (v 11)).
Local Definition composition_rhs :=
  on_inputs (v 0) (v 1) (v 4) (v 5) (v 6)
    (ConeLists.after mm cell 1 [v 0] [] [] (v 2) (v 4) (v 7) (v 9))
    (ConeLists.after mm cell 1 [v 1] [] [] (v 3) (v 5) (v 8) (v 10)) (v 11).
Local Definition input_composition_type :=
  eqv (hom (inputs [v 0; v 1]) (v 6)) composition_lhs composition_rhs.

Definition multimap_input_composition :=
  coh_ cell multimap_input_composition_context input_composition_type (ids 12).
Theorem multimap_input_composition_ok :
  ok_tm K bare_kernel multimap_input_composition_context multimap_input_composition input_composition_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions multimap_postcompose_inputs_ok.
Print Assumptions multimap_input_comparison_ok.
Print Assumptions multimap_input_composition_ok.
