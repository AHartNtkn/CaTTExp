(* Transport both evaluations out of a pulled-back source family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Equations Core.Subst Core.FibData Core.Desc Core.CarrierData
  Core.Structures Core.StructureNames Core.CommaRestrictionReverse.
From CaTTExp Require Import Core.FamilyEvaluationPrecomposition.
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
Local Abbreviation W := (v 5).
Local Abbreviation x := (v 6).
Local Abbreviation F := (v 7).
Local Abbreviation C := (v 8).
Local Abbreviation q := (v 9).
Local Abbreviation y := (v 10).
Local Definition x_B := cmp (mp W R x) (mp R B u).
Local Definition P := pull st A B f R u.
Local Definition p_A := p_up st A B f R u.
Local Definition p_R := p_down st A B f R u.
Local Definition U := ext_head st true A B f W (tm x_B).
Local Definition V := ext_head st true P R p_R W x.
Local Definition Z := ext_head st true F C q W y.
Local Definition label E L p z :=
  at_head st s_gen false 5 7 (sig_ix (ext_sig true (K := K))) (subs [E; L; p; W; z]).
Local Definition label_U := mp U W (label A B f (tm x_B)).
Local Definition label_V := mp V W (label P R p_R x).
Local Definition label_Z := mp Z W (label F C q y).
Local Definition e := mp V F (v 13).
Local Definition g := mp Z P (v 15).
Local Definition e_over := eqn V C (tm (cmp e (mp F C q))) (tm (cmp label_V (mp W C y))) (v 14).
Local Definition g_over := eqn Z R (tm (cmp g (mp P R p_R))) (tm (cmp label_Z (mp W R x))) (v 16).

Definition evaluation_unrestriction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 3; star; star; ob 7 8; ob 5 8;
    datum_c st B; datum_r st cell B 11; hom V F; eq_ty e_over; hom Z P; eq_ty g_over].
Local Abbreviation G := evaluation_unrestriction_context.

Local Definition reverse_args := subs [A; B; f; W; R; u; x; v 11; v 12].
Local Definition reverse := subst_tm reverse_comma_restriction reverse_args.
Local Definition reverse_over := subst_tm reverse_comma_restriction_label reverse_args.
Local Definition evaluation_args :=
  subs [U; V; W; F; C; tm label_U; tm label_V; reverse; tm e; q; y; reverse_over; pf e_over].

Definition evaluation_from_original := subst_tm precomposed_evaluation evaluation_args.
Definition evaluation_from_original_over := subst_tm precomposed_evaluation_over evaluation_args.

Theorem evaluation_from_original_ok :
  (ok_tm K bare_kernel G evaluation_from_original (hom U F) *
   ok_tm K bare_kernel G evaluation_from_original_over
     (eqv (hom U C) (comp U F evaluation_from_original C q) (tm (cmp label_U (mp W C y)))))%type.
Proof.
  assert (prefix : ok_sub K bare_kernel G
    (subs [U; V; W; F; C; tm label_U; tm label_V])
    (Brep.take 7 evaluation_precomposition_context)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (restriction : ok_sub K bare_kernel G reverse_args reverse_comma_restriction_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (args : ok_sub K bare_kernel G evaluation_args evaluation_precomposition_context).
  { apply ok_snoc.
    2: { apply ok_var. reflexivity. }
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ restriction eq_refl _ _
      reverse_comma_restriction_label_ok)].
    apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [|apply ok_var; reflexivity].
    apply ok_snoc; [exact prefix|exact (tm_subst K bare_kernel _ _ _ restriction eq_refl _ _
      reverse_comma_restriction_ok)]. }
  destruct evaluation_precomposition_ok as [eval over].
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ eval).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ over).
Qed.

Definition evaluation_into_original := tm (cmp g (mp P A p_A)).
Definition evaluation_into_original_over :=
  let a := mp P A p_A in let r := mp P R p_R in
  let h := mp A B f in let base := mp R B u in
  let triangle := eqn P B (tm (cmp a h)) (tm (cmp r base)) (p_cell st A B f R u) in
  pf (path cell (assoc cell g a h)
    [pre_ cell g triangle; turn cell (assoc cell g r base); post_ cell g_over base;
      assoc cell label_Z (mp W R x) base]).

Theorem evaluation_into_original_ok :
  (ok_tm K bare_kernel G evaluation_into_original (hom Z A) *
   ok_tm K bare_kernel G evaluation_into_original_over
     (eqv (hom Z B) (comp Z A evaluation_into_original B f) (tm (cmp label_Z x_B))))%type.
Proof.
  split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity.
Qed.

Print Assumptions evaluation_from_original_ok.
Print Assumptions evaluation_into_original_ok.
