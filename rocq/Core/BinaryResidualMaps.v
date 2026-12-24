(* Precomposition and postcomposition of binary residuals, with the
   primitive cone comparisons at evaluation. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.PlanarMultimapComparisons Core.MultimapPostcomposeUnit.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Local Definition sides (keep_first : bool) (A W : Tm K) := if keep_first then [A; W] else [W; A].
Definition binary_residual_signature keep_first : Ctx K :=
  ctx_of [star; star; star; hom (inputs (sides keep_first (v 0) (v 2))) (v 1)].
Definition binary_residual keep_first A C :=
  ConeLists.at_ cl (ConeLists.cl_form 2) (binary_residual_signature keep_first) (subs [A; C]).
Definition binary_residual_evaluation keep_first A C :=
  ConeLists.at_ cl (ConeLists.cl_gen 2 0) (binary_residual_signature keep_first) (subs [A; C]).
Definition binary_residual_lift keep_first A C W e :=
  ConeLists.at_ cl (ConeLists.cl_lift 2 1) (binary_residual_signature keep_first) (subs [A; C; W; e]).
Definition binary_residual_lift_comparison keep_first A C W e :=
  ConeLists.at_ cl (ConeLists.cl_cell 2 1 0) (binary_residual_signature keep_first) (subs [A; C; W; e]).
Definition evaluate_after (keep_first : bool) A C W through :=
  ConeLists.after mm cell 1 [W] (if keep_first then [A] else []) (if keep_first then [] else [A])
    (binary_residual keep_first A C) C through (binary_residual_evaluation keep_first A C).

Definition binary_residual_lift_context keep_first : Ctx K :=
  ctx_of [star; star; star; hom (inputs (sides keep_first (v 0) (v 2))) (v 1)].
Theorem binary_residual_lift_ok keep_first :
  let r := binary_residual keep_first (v 0) (v 1) in
  let f := binary_residual_lift keep_first (v 0) (v 1) (v 2) (v 3) in
  (ok_tm K bare_kernel (binary_residual_lift_context keep_first) f (hom (v 2) r) *
   ok_tm K bare_kernel (binary_residual_lift_context keep_first)
     (binary_residual_lift_comparison keep_first (v 0) (v 1) (v 2) (v 3))
     (eqv (hom (inputs (sides keep_first (v 0) (v 2))) (v 1))
       (evaluate_after keep_first (v 0) (v 1) (v 2) f) (v 3)))%type.
Proof. destruct keep_first; split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition binary_residual_postcompose_context : Ctx K := ctx_of [star; star; star; ob 1 2].
Local Definition postcompose_entries keep_first :=
  let a := v 0 in let c := v 1 in let d := v 2 in
  let u := binary_residual keep_first a c in
  let e := binary_residual_evaluation keep_first a c in
  subs [a; d; u; if keep_first then multimap_post a u c d e (v 3)
    else multimap_post u a c d e (v 3)].
Definition binary_residual_postcompose keep_first :=
  subst_tm (binary_residual_lift keep_first (v 0) (v 1) (v 2) (v 3)) (postcompose_entries keep_first).
Definition binary_residual_postcompose_beta keep_first :=
  subst_tm (binary_residual_lift_comparison keep_first (v 0) (v 1) (v 2) (v 3)) (postcompose_entries keep_first).
Theorem binary_residual_postcompose_ok keep_first :
  let G := binary_residual_postcompose_context in
  let args := postcompose_entries keep_first in
  (ok_tm K bare_kernel G (binary_residual_postcompose keep_first)
     (hom (binary_residual keep_first (v 0) (v 1)) (binary_residual keep_first (v 0) (v 2))) *
   ok_tm K bare_kernel G (binary_residual_postcompose_beta keep_first)
     (subst_ty
       (eqv (hom (inputs (sides keep_first (v 0) (v 2))) (v 1))
         (evaluate_after keep_first (v 0) (v 1) (v 2)
           (binary_residual_lift keep_first (v 0) (v 1) (v 2) (v 3))) (v 3)) args))%type.
Proof.
  cbv zeta.
  assert (args_ok : ok_sub K bare_kernel binary_residual_postcompose_context (postcompose_entries keep_first)
    (binary_residual_lift_context keep_first)).
  { destruct keep_first; apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity. }
  split.
  - destruct keep_first; exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (fst (binary_residual_lift_ok _))).
  - destruct keep_first; exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (snd (binary_residual_lift_ok _))).
Qed.

Definition binary_residual_precompose_context : Ctx K := ctx_of [star; star; star; ob 0 1].
Local Definition precompose_entries (keep_first : bool) :=
  let a := v 0 in let b := v 1 in let c := v 2 in
  let u := binary_residual keep_first b c in
  let e := binary_residual_evaluation keep_first b c in
  let l := if keep_first then [] else [u] in
  let r := if keep_first then [u] else [] in
  subs [a; c; u; ConeLists.after mm cell 1 [a] l r b c (v 3) e].
Definition binary_residual_precompose keep_first :=
  subst_tm (binary_residual_lift keep_first (v 0) (v 1) (v 2) (v 3)) (precompose_entries keep_first).
Definition binary_residual_precompose_beta keep_first :=
  subst_tm (binary_residual_lift_comparison keep_first (v 0) (v 1) (v 2) (v 3)) (precompose_entries keep_first).
Theorem binary_residual_precompose_ok keep_first :
  let G := binary_residual_precompose_context in
  let args := precompose_entries keep_first in
  (ok_tm K bare_kernel G (binary_residual_precompose keep_first)
     (hom (binary_residual keep_first (v 1) (v 2)) (binary_residual keep_first (v 0) (v 2))) *
   ok_tm K bare_kernel G (binary_residual_precompose_beta keep_first)
     (subst_ty
       (eqv (hom (inputs (sides keep_first (v 0) (v 2))) (v 1))
         (evaluate_after keep_first (v 0) (v 1) (v 2)
           (binary_residual_lift keep_first (v 0) (v 1) (v 2) (v 3))) (v 3)) args))%type.
Proof.
  cbv zeta.
  assert (args_ok : ok_sub K bare_kernel binary_residual_precompose_context (precompose_entries keep_first)
    (binary_residual_lift_context keep_first)).
  { destruct keep_first; apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 65)
      (check_premises_sound K bare_kernel 65)); vm_compute; reflexivity. }
  split.
  - destruct keep_first; exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (fst (binary_residual_lift_ok _))).
  - destruct keep_first; exact (tm_subst K bare_kernel _ _ _ args_ok eq_refl _ _ (snd (binary_residual_lift_ok _))).
Qed.
Print Assumptions binary_residual_lift_ok.
Print Assumptions binary_residual_postcompose_ok.
Print Assumptions binary_residual_precompose_ok.
