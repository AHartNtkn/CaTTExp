(* Change the first arrow of a pullback span along a displayed path,
   retaining the projection to the test object. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation R := (v 2).
Local Definition f := mp A B (v 3).
Local Definition g := mp A B (v 4).
Local Definition u := mp R B (v 5).
Local Definition eta := eqn A B (tm f) (tm g) (v 6).
Definition pullback_domain_comparison_context :=
  ctx_of [star; star; star; ob 0 1; ob 0 1; ob 2 1; eq_ty eta].
Local Abbreviation G := pullback_domain_comparison_context.
Local Definition P := pull st A B (tm f) R (tm u).
Local Definition Q := pull st A B (tm g) R (tm u).
Local Definition a := mp P A (p_up st A B (tm f) R (tm u)).
Local Definition r := mp P R (p_down st A B (tm f) R (tm u)).
Local Definition q := p_down st A B (tm g) R (tm u).
Local Definition rho := eqn P B (tm (cmp a f)) (tm (cmp r u)) (p_cell st A B (tm f) R (tm u)).
Local Definition adjusted := pf (thn cell (turn cell (pre_ cell a eta)) rho).
Definition pullback_domain_comparison := pair_ st A B (tm g) R (tm u) P (tm a) (tm r) adjusted.
Definition pullback_domain_comparison_triangle :=
  pair_down st cell A B (tm g) R (tm u) P (tm a) (tm r) adjusted.
Theorem pullback_domain_comparison_ok :
  (ok_tm K bare_kernel G pullback_domain_comparison (hom P Q) *
   ok_tm K bare_kernel G pullback_domain_comparison_triangle
     (eqv (hom P R) (tm r) (comp P Q pullback_domain_comparison R q)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_domain_comparison_ok.
