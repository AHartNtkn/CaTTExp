(* The constant input used in tensor deletion is natural in the
   discarded factor. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.TensorLabelProjection Core.Structures Core.StructureNames Core.Products.
From CaTTExp Require Core.TopGroupoid.
Import ListNotations.
Module Tensor := TensorLabelProjection.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).

Local Definition constant_top := TopGroupoid.top_.
Local Definition active := v 0.
Local Definition source := v 1.
Local Definition target := v 2.
Local Definition map := mp source target (v 3).
Local Definition forget X := mp X constant_top (TopGroupoid.bang_ X).
Local Definition comparison :=
  eqn source constant_top (tm (cmp map (forget target))) (tm (forget source))
    (TopGroupoid.top_eq source (tm (cmp map (forget target)))).
Definition tensor_constant_residual_context : Ctx K := ctx_of [star; star; star; ob 1 2].
Section Coordinate.
Variable keep_first : bool.
Local Definition output := Tensor.residual keep_first active.
Local Definition point :=
  at_head st s_lift true 0 0 (sig_ix (unit_sig mm))
    (subs [output; Tensor.residual_point keep_first active]).
Local Definition coefficient :=
  mp constant_top output
    (comp constant_top Tensor.unit_object Tensor.top_to_unit output point).
Local Definition left := cmp map (cmp (forget target) coefficient).
Local Definition right := cmp (forget source) coefficient.
Local Definition path := thn cell (turn cell (assoc cell map (forget target) coefficient))
  (post_ cell comparison coefficient).
Definition tensor_constant_residual_natural := pf path.
Definition tensor_constant_residual_natural_type := eqv (hom source output) (tm left) (tm right).
End Coordinate.
Theorem tensor_constant_residual_natural_ok keep_first :
  ok_tm K bare_kernel tensor_constant_residual_context (tensor_constant_residual_natural keep_first)
    (tensor_constant_residual_natural_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_constant_residual_natural_ok.
