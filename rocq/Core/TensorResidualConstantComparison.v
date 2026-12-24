(* Constant residual arguments from the two endomorphism residuals
   agree in the mixed residual. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.InductionEvery Core.Products Core.TensorLabelProjection.
From CaTTExp Require Core.ConeLists Core.TopGroupoid.
From CaTTExp Require Import Core.BinaryResidualMaps Core.BinaryResidualPoints Core.ResidualPointNaturality Core.NullaryUnitRecursor Core.NullaryUnitPostcomposition.
Import ListNotations.
Module Ten := TensorLabelProjection.
Module Points := ResidualPointNaturality.
Module Null := NullaryUnitPostcomposition.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Definition U0 := Ten.unit_object.
Local Definition Top := TopGroupoid.top_.
Local Definition to_unit := mp Top U0 Ten.top_to_unit.
Local Definition constant W A p :=
  tm (cmp (mp W Top (TopGroupoid.bang_ W)) (cmp to_unit (mp U0 A (nullary_recursor A p)))).

Module Postcomposition.
Local Definition W := v 0.
Local Definition A := v 1.
Local Definition B := v 2.
Local Definition p := v 3.
Local Definition h := mp A B (v 4).
Local Definition g := mp W Top (TopGroupoid.bang_ W).
Local Definition r := mp U0 A (nullary_recursor A p).
Local Definition rec_post := subst_tm nullary_recursor_postcomposition (subs [A; p; B; tm h]).
Local Definition value := subst_tm Null.new (subs [A; p; B; tm h]).
Local Definition map_post :=
  eqn U0 B (tm (cmp r h)) (nullary_recursor B value) rec_post.
Definition context := ctx_of [star; star; star; hom (ConeLists.lst mm []) A; ob 1 2].
Definition type := eqv (hom W B) (tm (cmp (mp W A (constant W A p)) h)) (constant W B value).
Definition proof := pf (path cell (assoc cell g (cmp to_unit r) h)
  [pre_ cell g (assoc cell to_unit r h); pre_ cell g (pre_ cell to_unit map_post)]).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
End Postcomposition.

Module PointChange.
Local Definition W := v 0.
Local Definition A := v 1.
Local Definition p := v 2.
Local Definition H := hom (ConeLists.lst mm []) A.
Local Definition G := ctx_of [star; star; H].
Definition context := motive_ctx G H p.
Definition type := eqv (hom W A) (constant W A p) (constant W A (v 3)).
Definition proof :=
  InductionEvery.J cell G H p type (ids 3) (refl_ cell (hom W A) (constant W A p)) (v 3) (v 4).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
End PointChange.

Definition tensor_residual_constant_comparison_context : Ctx K := ctx_of [star; star; star; ob 0 1].
Section Side.
Variable keep_first : bool.
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition W := v 2.
Local Definition f := v 3.
Local Definition V := binary_residual keep_first A B.
Local Definition U := binary_residual keep_first A A.
Local Definition U' := binary_residual keep_first B B.
Local Definition id_point X := subst_tm (binary_residual_point keep_first) (subs [X; X; unit_ star X]).
Local Definition p := id_point A.
Local Definition p' := id_point B.
Local Definition h := mp U V (subst_tm (binary_residual_postcompose keep_first) (subs [A; A; B; f])).
Local Definition h' := mp U' V (subst_tm (binary_residual_precompose keep_first) (subs [A; B; B; f])).
Local Definition combined := Null.post_point U V p (tm h).
Local Definition combined' := Null.post_point U' V p' (tm h').
Local Definition value := subst_tm (binary_residual_point keep_first) (subs [A; B; f]).
Local Definition first := eqn W V (tm (cmp (mp W U (constant W U p)) h))
  (constant W V combined) (subst_tm Postcomposition.proof (subs [W; U; V; p; tm h])).
Local Definition first_points := subst_tm (residual_point_naturality keep_first true) (subs [A; B; f]).
Local Definition first_change := eqn W V (rhs first) (constant W V value)
  (subst_tm PointChange.proof (subs [W; V; combined; value; first_points])).
Local Definition second := eqn W V (tm (cmp (mp W U' (constant W U' p')) h'))
  (constant W V combined') (subst_tm Postcomposition.proof (subs [W; U'; V; p'; tm h'])).
Local Definition second_points := subst_tm (residual_point_naturality keep_first false) (subs [A; B; f]).
Local Definition second_change := eqn W V (rhs second) (constant W V value)
  (subst_tm PointChange.proof (subs [W; V; combined'; value; second_points])).
Definition tensor_residual_constant_comparison :=
  pf (path cell first [first_change; turn cell second_change; turn cell second]).
Definition tensor_residual_constant_comparison_type := eqv (hom W V) (lhs first) (lhs second).
End Side.
Theorem tensor_residual_constant_comparison_ok keep_first :
  ok_tm K bare_kernel tensor_residual_constant_comparison_context
    (tensor_residual_constant_comparison keep_first) (tensor_residual_constant_comparison_type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions tensor_residual_constant_comparison_ok.
