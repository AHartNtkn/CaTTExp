From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* The equation component of an ordinary morphism of right cones. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierConeLiftReadout FieldMorphismComputation FibrationUnaryWhiskering ConeSubstitution MorphismPrefixFormation
  PullbackMorphismFormation SourceSubstitution UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightConePrecompositionInput ChiRightConeRebase ChiRightPreWhiskeredEquation
  ChiRightUpperLiftComponents ChiRightUnrestriction ChiRightUnrestrictionWhiskeredEquation ChiSourceChange.
Import ListNotations.
Local Abbreviation v := var.

Section Top.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r U s y mr kr rr j i1 i2 i3 i4 : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation rhs := [rr;kr;mr;y;s;U].
Local Abbreviation h := [i4;i3;i2;i1;j].
Local Abbreviation tau := [kr;mr;y;s;U].
Local Abbreviation r_type := (ChiRightUpperLiftComponents.r_type variance side E X p T u u' ell).
Local Abbreviation a := (thenm U T E s u).
Local Abbreviation b := (thenm U T E s u').
Local Abbreviation on x := (thenm U E X x p).
Local Abbreviation pref := (post_lift_cell variance side U E X a b
  (pre_lift_cell variance side U T E s u u' ell) p).
Local Abbreviation x := (post_lift_cell variance side U E X a y mr p).
Local Abbreviation y' := (ChiRightConeRebase.prefix_compose variance side U X (on a) (on b) (on y) pref kr).
Local Abbreviation whiskered := (pre_whiskered_directed_equation variance side W U X j (on a) (on y) x y' rr).
Local Definition equation_type := right_whiskered_equation_type variance side W U E X T j p u u' ell s y mr kr.
Definition right_upper_morphism_readout_type :=
  eqT equation_type (carried_ (part_at R args 5) (h ++ tau)) whiskered.

Theorem right_upper_morphism_readout :
  mor_ty Last (entries R) 5 args rhs h (one_mor Last (entries R) args) =
  right_upper_morphism_readout_type.
Proof.
  set (lower := ChiRightUpperLiftComponents.upper variance side E X p T u u').
  assert (R_shape : R = Sg Last (field r_type [Some 1] :: lower)).
  { rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
  assert (prefix : carrier_cone lower).
  { exact (ChiRightUpperLiftComponents.upper_carrier variance side E X p T u u'). }
  assert (ty_base : base_of (view r_type) = Some ([v 4], wk 5 X)).
  { unfold ChiRightUpperLiftComponents.r_type, right_cone_comparison_type. destruct variance, side; reflexivity. }
  assert (image : r_type[^ tau] = right_cone_comparison_type variance side E X p T u u' ell U s y mr kr).
  { unfold ChiRightUpperLiftComponents.r_type. rewrite right_cone_comparison_type_substitution.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  unfold right_upper_morphism_readout_type.
  rewrite R_shape.
  change (mor_ty Last (field r_type [Some 1] :: lower) (total mor_size lower + 0) args rhs h
    (one_mor Last (field r_type [Some 1] :: lower) args) =
    eqT equation_type (carried_ (part_at (Sg Last (field r_type [Some 1] :: lower)) args 5) (h ++ tau)) whiskered).
  rewrite mor_type_at_entry_component.
  change (comp_at self_pull Last lower (atom_of r_type [Some 1]) [k;m;z;t;W] tau h
    (one_mor Last lower [k;m;z;t;W]) r rr =
    eqT equation_type (carried_ (part_at (Sg Last (field r_type [Some 1] :: lower)) args 5) (h ++ tau)) whiskered).
  pose proof (carrier_cone_morphism_comparison [] [] (firstn 4 lower) r_type (wk 5 X) r [k;m;z;t;W] rr tau h
    eq_refl prefix ty_base eq_refl eq_refl) as shape.
  rewrite image, ChiRightEquationTransport.right_comparison_shape in shape.
  change (comp_at self_pull Last (firstn 4 lower ++ [carrier]) (atom_of r_type [Some 1]) [k;m;z;t;W] tau h (one_mor Last (firstn 4 lower ++ [carrier]) [k;m;z;t;W]) r rr = eqT equation_type (carried_ (part_at (Sg Last (field r_type [Some 1] :: lower)) args 5) (h ++ tau)) whiskered).
  rewrite shape.
  change (eqT (ty_of (hom_of (pre W j (Cel (view (eqT (arrv variance side U X (on a) (on y)) x y')) rr))))
    (carried_ (part_at (Sg Last (field r_type [Some 1] :: lower)) args 5) (h ++ tau)) whiskered =
    eqT equation_type (carried_ (part_at (Sg Last (field r_type [Some 1] :: lower)) args 5) (h ++ tau)) whiskered).
  rewrite pre_whiskered_directed_equation_type.
  unfold equation_type, right_whiskered_equation_type, pre_lift_arrow_equation_type,
    ChiRightConePrecompositionInput.pulled_base, ChiRightConePrecompositionInput.lifted_m, ChiRightConePrecompositionInput.lifted_composed,
    ChiRightConePrecompositionInput.post_m, ChiRightConePrecompositionInput.composed, ChiRightConePrecompositionInput.post_prefix, ChiRightConePrecompositionInput.prefix, ChiRightConePrecompositionInput.a, ChiRightConePrecompositionInput.b, ChiRightConePrecompositionInput.base,
    DirectedArrowPrecomposition.seq_, ChiRightConeRebase.prefix_compose.
  reflexivity.
Qed.
End Top.
