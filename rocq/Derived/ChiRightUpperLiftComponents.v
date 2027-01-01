(* The two upper right-cone lift components compare carried and precomposed fields. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierConeLiftReadout ConeSubstitution JudgmentPresentations LiftRenaming TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiRightRestrictionNaturality ChiSourceChange.
Import ListNotations.

Section Components.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation m_R := (gen R 3).
Local Abbreviation k_R := (gen R 4).
Local Abbreviation r_R := (gen R 5).
Local Definition t_entry := field (mapT (var 0) (wk 1 T)) [Some 1].
Local Definition z_entry := field (mapT (var 1) (wk 2 E)) [Some 1].
Local Definition m_type :=
  arrv variance side (var 2) (wk 3 E) (thenm (var 2) (wk 3 T) (wk 3 E) (var 1) (wk 3 u)) (var 0).
Local Definition k_type :=
  right_cone_base_type variance side (wk 4 E) (wk 4 X) (wk 4 p) (wk 4 T) (wk 4 u') (var 3) (var 2) (var 1).
Local Definition r_type :=
  right_cone_comparison_type variance side (wk 5 E) (wk 5 X) (wk 5 p) (wk 5 T) (wk 5 u) (wk 5 u') (wk 5 ell)
    (var 4) (var 3) (var 2) (var 1) (var 0).
Local Definition m_entry := field m_type [Some 1].
Local Definition k_entry := field k_type [Some 1].
Local Definition r_entry := field r_type [Some 1].
Local Definition middle := [m_entry;z_entry;t_entry;carrier].
Local Definition upper := [k_entry;m_entry;z_entry;t_entry;carrier].

Local Opaque thenm.
Local Lemma signature_shape : Sg Last (r_entry :: upper) = R.
Proof.
  rewrite (right_cone_shape variance side E X p T u u' ell), ChiSourceChange.left_chi_shape. reflexivity.
Qed.
Local Lemma generators : gens R = [r_R;k_R;m_R;y;s;U].
Proof.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (size & _).
  unfold gens. now rewrite size.
Qed.
Local Lemma middle_carrier : carrier_cone middle.
Proof.
  unfold middle, m_entry, z_entry, t_entry.
  apply (carrier_cone_field [field (mapT (var 1) (wk 2 E)) [Some 1];field (mapT (var 0) (wk 1 T)) [Some 1]]
    m_type (wk 3 E)).
  - apply (carrier_cone_field [field (mapT (var 0) (wk 1 T)) [Some 1]] (mapT (var 1) (wk 2 E)) (wk 2 E)).
    + exact (carrier_cone_field [] (mapT (var 0) (wk 1 T)) (wk 1 T)
        carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
    + reflexivity.
    + apply Nat.le_0_l.
    + apply Nat.le_0_l.
  - unfold m_type. destruct variance, side; reflexivity.
  - unfold m_type. destruct variance, side; cbn; lia.
  - unfold m_type. destruct variance, side; cbn; lia.
Qed.
Local Lemma upper_carrier : carrier_cone upper.
Proof.
  apply (carrier_cone_field [m_entry;z_entry;t_entry] k_type (wk 4 X)); try exact middle_carrier.
  - unfold k_type, right_cone_base_type. destruct variance, side; reflexivity.
  - unfold k_type, right_cone_base_type. destruct variance, side; cbn; lia.
  - unfold k_type, right_cone_base_type. destruct variance, side; cbn; lia.
Qed.

Local Abbreviation j := (lft R args 0).
Local Abbreviation h4 := (lifts R args 4).
Local Abbreviation h5 := (lifts R args 5).
Local Abbreviation tau4 := [m_R;y;s;U].
Local Abbreviation tau5 := [k_R;m_R;y;s;U].
Definition right_upper_lift_arrow :=
  pre W j (Cel (view (k_type[^tau4])) k_R).
Definition right_upper_lift_equation :=
  pre W j (Cel (view (r_type[^tau5])) r_R).
Definition right_upper_arrow_component_type :=
  eqT (ty_of (hom_of right_upper_lift_arrow)) (carried_ (part_at R args 4) (h4 ++ tau4))
    (term right_upper_lift_arrow).
Definition right_upper_equation_component_type :=
  eqT (ty_of (hom_of right_upper_lift_equation)) (carried_ (part_at R args 5) (h5 ++ tau5))
    (term right_upper_lift_equation).

Local Lemma arrow_shape : lift_result_type R args 4 = right_upper_arrow_component_type.
Proof.
  assert (base : base_of (view k_type) = Some ([var 3], wk 4 X)).
  { unfold k_type, right_cone_base_type. destruct variance, side; reflexivity. }
  pose proof (carrier_cone_lift_component_shape [r_type] k_type [m_entry;z_entry;t_entry]
    (wk 4 X) [r] k [m;z;t;W] [r_R] k_R tau4 4
    eq_refl eq_refl middle_carrier base eq_refl eq_refl) as shape.
  cbv beta iota zeta delta [CarrierConeLiftReadout.fields map app] in shape.
  fold r_type k_type m_type r_entry k_entry m_entry z_entry t_entry upper in shape.
  rewrite signature_shape in shape.
  exact (shape generators).
Qed.
Local Lemma equation_shape : lift_result_type R args 5 = right_upper_equation_component_type.
Proof.
  assert (base : base_of (view r_type) = Some ([var 4], wk 5 X)).
  { unfold r_type, right_cone_comparison_type. destruct variance, side; reflexivity. }
  pose proof (carrier_cone_lift_component_shape [] r_type [k_entry;m_entry;z_entry;t_entry]
    (wk 5 X) [] r [k;m;z;t;W] [] r_R tau5 5
    eq_refl eq_refl upper_carrier base eq_refl eq_refl) as shape.
  cbv beta iota zeta delta [CarrierConeLiftReadout.fields map app] in shape.
  fold r_type k_type m_type r_entry k_entry m_entry z_entry t_entry upper in shape.
  rewrite signature_shape in shape.
  exact (shape generators).
Qed.

Theorem right_upper_lift_components_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma (lft R args 4) right_upper_arrow_component_type) /\
  derivable Sigma (j_tm Gamma (lft R args 5) right_upper_equation_component_type).
Proof.
  intro typed.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (_ & width).
  split.
  - rewrite <- arrow_shape. eapply lift_component_from_carrier_typed; [rewrite width; lia|exact typed].
  - rewrite <- equation_shape. eapply lift_component_from_carrier_typed; [rewrite width; lia|exact typed].
Qed.
End Components.
