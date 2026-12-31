(* The directed component of the canonical lift to a lax comma. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationCommaFormation LiftRenaming PullbackMorphismFormation
  SourceSubstitution TermFormation.
Import ListNotations.

Section LaxComma.
Context (variance : sign) (side : side) (E X p W e x arrow : tm).

Local Definition Q := comma_sg variance side E X p.
Local Definition args := [arrow; x; e; W].
Local Definition T := gen Q 0.
Local Definition a := gen Q 1.
Local Definition b := gen Q 2.
Local Definition k := lft Q args 0.
Local Definition i := lft Q args 1.
Local Definition j := lft Q args 2.
Local Definition first_entry := field (mapT (var 0) (wk 1 E)) [Some 1].
Local Definition second_entry := field (mapT (var 1) (wk 2 X)) [Some 1].
Local Definition third_type :=
  arrv variance side (var 2) (wk 3 X)
    (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p)) (var 0).
Local Definition third_entry := field third_type [Some 1].
Local Definition prefix := [second_entry; first_entry; carrier].

Local Lemma entries_shape : entries Q = third_entry :: prefix.
Proof. unfold Q, third_entry, third_type, prefix, first_entry, second_entry. now destruct variance, side. Qed.

Local Lemma prefix_shape : carrier_cone prefix.
Proof.
  unfold prefix, second_entry, first_entry.
  apply (carrier_cone_field [field (mapT (var 0) (wk 1 E)) [Some 1]]
      (mapT (var 1) (wk 2 X)) (wk 2 X)).
  - exact (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
      carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
  - reflexivity.
  - apply Nat.le_0_l.
  - apply Nat.le_0_l.
Qed.

Section Components.
Context (k0 i0 j0 : tm).

Definition lax_comma_morphism_carried_arrow := carried_ (part_at Q args 3) [j0; i0; k0; b; a; T].
Definition lax_comma_morphism_restricted_arrow :=
  pre W k0 (celv variance side T X (thenm T E X a p) b (gen Q 3)).
Definition lax_comma_directed_morphism_type :=
  eqT (ty_of (hom_of lax_comma_morphism_restricted_arrow))
    lax_comma_morphism_carried_arrow (term lax_comma_morphism_restricted_arrow).

Lemma lax_comma_directed_morphism_shape :
  mor_ty Last (entries Q) 3 args (gens Q) [j0; i0; k0] (one_mor Last (entries Q) args) =
  lax_comma_directed_morphism_type.
Proof.
  change (gens Q) with [gen Q 3; b; a; T].
  rewrite entries_shape at 1 2.
  change (mor_ty Last (third_entry :: prefix) 3 args [gen Q 3; b; a; T] [j0; i0; k0]
    (one_mor Last (third_entry :: prefix) args)) with
    (comp_at self_pull Last prefix (atom_of third_type [Some 1]) [x; e; W] [b; a; T]
      [j0; i0; k0] (one_mor Last prefix [x; e; W]) arrow (gen Q 3)).
  assert (base_shape : base_of (view third_type) = Some ([var 2], wk 3 X)).
  { unfold third_type. now destruct variance, side. }
  pose proof (carrier_cone_morphism_comparison [] [] [second_entry; first_entry] third_type (wk 3 X)
    arrow [x; e; W] (gen Q 3) [b; a; T] [j0; i0; k0] eq_refl prefix_shape base_shape eq_refl eq_refl) as row.
  cbn [app] in row. fold prefix third_entry in row.
  assert (P_shape : Sg Last (third_entry :: prefix) = Q).
  { unfold Q, third_entry, third_type, prefix, first_entry, second_entry. now destruct variance, side. }
  rewrite P_shape in row. fold args in row.
  assert (image : third_type[^ [b; a; T]] = arrv variance side T X (thenm T E X a p) b).
  { unfold third_type. destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub.
    all: rewrite PasteSubstitution.subst_thenm.
    all: now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  unfold lax_comma_directed_morphism_type, lax_comma_morphism_restricted_arrow, lax_comma_morphism_carried_arrow.
  unfold celv. rewrite row. now rewrite image.
Qed.

Definition lax_comma_first_morphism_type :=
  eqm W E (carried_ (part_at Q args 1) [k0; T]) (thenm W T E k0 a).

Definition lax_comma_second_morphism_type :=
  eqm W X (carried_ (part_at Q args 2) [i0; k0; a; T]) (thenm W T X k0 b).

Lemma lax_comma_first_morphism_shape :
  mor_ty Last (entries Q) 1 args (gens Q) [k0] (one_mor Last (entries Q) args) =
  lax_comma_first_morphism_type.
Proof.
  change (gens Q) with [gen Q 3; b; a; T].
  rewrite entries_shape at 1 2.
  change (mor_ty Last (third_entry :: prefix) 1 args [gen Q 3; b; a; T] [k0]
    (one_mor Last (third_entry :: prefix) args)) with
    (comp_at self_pull Last [carrier] (atom_of (mapT (var 0) (wk 1 E)) [Some 1])
      [W] [T] [k0] (one_mor Last [carrier] [W]) e a).
  pose proof (carrier_cone_morphism_comparison [third_entry; second_entry] [arrow; x] []
    (mapT (var 0) (wk 1 E)) (wk 1 E) e [W] a [T] [k0]
    eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. fold first_entry in row; fold prefix in row.
  assert (P_shape : Sg Last (third_entry :: prefix) = Q) by exact (f_equal (Sg Last) (eq_sym entries_shape)).
  rewrite P_shape in row. fold args in row.
  unfold lax_comma_first_morphism_type. rewrite row.
  assert (image : (mapT (var 0) (wk 1 E))[^ [T]] = mapT T E).
  { change (mapT T ((wk (length [T]) E)[! [T]]) = mapT T E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Lemma lax_comma_second_morphism_shape :
  mor_ty Last (entries Q) 2 args (gens Q) [i0; k0] (one_mor Last (entries Q) args) =
  lax_comma_second_morphism_type.
Proof.
  change (gens Q) with [gen Q 3; b; a; T].
  rewrite entries_shape at 1 2.
  change (mor_ty Last (third_entry :: prefix) 2 args [gen Q 3; b; a; T] [i0; k0]
    (one_mor Last (third_entry :: prefix) args)) with
    (comp_at self_pull Last [first_entry; carrier] (atom_of (mapT (var 1) (wk 2 X)) [Some 1])
      [e; W] [a; T] [i0; k0] (one_mor Last [first_entry; carrier] [e; W]) x b).
  pose proof (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
    carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [third_entry] [arrow] [first_entry]
    (mapT (var 1) (wk 2 X)) (wk 2 X) x [e; W] b [a; T] [i0; k0]
    eq_refl first eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. fold second_entry in row; fold prefix in row.
  assert (P_shape : Sg Last (third_entry :: prefix) = Q) by exact (f_equal (Sg Last) (eq_sym entries_shape)).
  rewrite P_shape in row. fold args in row.
  unfold lax_comma_second_morphism_type. rewrite row.
  assert (image : (mapT (var 1) (wk 2 X))[^ [a; T]] = mapT T X).
  { change (mapT T ((wk (length [a; T]) X)[! [a; T]]) = mapT T X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

End Components.

Definition lax_comma_carried_arrow := carried_ (part_at Q args 3) [j; i; k; b; a; T].
Definition lax_comma_restricted_arrow :=
  pre W k (celv variance side T X (thenm T E X a p) b (gen Q 3)).
Definition lax_comma_cell_component_type :=
  eqT (ty_of (hom_of lax_comma_restricted_arrow))
    lax_comma_carried_arrow (term lax_comma_restricted_arrow).

Definition lax_comma_first_component_type :=
  eqm W E (carried_ (part_at Q args 1) [k; T]) (thenm W T E k a).

Definition lax_comma_second_component_type :=
  eqm W X (carried_ (part_at Q args 2) [i; k; a; T]) (thenm W T X k b).

Local Lemma directed_component_shape :
  lift_result_type Q args 3 = lax_comma_cell_component_type.
Proof. exact (lax_comma_directed_morphism_shape k i j). Qed.

Local Lemma first_component_shape : lift_result_type Q args 1 = lax_comma_first_component_type.
Proof. exact (lax_comma_first_morphism_shape k). Qed.

Local Lemma second_component_shape : lift_result_type Q args 2 = lax_comma_second_component_type.
Proof. exact (lax_comma_second_morphism_shape k i). Qed.

Local Lemma lax_comma_component_from_map Σ Γ n : n < 4 ->
  derivable Σ (j_tm Γ k (mapT W T)) ->
  derivable Σ (j_tm Γ (lft Q args n) (lift_result_type Q args n)).
Proof.
  intros inside typed.
  apply term_derivation_iff in typed as (ps & computed & premises).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  unfold k in premises_eq. rewrite LiftRenaming.lift_row in premises_eq.
  assert (width : sg_mor Q = 4) by (unfold Q; now destruct variance, side).
  rewrite width in premises_eq. cbn [Nat.ltb option_map fst] in premises_eq.
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact premises].
  rewrite LiftRenaming.lift_row, width. now rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside).
Qed.

Theorem lax_comma_map_components_typed Σ Γ :
  derivable Σ (j_tm Γ k (mapT W T)) ->
  derivable Σ (j_tm Γ i lax_comma_first_component_type) /\
  derivable Σ (j_tm Γ j lax_comma_second_component_type).
Proof.
  intro typed. split.
  - rewrite <- first_component_shape. apply lax_comma_component_from_map; [lia|exact typed].
  - rewrite <- second_component_shape. apply lax_comma_component_from_map; [lia|exact typed].
Qed.

Theorem lax_comma_cell_component_typed Σ Γ :
  derivable Σ (j_tm Γ k (mapT W T)) ->
  derivable Σ (j_tm Γ (lft Q args 3) lax_comma_cell_component_type).
Proof.
  intro typed.
  rewrite <- directed_component_shape. apply lax_comma_component_from_map; [lia|exact typed].
Qed.
End LaxComma.
