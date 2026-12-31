(* The square component of the canonical map to an ordinary pullback. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FamilyPullbackCommaTyping FamilyPullbackLifts LiftRenaming PasteSubstitution PullbackMorphismFormation
  SourceSubstitution TermFormation.
Import ListNotations.

Section PullbackSquare.
Context (E S X p t W e x square : tm).

Local Definition P := pull_sg E S X p t.
Local Definition args := [square; x; e; W].
Local Definition U := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition k := lft P args 0.
Local Definition i := lft P args 1.
Local Definition j := lft P args 2.
Local Definition A1 := field (mapT (var 0) (wk 1 E)) [Some 1].
Local Definition A2 := field (mapT (var 1) (wk 2 S)) [Some 1].
Local Definition square_type := eqm (var 2) (wk 3 X)
  (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p))
  (thenm (var 2) (wk 3 S) (wk 3 X) (var 0) (wk 3 t)).
Local Definition A3 := field square_type [Some 1].
Local Definition prefix := [A2; A1; carrier].

Local Lemma prefix_shape : carrier_cone prefix.
Proof.
  unfold prefix, A1, A2.
  apply (carrier_cone_field [field (mapT (var 0) (wk 1 E)) [Some 1]] (mapT (var 1) (wk 2 S)) (wk 2 S)).
  - exact (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
      carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)).
  - reflexivity.
  - apply Nat.le_0_l.
  - apply Nat.le_0_l.
Qed.

Definition pullback_morphism_square_carried h0 h1 h2 :=
  carried_ (part_at P args 3) [h2; h1; h0; b; a; U].

Definition pullback_square_carried := pullback_morphism_square_carried k i j.

Definition pullback_morphism_square_type h0 h1 h2 :=
  let left := thenm U E X a p in let right := thenm U S X b t in
  eqq W X (thenm W U X h0 left) (thenm W U X h0 right)
    (pullback_morphism_square_carried h0 h1 h2) (wh W U X h0 left right (gen P 3)).

Definition pullback_square_component_type := pullback_morphism_square_type k i j.

Lemma pullback_square_morphism_row h0 h1 h2 :
  mor_ty Last (entries P) 3 args (gens P) [h2; h1; h0] (one_mor Last (entries P) args) =
  pullback_morphism_square_type h0 h1 h2.
Proof.
  change (gens P) with [gen P 3; b; a; U].
  change (mor_ty Last (entries P) 3 args [gen P 3; b; a; U] [h2; h1; h0]
    (one_mor Last (entries P) args)) with
    (comp_at self_pull Last prefix (atom_of square_type [Some 1]) [x; e; W] [b; a; U]
      [h2; h1; h0] (one_mor Last prefix [x; e; W]) square (gen P 3)).
  pose proof (carrier_cone_morphism_comparison [] [] [A2; A1] square_type (wk 3 X)
    square [x; e; W] (gen P 3) [b; a; U] [h2; h1; h0] eq_refl prefix_shape eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. fold prefix A3 in row.
  change (Sg Last (A3 :: prefix)) with P in row.
  fold args in row.
  assert (image : square_type[^ [b; a; U]] =
    eqm U X (thenm U E X a p) (thenm U S X b t)).
  { unfold square_type. rewrite subst_eqm, !subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  unfold pullback_morphism_square_type, pullback_morphism_square_carried, wh.
  now rewrite row, image.
Qed.

Definition pullback_first_morphism_type h0 :=
  eqm W E (carried_ (part_at P args 1) [h0; U]) (thenm W U E h0 a).

Definition pullback_second_morphism_type h0 h1 :=
  eqm W S (carried_ (part_at P args 2) [h1; h0; a; U]) (thenm W U S h0 b).

Definition pullback_first_component_type := pullback_first_morphism_type k.
Definition pullback_second_component_type := pullback_second_morphism_type k i.

Lemma pullback_first_morphism_row h0 :
  mor_ty Last (entries P) 1 args (gens P) [h0] (one_mor Last (entries P) args) =
  pullback_first_morphism_type h0.
Proof.
  change (gens P) with [gen P 3; b; a; U].
  transitivity (comp_at self_pull Last [carrier] (atom_of (mapT (var 0) (wk 1 E)) [Some 1])
    [W] [U] [h0] (one_mor Last [carrier] [W]) e a); [reflexivity|].
  pose proof (carrier_cone_morphism_comparison [A3; A2] [square; x] []
    (mapT (var 0) (wk 1 E)) (wk 1 E) e [W] a [U] [h0]
    eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. fold A1 in row; fold prefix in row.
  change (Sg Last (A3 :: prefix)) with P in row. fold args in row.
  unfold pullback_first_morphism_type. rewrite row.
  assert (image : (mapT (var 0) (wk 1 E))[^ [U]] = mapT U E).
  { change (mapT U ((wk (length [U]) E)[! [U]]) = mapT U E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Lemma pullback_second_morphism_row h0 h1 :
  mor_ty Last (entries P) 2 args (gens P) [h1; h0] (one_mor Last (entries P) args) =
  pullback_second_morphism_type h0 h1.
Proof.
  change (gens P) with [gen P 3; b; a; U].
  transitivity (comp_at self_pull Last [A1; carrier] (atom_of (mapT (var 1) (wk 2 S)) [Some 1])
    [e; W] [a; U] [h1; h0] (one_mor Last [A1; carrier] [e; W]) x b); [reflexivity|].
  pose proof (carrier_cone_field [] (mapT (var 0) (wk 1 E)) (wk 1 E)
    carrier_cone_base eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [A3] [square] [A1]
    (mapT (var 1) (wk 2 S)) (wk 2 S) x [e; W] b [a; U] [h1; h0]
    eq_refl first eq_refl eq_refl eq_refl) as row.
  cbn [app] in row. fold A2 in row; fold prefix in row.
  change (Sg Last (A3 :: prefix)) with P in row. fold args in row.
  unfold pullback_second_morphism_type. rewrite row.
  assert (image : (mapT (var 1) (wk 2 S))[^ [a; U]] = mapT U S).
  { change (mapT U ((wk (length [a; U]) S)[! [a; U]]) = mapT U S).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite image.
Qed.

Local Lemma first_component_shape : lift_result_type P args 1 = pullback_first_component_type.
Proof. exact (pullback_first_morphism_row k). Qed.

Local Lemma second_component_shape : lift_result_type P args 2 = pullback_second_component_type.
Proof. exact (pullback_second_morphism_row k i). Qed.

Local Lemma square_component_shape : lift_result_type P args 3 = pullback_square_component_type.
Proof. exact (pullback_square_morphism_row k i j). Qed.

Local Lemma pullback_component_from_map Σ Γ n : n < 4 ->
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ (lft P args n) (lift_result_type P args n)).
Proof.
  intros inside typed.
  apply term_derivation_iff in typed as (ps & computed & premises).
  pose proof (f_equal (option_map fst) computed) as premises_eq.
  unfold k in premises_eq. rewrite LiftRenaming.lift_row in premises_eq.
  assert (width : sg_mor P = 4) by reflexivity.
  rewrite width in premises_eq. cbn [Nat.ltb option_map fst] in premises_eq.
  injection premises_eq as <-.
  eapply derive; [apply r_tm|exact premises].
  rewrite LiftRenaming.lift_row, width. now rewrite (Logic.proj2 (Nat.ltb_lt _ _) inside).
Qed.

Theorem pullback_map_components_typed Σ Γ :
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ i pullback_first_component_type) /\
  derivable Σ (j_tm Γ j pullback_second_component_type).
Proof.
  intro typed. split.
  - rewrite <- first_component_shape. apply pullback_component_from_map; [lia|exact typed].
  - rewrite <- second_component_shape. apply pullback_component_from_map; [lia|exact typed].
Qed.

Theorem pullback_square_component_typed Σ Γ :
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ (lft P args 3) pullback_square_component_type).
Proof.
  intro typed. rewrite <- square_component_shape.
  apply pullback_component_from_map; [lia|exact typed].
Qed.
End PullbackSquare.

Section LiftTargetSquare.
Context (variance : sign) (side : side) (E S X p t a o : tm).
Local Definition lift_pullback := pull_sg E S X p t.
Local Definition lift_args := pullback_lift_args variance side E S X p t a o.
Local Definition R := comma_sg variance side E X p.
Local Definition Q := comma_sg variance side (gen lift_pullback 0) S (gen lift_pullback 2).

Definition pullback_lift_target_square := lft lift_pullback lift_args 3.
Definition pullback_lift_target_square_type :=
  pullback_square_component_type E S X p t (gen Q 0) (nth 2 lift_args (var 0))
    (gen Q 2) (nth 0 lift_args (var 0)).

Theorem pullback_lift_target_square_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ pullback_lift_target_square pullback_lift_target_square_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type.
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o
    registry E_type S_type X_type p_type t_type a_type o_type) as (target_type & _).
  exact (pullback_square_component_typed E S X p t (gen Q 0) (nth 2 lift_args (var 0))
    (gen Q 2) (nth 0 lift_args (var 0)) Σ Γ target_type).
Qed.
End LiftTargetSquare.
