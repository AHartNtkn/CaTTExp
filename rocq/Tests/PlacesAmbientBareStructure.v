(* An ambient bare structure with a malformed cone is rejected even when
   the source read from the cone has a projection to Core(Z). *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Kernel Require Import Places Rules.
From CaTTExp.Facts Require Import CarrierProjectionStep ConeSubstitution
  PlacesAmbientCarrierWitness PlacesAmbientCommaShape PlacesAmbientOrdinaryComma PlacesAmbientSyntax
  SignatureProjectionTyping SliceProjectionSteps SourceSubstitution StructureSourceSubstitution StructureSourceWeakening.

Local Definition base := var 1.
Local Definition shift i := var (S i).
Local Definition pair_over Z es := proj (core_at (carrier :: es) Z) :: carrier :: es.
Local Definition carriers_over Z := pair_over Z (pair_over Z []).
Local Definition Cs := carriers_over base.
Local Definition C := core_at Cs base.
Local Definition source := gen (comma_ob_sg true 0 (var 3) (var 1) C (var 2) (var 0)) 0.
Local Definition malformed := structure (var 0) (Sg First [proj (wk 1 source); el Cocart After]).
Local Definition cone := star_cell To malformed malformed None [].
Local Definition bare := Sg Last (cone :: Cs).

Local Lemma pair_over_action f Z es :
  substitute_entries f (pair_over Z es) = pair_over (sub f Z) (substitute_entries f es).
Proof.
  unfold pair_over. rewrite substitute_entries_cons.
  change (proj (sub (up_sub (total entry_size (carrier :: es)) f) (core_at (carrier :: es) Z))
    :: substitute_entries f (carrier :: es) =
    proj (core_at (carrier :: substitute_entries f es) (sub f Z)) :: carrier :: substitute_entries f es).
  now rewrite core_at_substituted_entries, substitute_entries_cons.
Qed.

Local Lemma carriers_over_action f Z :
  substitute_entries f (carriers_over Z) = carriers_over (sub f Z).
Proof. unfold carriers_over. now rewrite !pair_over_action. Qed.

Local Lemma carriers_over_sliced hid Z : sliced hid Z [] (carriers_over Z).
Proof.
  unfold carriers_over, pair_over.
  apply sliced_carrier; [|now left]. apply sliced_carrier; [constructor|now left].
Qed.

Local Lemma old_carrier_projection i : is_carrier Cs (S i) = true ->
  lies_over [carrier] base Cs (var (S i)) (var i).
Proof.
  intro found.
  destruct (sliced_carrier_has_projection _ _ _ _ (S i) (carriers_over_sliced [carrier] base) found)
    as (p & valid).
  rewrite app_nil_r in valid.
  destruct (carrier_projection_is_companion _ _ _ _ _ found valid) as (j & same & ->).
  now injection same as ->.
Qed.

Local Lemma source_is_over_old_core : exists p, lies_over [carrier] base Cs source p.
Proof.
  unfold source. eexists. eapply lies_comma with (q := var 0).
  - exact (old_carrier_projection 0 eq_refl).
  - right. split; [reflexivity|]. split; [reflexivity|].
    exact (old_carrier_projection 2 eq_refl).
Qed.

Local Lemma malformed_ignores_ambient_action f k : 0 < k ->
  sub_value (up_sub k f) malformed = malformed.
Proof.
  intro positive.
  change (structure (up_sub k f 0)
    (Sg First [proj (sub (up_sub 8 (up_sub k f)) (wk 1 source)); el Cocart After]) = malformed).
  rewrite up_sub_keeps by lia.
  assert (actions : forall i, up_sub 8 (up_sub k f) i = up_sub (1 + (7 + k)) f i).
  { intro i. exact (up_sub_nested f 8 k i). }
  rewrite (SourceSubstitution.sub_agree _ _ _ actions), sub_wk_across.
  assert (core_shape : C = core (var 5)).
  { change (wk 4 (core (var 1)) = core (var 5)).
    now rewrite StructureSourceWeakening.core_weakening. }
  assert (same : sub (up_sub (7 + k) f) source = source).
  { unfold source. rewrite comma_gen_substitution, core_shape, core_ambient_substitution.
    assert (stays : forall i, i < 7 + k -> sub (up_sub (7 + k) f) (var i) = var i).
    { intros i within. now apply up_sub_keeps. }
    now rewrite !stays by lia. }
  now rewrite same.
Qed.

Local Lemma malformed_not_value vis hid bz :
  ~ star_term vis hid bz malformed.
Proof.
  unfold malformed. intro valid. inversion valid; subst; contradiction.
Qed.

Local Lemma malformed_cone_cannot_slice hid Z es :
  ~ sliced hid Z [] (cone :: es).
Proof.
  unfold cone. intro valid. inversion valid; subst; try contradiction.
  - match goal with
    | shape : _ = proj _ \/ (exists _, _ = field _ _) |- _ =>
      destruct shape as [same|[r same]]; discriminate same
    end.
  - eapply malformed_not_value; eassumption.
Qed.

Local Lemma bare_ambient : over_ctx 1 (gen bare 0).
Proof.
  exists (gen (Sg Last (cone :: carriers_over (var 0))) 0).
  change (gen (wk_sg 1 (Sg Last (cone :: carriers_over (var 0)))) 0 = gen bare 0).
  rewrite ConeSubstitution.wk_sg_as_sub.
  change (gen (Sg Last (substitute_entries (fun i => var (1 + i))
    (cone :: carriers_over (var 0)))) 0 = gen bare 0).
  rewrite substitute_entries_cons, carriers_over_action.
  change (gen (Sg Last (star_cell To (sub_value (up_sub 4 (fun i => var (1+i))) malformed)
    (sub_value (up_sub 4 (fun i => var (1+i))) malformed) None [] :: Cs)) 0 = gen bare 0).
  now rewrite !malformed_ignores_ambient_action by lia.
Qed.

Local Lemma old_core_is_not_new_core : C <> core_at (carriers_over (var 2)) (var 2).
Proof.
  change (wk 4 (core (var 1)) <> wk 4 (core (var 2))).
  rewrite !StructureSourceWeakening.core_weakening.
  intros same. apply (f_equal (fun t => match t with gen P _ => StructureSourceWeakening.signature_projection P
    | _ => None end)) in same.
  change (StructureSourceWeakening.signature_projection (core_sg (var 5)) =
    StructureSourceWeakening.signature_projection (core_sg (var 6))) in same.
  rewrite !StructureSourceWeakening.projection_of_core in same. discriminate same.
Qed.

Local Lemma old_source_cannot_project_over_new_core p :
  ~ lies_over [carrier] (var 2) (carriers_over (var 2)) source p.
Proof.
  intro projected. unfold source in projected.
  destruct (ordinary_carrier_comma_projection_origin [carrier] (var 2) (carriers_over (var 2))
    true 0 1 (var 3) C (var 2) (var 0) p ltac:(change (1 < 4); lia) projected)
    as [(q & local & [(ambient & _)|(same & _)] & _) |(same & _)].
  - exact (protected_variable_not_fixed (carriers_over (var 2)) [carrier] 3
      ltac:(change (3 < 5); lia) ambient).
  - exact (old_core_is_not_new_core same).
  - exact (old_core_is_not_new_core same).
Qed.

Theorem bare_cone_source_projects_only_over_the_original_base :
  (exists p, lies_over [carrier] base Cs source p) /\
  (forall p, ~ lies_over [carrier] (var 2) (carriers_over (var 2)) source p).
Proof. split; [exact source_is_over_old_core|exact old_source_cannot_project_over_new_core]. Qed.

Theorem ambient_bare_structure_is_rejected_before_and_after_substitution :
  over_ctx 1 (gen bare 0) /\
  ~ sliced [carrier] base [] (entries bare) /\
  ~ sliced [carrier] (sub (up_sub 1 shift) base) [] (entries (sub_sg (up_sub 1 shift) bare)).
Proof.
  split; [exact bare_ambient|]. split.
  - apply malformed_cone_cannot_slice.
  - rewrite substitute_entries_direction. unfold bare. cbn [entries].
    rewrite substitute_entries_cons. unfold Cs. rewrite carriers_over_action.
    change (~ sliced [carrier] (var 2) []
      (star_cell To (sub_value (up_sub 4 (up_sub 1 shift)) malformed)
        (sub_value (up_sub 4 (up_sub 1 shift)) malformed) None [] :: carriers_over (var 2))).
    rewrite !malformed_ignores_ambient_action by lia.
    apply malformed_cone_cannot_slice.
Qed.

Example ambient_bare_structure_checker_rejects :
  sliced_b 12 [carrier] base [] (entries bare) = false /\
  lies_b 12 [carrier] base [] (gen bare 0) = None.
Proof. vm_compute. auto. Qed.

Theorem bare_structure_generator_has_no_typing Σ Γ A :
  ~ derivable Σ (j_tm Γ (gen bare 0) A).
Proof.
  intro typed.
  change (derivable Σ (j_tm Γ
    (gen (Sg Last ([] ++ star_cell To malformed malformed None [] :: Cs)) 0) A)) in typed.
  destruct (generated_star_values Σ Γ Last [] Cs To malformed malformed None [] 0 A typed)
    as [bz [value _]].
  eapply malformed_not_value; eassumption.
Qed.
