(* Ambient support alone does not make the original bare structure slice
   stable. Its malformed inner value misreads a generated comma source. *)
From CaTTExp.Kernel Require Import Places Rules.
From CaTTExp.Facts Require Import ConeSubstitution PlacesAmbientCarrierProjection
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

Local Lemma bare_has_original_slice : sliced [carrier] base [] (entries bare).
Proof.
  destruct source_is_over_old_core as (p & projected).
  unfold bare, cone. cbn [entries]. eapply sliced_cone with (q := p).
  - exact (carriers_over_sliced [carrier] base).
  - rewrite app_nil_r. change (lies_over [carrier] base Cs (unwk 1 (wk 1 source)) p).
    now rewrite unwk_wk.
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

Theorem ambient_bare_structure_does_not_preserve_its_slice :
  over_ctx 1 (gen bare 0) /\ lies_over [carrier] base [] (gen bare 0) (gen bare 1) /\
  ~ sliced [carrier] (sub (up_sub 1 shift) base) [] (entries (sub_sg (up_sub 1 shift) bare)).
Proof.
  split; [exact bare_ambient|]. split.
  - apply lies_structure; [reflexivity|exact bare_has_original_slice].
  - rewrite substitute_entries_direction. unfold bare. cbn [entries].
    rewrite substitute_entries_cons. unfold Cs. rewrite carriers_over_action.
    change (~ sliced [carrier] (var 2) []
      (star_cell To (sub_value (up_sub 4 (up_sub 1 shift)) malformed)
        (sub_value (up_sub 4 (up_sub 1 shift)) malformed) None [] :: carriers_over (var 2))).
    rewrite !malformed_ignores_ambient_action by lia.
    intro valid. inversion valid; subst; try contradiction.
    match goal with
    | projected : lies_over [carrier] (var 2) _ (val_source malformed) ?p |- False =>
      rewrite app_nil_r in projected;
      change (lies_over [carrier] (var 2) (carriers_over (var 2)) (unwk 1 (wk 1 source)) p) in projected;
      rewrite unwk_wk in projected; exact (old_source_cannot_project_over_new_core p projected)
    end.
Qed.

Theorem bare_structure_generator_has_no_typing Σ Γ A :
  ~ derivable Σ (j_tm Γ (gen bare 0) A).
Proof.
  intro typed.
  change (derivable Σ (j_tm Γ
    (gen (Sg Last ([] ++ star_cell To malformed malformed None [] :: Cs)) 0) A)) in typed.
  destruct (generated_star_values Σ Γ Last [] Cs To malformed malformed None [] 0 A typed)
    as [value _].
  unfold malformed in value.
  inversion value; subst.
  match goal with
  | nested : placed _ _ _ _ _ |- False =>
      inversion nested as [? ? ? ? ? members _ _]
  end.
  cbn [entries] in members.
  inversion members as [| ? ? ? ? ? ? prefix _]; subst.
  inversion prefix as [| ? ? ? ? ? ? _ el_entry]; subst.
  inversion el_entry; contradiction.
Qed.
