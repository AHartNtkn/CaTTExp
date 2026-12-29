(* Computed morphism components of ordinary operations with recorded inputs. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientOperationFormation ConeSubstitution
  MorphismSourceWeakening MorphismTelescopeFormation OrdinaryMorphismFormation
  PlacesAmbientSyntax RecordedSourceActions RenamingSound RenamingSyntax ResidualFormation RuleWidths SimultaneousWhiskArguments
  SimultaneousWhiskFormation SourceSubstitution Substitution SubstitutionJudgment.
Import ListNotations.

Definition operation_atom Xs R Z :=
  Atom (maps Xs Z) (with_records Xs R).

Lemma at_skip_telescope_arguments σ a i :
  a <= length σ -> at_ (skipn a σ) i = at_ σ (a + i).
Proof.
  intro width. unfold at_. rewrite nth_skipn, length_skipn.
  now replace (i - (length σ - a)) with (a + i - length σ) by lia.
Qed.

Lemma instantiate_weakened_prefix_source σ a X :
  a <= length σ -> sub (at_ σ) (wk a X) = sub (at_ (skipn a σ)) X.
Proof.
  intro bound. rewrite substitute_weakened_morphism_term.
  apply SourceSubstitution.sub_agree. intro i. symmetry. now apply at_skip_telescope_arguments.
Qed.

Lemma object_source_domain_at_record es σ τ h ones t r d :
  recorded es t (Some r) -> length σ = total entry_size es ->
  exists f, source_map self_pull d es σ τ h ones (of_ty t (Some r)) =
    Some ([sub (at_ σ) t], f).
Proof.
  intros [_ [X <-]] width. cbn [source_map].
  set (a := total entry_size (firstn (length es - r) es)).
  assert (bound : a <= length σ).
  { rewrite width. unfold a. pose proof (total_split entry_size (length es - r) es). lia. }
  change (exists f,
    Some (object_source_map d (skipn (length es - r) es) (skipn a σ)
      (skipn a τ)
      (skipn (total mor_size (firstn (length es - r) es)) h) (unwk a (wk a X))) =
    Some ([sub (at_ σ) (wk a X)], f)).
  rewrite unwk_wk, instantiate_weakened_prefix_source by exact bound.
  unfold object_source_map. eexists. reflexivity.
Qed.

Lemma operation_plug_domains d es Xs R σ τ h ones :
  Forall2 (recorded es) Xs R ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  flat_ins (map (sub (at_ τ)) Xs)
    (map (source_map self_pull d es σ τ h ones) (with_records Xs R)) =
  map (sub (at_ σ)) Xs.
Proof.
  intros records widthσ widthτ. induction records as [|X r Xs R record records IH]; [reflexivity|].
  change (flat_ins (sub (at_ τ) X :: map (sub (at_ τ)) Xs)
    (source_map self_pull d es σ τ h ones (of_ty X r) ::
      map (source_map self_pull d es σ τ h ones) (with_records Xs R)) =
    sub (at_ σ) X :: map (sub (at_ σ)) Xs).
  destruct r as [r|].
  - destruct (object_source_domain_at_record es σ τ h ones X r d record widthσ) as [f ->].
    cbn [flat_ins app]. now rewrite IH.
  - destruct record as [Y <-]. cbn [source_map flat_ins].
    now rewrite IH, !instantiate_weakened_telescope_term.
Qed.

Lemma operation_along_type d es Xs R Z σ τ h ones t :
  Forall2 (recorded es) Xs R ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  ty_of (hom_of (along self_pull d es (operation_atom Xs R Z) σ τ h ones t)) =
  maps (map (sub (at_ σ)) Xs) (sub (at_ τ) Z).
Proof.
  intros records widthσ widthτ. unfold along, operation_atom. cbn [sources atom_ty].
  set (ps := map (source_map self_pull d es σ τ h ones) (with_records Xs R)).
  set (Q := map (sub (at_ τ)) Xs).
  change (ty_of (hom_of (whisk ps None (map_cel Q (sub (at_ τ) Z) t))) =
    maps (map (sub (at_ σ)) Xs) (sub (at_ τ) Z)).
  assert (shape : flat_ins Q ps = map (sub (at_ σ)) Xs) by now apply operation_plug_domains.
  destruct (trivial ps None) eqn:active.
  - rewrite SimultaneousWhiskFormation.whisk_map_trivial by exact active.
    rewrite (SimultaneousWhiskFormation.flat_inputs_without_plugs Q ps active) in shape.
    now rewrite <- shape.
  - rewrite SimultaneousWhiskFormation.whisk_map_formula by exact active.
    change (maps (flat_ins Q ps) (sub (at_ τ) Z) = maps (map (sub (at_ σ)) Xs) (sub (at_ τ) Z)).
    now rewrite shape.
Qed.

Local Lemma weaken_recorded_source_list k d es Xs R :
  Forall2 (recorded es) Xs R ->
  Forall2 (recorded (entries (wk_sg k (Sg d es))))
    (map (ren (wk_in (total entry_size es) k)) Xs) R.
Proof.
  induction 1 as [|X r Xs R record _ IH]; [constructor|].
  cbn [map]. constructor; [|exact IH].
  rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
  unfold wk_in. rewrite ren_tm_as_sub.
  change (recorded (substitute_entries (shift_variables k) es)
    (sub (fun i => var (up_ren (total entry_size es) (Nat.add k) i)) X) r).
  rewrite <- (SourceSubstitution.sub_agree X _ _ (up_sub_ren_as_sub (total entry_size es) (Nat.add k))).
  now apply recorded_substituted_entries.
Qed.

Local Lemma with_records_map f Xs R :
  with_records (map f Xs) R = map (fun s => match s with
      | of_ty X r => of_ty (f X) r | of_value w r => of_value w r
      end) (with_records Xs R).
Proof. revert R. induction Xs as [|X Xs IH]; intros [|r R]; try reflexivity.
  unfold with_records in *. cbn [map combine]. now rewrite IH.
Qed.

Local Lemma operation_generic_target n m Z :
  sub (at_ (vs m n)) (ren (wk_in n (n + m)) Z) = wk m Z.
Proof.
  unfold wk_in. rewrite ren_tm_as_sub, wk_as_sub. apply sub_tm_comp.
  intro i. change (at_ (vs m n) (up_ren n (Nat.add (n+m)) i) = var (m+i)).
  destruct (Nat.lt_ge_cases i n) as [local|outside].
  - rewrite up_ren_below by exact local. now apply telescope_variable_lookup.
  - replace i with (n + (i-n)) at 1 by lia. rewrite shift_lookup.
    replace (n + (n+m + (i-n))) with (n+(m+i)) by lia.
    apply morphism_arguments_lookup_ambient, telescope_variables_length.
Qed.

Lemma operation_generic_type d es Xs R Z σ ones :
  Forall2 (recorded es) Xs R ->
  length σ = total entry_size es ->
  let K := total entry_size es + total mor_size es in
  gen_C self_pull d es (operation_atom Xs R Z) σ ones =
  maps (map (wk K) (map (sub (at_ σ)) Xs)) (wk (total mor_size es) Z).
Proof.
  intros records width K.
  set (n := total entry_size es). set (m := total mor_size es).
  set (P := wk_sg K (Sg d es)).
  assert (shape : wk_atom n K (operation_atom Xs R Z) =
    operation_atom (map (ren (wk_in n K)) Xs) R (ren (wk_in n K) Z)).
  { unfold wk_atom, operation_atom. cbn [atom_ty sources].
    change (Atom (maps (map (ren (wk_in n K)) Xs) (ren (wk_in n K) Z))
      (map (fun s => match s with
        | of_ty X r => of_ty (ren (wk_in n K) X) r
        | of_value w r => of_value
            (tr_value (nat -> nat) (fun f j => var (f j)) up_ren (wk_in n K) w) r
        end) (with_records Xs R)) =
      Atom (maps (map (ren (wk_in n K)) Xs) (ren (wk_in n K) Z))
      (with_records (map (ren (wk_in n K)) Xs) R)).
    rewrite with_records_map. f_equal.
    apply map_ext_in. intros [X r|w r] present; [reflexivity|].
    unfold with_records in present. apply in_map_iff in present as ([X q] & impossible & _). discriminate. }
  change (ty_of (hom_of (along self_pull d (entries P) (wk_atom n K (operation_atom Xs R Z))
      (map (wk K) σ) (vs m n) (vs 0 m) (map (wk K) ones) (var 0))) =
    maps (map (wk K) (map (sub (at_ σ)) Xs)) (wk m Z)).
  rewrite shape.
  assert (widthP : total entry_size (entries P) = n) by apply MorphismSourceWeakening.weakened_signature_size.
  rewrite operation_along_type.
  - rewrite operation_generic_target. f_equal. rewrite !map_map.
    apply map_ext. intro X. unfold wk_in.
    pose proof (subst_instantiated_source (shift_variables K) σ X) as image.
    rewrite width, MorphismTelescopeFormation.shift_arguments_as_weaken in image.
    change (sub (at_ (map (wk K) σ)) (ren (up_ren n (Nat.add K)) X) = wk K (sub (at_ σ) X)).
    rewrite ren_tm_as_sub, <- (SourceSubstitution.sub_agree X _ _ (up_sub_ren_as_sub n (Nat.add K))).
    rewrite wk_as_sub. symmetry. exact image.
  - now apply weaken_recorded_source_list.
  - rewrite length_map, widthP. exact width.
  - rewrite telescope_variables_length, widthP. reflexivity.
Qed.

Lemma operation_generic_instance d es Xs R Z σ ones h τ :
  Forall2 (recorded es) Xs R ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = total mor_size es ->
  (gen_C self_pull d es (operation_atom Xs R Z) σ ones)[^ h ++ τ] =
  maps (map (sub (at_ σ)) Xs) (sub (at_ τ) Z).
Proof.
  intros records σ_width τ_width h_width.
  rewrite operation_generic_type by assumption.
  cbn zeta. set (K := total entry_size es + total mor_size es).
  assert (width : length (h ++ τ) = K) by (rewrite length_app, h_width, τ_width; unfold K; lia).
  change (maps (sub_args (at_ (h ++ τ)) (map (wk K) (map (sub (at_ σ)) Xs)))
    (sub (at_ (h ++ τ)) (wk (total mor_size es) Z)) =
    maps (map (sub (at_ σ)) Xs) (sub (at_ τ) Z)).
  rewrite instantiate_weakened_telescope_arguments by exact width.
  now rewrite instantiate_shifted_structure_source.
Qed.

Lemma operation_generic_motive Σ Γ d es Xs R Z σ ones :
  definitions_ok Σ -> Forall2 (recorded es) Xs R ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) Z star) ->
  length σ = total entry_size es ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (map (sub (at_ σ)) Xs) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_ty (morphism_frame (Sg d es) σ ++ Γ)
    (gen_C self_pull d es (operation_atom Xs R Z) σ ones)) /\
  displayed_natural (Sg d es) (gen_C self_pull d es (operation_atom Xs R Z) σ ones) no_families.
Proof.
  intros checked records target typed width inputs frame.
  rewrite operation_generic_type by assumption.
  exact (morphism_frame_map_motive Σ Γ d es σ _ Z checked frame inputs typed target).
Qed.

Theorem recorded_operation_component_formation Σ Γ d es Xs R Z σ τ h x y :
  definitions_ok Σ -> Forall2 (recorded es) Xs R ->
  cov (dummies (total mor_size es) ++ es) [] None (wk (total mor_size es) Z) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) Z star) ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ)
    (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame (Sg d es) σ)) ->
  let Xσ := map (sub (at_ σ)) Xs in let Xτ := map (sub (at_ τ)) Xs in
  let ones := one_mor d es σ in let a := operation_atom Xs R Z in
  derivable Σ (j_ty Γ (maps Xσ (sub (at_ σ) Z))) -> derivable Σ (j_tm Γ x (maps Xσ (sub (at_ σ) Z))) ->
  derivable Σ (j_ty Γ (maps Xτ (sub (at_ τ) Z))) -> derivable Σ (j_tm Γ y (maps Xτ (sub (at_ τ) Z))) ->
  typed_input_plugs Σ Γ Xσ (map (source_map self_pull d es σ σ ones ones) (sources a)) ->
  typed_input_plugs Σ Γ Xτ (map (source_map self_pull d es σ τ h ones) (sources a)) ->
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h ones x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (comp_at self_pull d es a σ σ ones ones x x)).
Proof.
  intros checked records guard typed contract frame source target args Xσ Xτ ones a x_ty x_typed y_ty y_typed one_plugs plugs.
  assert (widthσ : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (widthτ : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (widthh : length h = total mor_size es).
  { pose proof (arguments_length _ _ _ _ args) as width.
    rewrite length_app, widthτ, morphism_frame_width in width.
    change (length h + total entry_size es = total entry_size es + total mor_size es) in width. lia. }
  assert (widthones : length ones = total mor_size es) by apply one_mor_length.
  pose proof (Logic.proj2 (Logic.proj2 (Logic.proj1 (maps_formation_iff Σ Γ Xσ (sub (at_ σ) Z)) x_ty))) as inputs.
  destruct (operation_generic_motive Σ Γ d es Xs R Z σ ones checked records guard typed widthσ inputs frame)
    as [motive natural]. fold a in motive, natural.
  assert (eq_actual : (gen_C self_pull d es a σ ones)[^ h ++ τ] = maps Xσ (sub (at_ τ) Z))
    by now apply operation_generic_instance.
  assert (eq_point : (gen_C self_pull d es a σ ones)[^ morphism_point (Sg d es) σ] = maps Xσ (sub (at_ σ) Z)).
  { unfold morphism_point. now apply operation_generic_instance. }
  assert (R_actual : ty_of (hom_of (along self_pull d es a σ τ h ones y)) = maps Xσ (sub (at_ τ) Z))
    by now apply operation_along_type.
  assert (R_point : ty_of (hom_of (along self_pull d es a σ σ ones ones x)) = maps Xσ (sub (at_ σ) Z))
    by now apply operation_along_type.
  destruct (ordinary_operation_along_formation Σ Γ self_pull d es Xs Z (sources a)
    σ σ ones ones x x_ty x_typed one_plugs) as [_ left].
  destruct (ordinary_operation_along_formation Σ Γ self_pull d es Xs Z (sources a)
    σ τ h ones y y_ty y_typed plugs) as [_ right].
  change (Atom (maps Xs Z) (sources a)) with a in left, right.
  assert (point : derivable Σ (j_tm Γ (point_of self_pull d es a σ ones x)
    ((gen_C self_pull d es a σ ones)[^ morphism_point (Sg d es) σ]))).
  { unfold point_of. now rewrite eq_point, <- R_point. }
  destruct (ordinary_field_component_and_identity Σ Γ d es a σ τ h ones x y
    checked contract motive natural point args) as [formed beta]; try assumption.
  - now rewrite R_actual.
  - split; [exact formed|]. unfold comp_at. rewrite R_point. rewrite eq_point in beta. exact beta.
Qed.
