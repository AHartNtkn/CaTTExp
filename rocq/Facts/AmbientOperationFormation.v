(* Ordinary multimap operations with ambient-recorded inputs. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations LiftCarrierFormation
  LiftRenaming OrdinaryMorphismFormation PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingSound RenamingSyntax
  ResidualFormation RuleWidths SignatureContextSubstitution SignaturePrefixes
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming TypingScope.
Import ListNotations.

Section AmbientInputs.
Context (d : dir) (es : list entry).
Local Abbreviation n := (total entry_size es).
Local Abbreviation m := (total mor_size es).
Local Abbreviation P := (Sg d es).

Definition ambient_operation_atom (Xs : list tm) (i : nat) : atom :=
  Atom (maps (map (wk n) Xs) (var i)) (map (fun X => of_ty (wk n X) None) Xs).

Local Lemma sub_type_map f Xs Z :
  sub_ty f (maps Xs Z) = maps (map (sub f) Xs) (sub f Z).
Proof. reflexivity. Qed.

Local Lemma at_vs_active o k j :
  j < k -> at_ (vs o k) j = var (o + j).
Proof.
  intro bound. unfold at_, vs.
  rewrite (@nth_indep _ _ _ _ (var (nth j (seq o k) 0))) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth.
Qed.

Local Lemma ambient_map_inputs k Xs σ :
  length σ = k -> map (sub (at_ σ)) (map (wk k) Xs) = Xs.
Proof.
  intros width. rewrite map_map.
  induction Xs as [|X Xs IH]; [reflexivity|].
  cbn [map]. rewrite IH, substitute_weakened_morphism_term. f_equal.
  apply sub_tm_identity. intro i. now apply morphism_arguments_lookup_ambient.
Qed.

Local Lemma omitted_inputs_no_whisk Xs t :
  whisk (map (fun _ : tm => @None (list tm * tm)) Xs) None t = t.
Proof.
  assert (simple : trivial (map (fun _ : tm => @None (list tm * tm)) Xs) None = true).
  { induction Xs as [|X Xs IH]; [reflexivity|]. exact IH. }
  unfold whisk.
  change (whisk_ (S (S (dim (hom_of t)))) (map (fun _ : tm => @None (list tm * tm)) Xs) None t = t).
  cbn [whisk_]. now rewrite simple.
Qed.

Local Lemma ambient_along Xs i σ τ h ones y :
  length τ = n ->
  along self_pull d es (ambient_operation_atom Xs i) σ τ h ones y =
  map_cel Xs (at_ τ i) y.
Proof.
  intro width. unfold along, ambient_operation_atom. cbn [atom_ty sources].
  rewrite sub_type_map, (ambient_map_inputs n Xs τ width), map_map.
  change (whisk (map (fun _ : tm => None) Xs) None (map_cel Xs (at_ τ i) y) =
    map_cel Xs (at_ τ i) y).
  apply omitted_inputs_no_whisk.
Qed.

Local Lemma shifted_ambient_source X :
  ren (wk_in n (n + m)) (wk n X) = wk (n + (n + m)) X.
Proof.
  unfold wk_in. rewrite ren_tm_wk. unfold wk. apply ren_ren. intros j. lia.
Qed.

Lemma ambient_operation_generic_type Xs i σ ones :
  i < n ->
  gen_C self_pull d es (ambient_operation_atom Xs i) σ ones =
  maps (map (wk (n + m)) Xs) (var (m + i)).
Proof.
  intros index. unfold gen_C, along, ambient_operation_atom, wk_atom, atom_ty, sources.
  rewrite !map_map. cbn [source_map].
  change (ty_of (hom_of (whisk (map (fun _ : tm => @None (list tm * tm)) Xs) None
    (Cel (view (sub_ty (at_ (vs m n))
      (ren_ty (wk_in n (n+m)) (maps (map (wk n) Xs) (var i))))) (var 0)))) =
    maps (map (wk (n+m)) Xs) (var (m+i))).
  rewrite omitted_inputs_no_whisk.
  cbn [hom_of].
  change (ty_of (view (sub_ty (at_ (vs m n))
    (maps (map (ren (wk_in n (n+m))) (map (wk n) Xs))
      (var (wk_in n (n+m) i))))) = maps (map (wk (n+m)) Xs) (var (m+i))).
  rewrite sub_type_map.
  change (maps (map (sub (at_ (vs m n))) (map (ren (wk_in n (n + m))) (map (wk n) Xs)))
    (at_ (vs m n) (wk_in n (n + m) i)) = maps (map (wk (n+m)) Xs) (var (m+i))).
  unfold wk_in at 2. rewrite up_ren_below by exact index.
  rewrite at_vs_active by exact index. f_equal.
  rewrite !map_map. apply map_ext. intro X.
  rewrite shifted_ambient_source, substitute_weakened_morphism_term.
  rewrite wk_as_sub. apply SourceSubstitution.sub_agree. intro j.
  replace (n + (n+m) + j) with (n + ((n+m) + j)) by lia.
  apply morphism_arguments_lookup_ambient. unfold vs. now rewrite length_map, length_seq.
Qed.
End AmbientInputs.

Local Lemma signature_carrier_binding es i :
  carrier_at es i -> nth_error (sg_ctx es) i = Some star.
Proof.
  intros [later earlier].
  induction later as [|e later IH]; [reflexivity|].
  cbn [app sg_ctx total]. rewrite nth_error_app2, length_map, length_rev, length_seq.
  - now replace (entry_size e + total entry_size later - entry_size e) with (total entry_size later) by lia.
  - rewrite length_map, length_rev, length_seq. lia.
Qed.

Local Lemma frame_carrier_binding d es σ i :
  carrier_at es i ->
  nth_error (morphism_frame (Sg d es) σ) (total mor_size es + i) = Some star.
Proof.
  intros binding. unfold morphism_frame. cbv zeta.
  set (H := mor_ctx _ _ _ _).
  assert (width : length H = total mor_size es).
  { unfold H. rewrite mor_ctx_length. unfold sg_mor, wk_sg. apply total_tr, mor_size_tr. }
  rewrite nth_error_app2 by lia. rewrite width.
  replace (total mor_size es + i - total mor_size es) with i by lia.
  now apply signature_carrier_binding.
Qed.

Local Lemma carrier_is_place es i :
  carrier_at es i -> is_place es i.
Proof.
  intros binding. apply SourceMap.is_carrier_iff in binding.
  unfold is_carrier, is_place, comp_index in *.
  destruct (locate es i) as [[[[later e] earlier] j]|]; [|discriminate].
  destruct e; discriminate.
Qed.

Local Lemma carrier_after_dummies k es i :
  carrier_at es i -> carrier_at (dummies k ++ es) (k + i).
Proof.
  intros [later earlier].
  pose proof (carrier_at_prefix (dummies k ++ later) earlier) as binding.
  rewrite total_entry_size_app, morphism_dummies_width, <- app_assoc in binding.
  exact binding.
Qed.

Lemma ambient_operation_motive Σ Γ d es σ ones Xs i :
  definitions_ok Σ ->
  carrier_at es i ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs ->
  derivable Σ (j_ty (morphism_frame (Sg d es) σ ++ Γ)
    (gen_C self_pull d es (ambient_operation_atom es Xs i) σ ones)) /\
  displayed_natural (Sg d es)
    (gen_C self_pull d es (ambient_operation_atom es Xs i) σ ones) no_families.
Proof.
  intros checked binding formed sources_typed.
  assert (index : i < total entry_size es).
  { rewrite <- sg_ctx_length. apply nth_error_Some. now rewrite (signature_carrier_binding es i binding). }
  rewrite ambient_operation_generic_type by exact index.
  split.
  - apply maps_formation_iff. split; [exact formed|]. split.
    + eapply variable_derivable with (A := star); [exact formed|].
      rewrite nth_error_app1.
      * now apply frame_carrier_binding.
      * rewrite morphism_frame_width.
        change (total mor_size es + i < total entry_size es + total mor_size es). lia.
    + apply Forall_map. eapply Forall_impl; [|exact sources_typed].
      intros X typed.
      pose proof (weaken_typed_term_aligned Σ Γ _ X star checked formed typed) as image.
      rewrite morphism_frame_width in image. exact image.
  - apply displayed_maps; [exact I| |].
    + cbn [base_type fst sg_mor entries].
      rewrite total_entry_size_app, morphism_dummies_width, (Nat.add_comm (total mor_size es)).
      apply Forall_map, Forall_forall. intros X _. now exists X.
    + apply cov_carrier, carrier_is_place.
      exact (carrier_after_dummies (total mor_size es) es i binding).
Qed.

Local Lemma at_right h τ j :
  at_ (h ++ τ) (length h + j) = at_ τ j.
Proof.
  unfold at_. rewrite app_nth2 by lia.
  rewrite length_app.
  replace (length h + j - length h) with j by lia.
  now replace (length h + j - (length h + length τ)) with (j - length τ) by lia.
Qed.

Local Lemma ambient_generic_instance d es Xs i σ ones h τ :
  i < total entry_size es ->
  length h = total mor_size es -> length τ = total entry_size es ->
  (gen_C self_pull d es (ambient_operation_atom es Xs i) σ ones)[^ h ++ τ] =
  maps Xs (at_ τ i).
Proof.
  intros index width_h width_τ.
  rewrite ambient_operation_generic_type by exact index.
  rewrite sub_type_map, map_map.
  change (maps (map (fun X => sub (at_ (h ++ τ)) (wk (total entry_size es + total mor_size es) X)) Xs)
    (at_ (h ++ τ) (total mor_size es + i)) = maps Xs (at_ τ i)).
  replace (total mor_size es + i) with (length h + i) by lia. rewrite at_right. f_equal.
  induction Xs as [|X Xs IH]; [reflexivity|].
  cbn [map]. rewrite IH, substitute_weakened_morphism_term. f_equal.
  apply sub_tm_identity. intro j. apply morphism_arguments_lookup_ambient.
  rewrite length_app, width_h, width_τ. lia.
Qed.

Theorem ambient_operation_component_formation Σ Γ d es Xs i σ τ h x y :
  definitions_ok Σ ->
  carrier_at es i ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ)
    (morphism_frame (Sg d es) σ) (morphism_point (Sg d es) σ) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame (Sg d es) σ)) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) Xs ->
  derivable Σ (j_tm Γ x (maps Xs (at_ σ i))) ->
  derivable Σ (j_tm Γ y (maps Xs (at_ τ i))) ->
  let a := ambient_operation_atom es Xs i in
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h (one_mor d es σ) x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ (one_mor d es σ) x)
    (comp_at self_pull d es a σ σ (one_mor d es σ) (one_mor d es σ) x x)).
Proof.
  intros checked carrier_bound contract frame source target args sources left right a.
  assert (index : i < total entry_size es) by now apply carrier_at_inside.
  assert (width_σ : length σ = total entry_size es).
  { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (width_τ : length τ = total entry_size es).
  { rewrite <- sg_ctx_length. now apply (arguments_length Σ Γ). }
  assert (width_h : length h = total mor_size es).
  { pose proof (arguments_length _ _ _ _ args) as width.
    rewrite length_app, width_τ, morphism_frame_width in width.
    change (length h + total entry_size es = total entry_size es + total mor_size es) in width. lia. }
  set (ones := one_mor d es σ).
  assert (width_ones : length ones = total mor_size es) by apply one_mor_length.
  destruct (ambient_operation_motive Σ Γ d es σ ones Xs i checked carrier_bound frame sources)
    as [motive natural]. fold a in motive, natural.
  assert (compute_actual : (gen_C self_pull d es a σ ones)[^ h ++ τ] = maps Xs (at_ τ i))
    by now apply ambient_generic_instance.
  assert (compute_point :
    (gen_C self_pull d es a σ ones)[^ morphism_point (Sg d es) σ] = maps Xs (at_ σ i)).
  { unfold morphism_point. now apply ambient_generic_instance. }
  assert (point_typed : derivable Σ (j_tm Γ (point_of self_pull d es a σ ones x)
    ((gen_C self_pull d es a σ ones)[^ morphism_point (Sg d es) σ]))).
  { unfold point_of. rewrite compute_point. unfold a.
    now rewrite ambient_along by exact width_σ. }
  assert (right_along : along self_pull d es a σ τ h ones y = map_cel Xs (at_ τ i) y).
  { unfold a. now apply ambient_along. }
  destruct (ordinary_operation_component_and_identity Σ Γ d es a σ τ h ones x y Xs (at_ τ i)
    checked contract motive natural point_typed args) as [formed beta].
  - now rewrite right_along.
  - now rewrite right_along.
  - now rewrite right_along.
  - split; [exact formed|].
    assert (identity_along : along self_pull d es a σ σ ones ones x = map_cel Xs (at_ σ i) x).
    { unfold a. now apply ambient_along. }
    unfold comp_at. unfold point_of in beta. rewrite compute_point, identity_along in beta.
    now rewrite identity_along.
Qed.

Local Lemma ambient_op_actual_atom Xs :
  let e := field (maps (map (wk 1) Xs) (var 0)) (repeat None (length Xs)) in
  Atom (part_ty [carrier] e 0) (part_sources [carrier] e 0) = ambient_operation_atom [carrier] Xs 0.
Proof.
  cbn zeta. unfold ambient_operation_atom. cbn [part_ty part_sources view inputs].
  f_equal. change (with_records (map (wk 1) Xs) (repeat None (length Xs)) =
    map (fun X => of_ty (wk 1 X) None) Xs).
  unfold with_records. induction Xs as [|X Xs IH]; [reflexivity|].
  cbn [map combine length repeat]. now rewrite IH.
Qed.

Theorem ambient_operation_after_carrier Σ Γ d Xs X Y h x y :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ h (maps [X] Y)) ->
  Forall (fun U => derivable Σ (j_tm Γ U star)) Xs ->
  derivable Σ (j_tm Γ x (maps Xs X)) ->
  derivable Σ (j_tm Γ y (maps Xs Y)) ->
  let es := [field (maps (map (wk 1) Xs) (var 0)) (repeat None (length Xs)); carrier] in
  derivable Σ (j_ty Γ (mor_ty d es 1 [x;X] [y;Y] [h] (one_mor d es [x;X]))) /\
  derivable Σ (j_tm Γ (hd (var 0) (one_mor d es [x;X]))
    (mor_ty d es 1 [x;X] [x;X] [id_ob X] (one_mor d es [x;X]))).
Proof.
  intros checked source target component inputs left right es.
  assert (frame := single_carrier_morphism_frame_formed Σ Γ d X checked source).
  assert (contract := single_carrier_ordinary_contraction Σ Γ d X checked source).
  assert (args := single_carrier_morphism_arguments Σ Γ d X Y h target component).
  assert (source_structure : derivable Σ (j_args Γ [X] (sg_ctx [carrier]))).
  { apply arguments_ext_iff. split; [|exact source].
    apply arguments_empty_iff. exact (term_context Σ Γ X star source). }
  assert (target_structure : derivable Σ (j_args Γ [Y] (sg_ctx [carrier]))).
  { apply arguments_ext_iff. split; [|exact target].
    apply arguments_empty_iff. exact (term_context Σ Γ Y star target). }
  destruct (ambient_operation_component_formation Σ Γ d [carrier] Xs 0 [X] [Y] [h] x y
    checked (carrier_at_prefix [] []) contract frame source_structure target_structure args inputs left right)
    as [formed identity].
  unfold es. cbn [mor_ty total mor_size Nat.leb Nat.sub skipn one_mor entry_size seq fold_left hd].
  cbn [comp_ty one_comp cut entry_size skipn nth].
  rewrite !ambient_op_actual_atom. split; assumption.
Qed.

Theorem ambient_operation_lift_rule_formation Σ Γ Xs s A ps :
  definitions_ok Σ ->
  let es := [field (maps (map (wk 1) Xs) (var 0)) (repeat None (length Xs)); carrier] in
  let P := Sg First es in
  rule_tm Σ Γ (lft P s 1) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked es P row premises.
  destruct (lift_rule_inputs Σ Γ P s 1 A ps row premises)
    as (_ & -> & signature & target).
  pose proof (generated_structure_typed Σ Γ First es signature) as source.
  change (derivable Σ (j_args Γ [gen P 1; gen P 0]
    [maps (map (wk 1) Xs) (var 0); star])) in source.
  change (derivable Σ (j_args Γ s [maps (map (wk 1) Xs) (var 0); star])) in target.
  assert (width : length s = 2) by exact (arguments_length _ _ _ _ target).
  destruct s as [|y [|Y [|t ts]]]; cbn [length] in width; try lia.
  apply arguments_ext_iff in target as [target_structure right].
  apply arguments_ext_iff in source as [source_structure left].
  change (derivable Σ (j_tm Γ y (maps (map (sub (at_ [Y])) (map (wk 1) Xs)) Y))) in right.
  change (derivable Σ (j_tm Γ (gen P 1)
    (maps (map (sub (at_ [gen P 0])) (map (wk 1) Xs)) (gen P 0)))) in left.
  rewrite (ambient_map_inputs 1 Xs [Y] eq_refl) in right.
  rewrite (ambient_map_inputs 1 Xs [gen P 0] eq_refl) in left.
  pose proof (typed_argument_at Σ Γ _ _ 0 star source_structure eq_refl) as X_typed.
  pose proof (typed_argument_at Σ Γ _ _ 0 star target_structure eq_refl) as Y_typed.
  change (derivable Σ (j_tm Γ (gen P 0) star)) in X_typed.
  change (derivable Σ (j_tm Γ Y star)) in Y_typed.
  assert (inputs : Forall (fun X => derivable Σ (j_tm Γ X star)) Xs).
  { assert (declared : derivable Σ (j_ty (star :: Γ) (maps (map (wk 1) Xs) (var 0)))).
    { pose proof (Logic.proj1 (signature_over_iff Σ Γ First es) signature) as display.
      apply TypedRenaming.context_head. exact (Forall_inv (Forall_inv_tail display)). }
    pose proof (substitute_relative_type Σ Γ [star] [Y] _ checked target_structure declared) as formed.
    change (derivable Σ (j_ty Γ (maps (map (sub (at_ [Y])) (map (wk 1) Xs)) Y))) in formed.
    rewrite (ambient_map_inputs 1 Xs [Y] eq_refl) in formed.
    apply maps_formation_iff in formed as (_ & _ & typed). exact typed. }
  assert (carrier_lift : derivable Σ (j_tm Γ (lft P [y;Y] 0) (maps [gen P 0] Y))).
  { eapply derive with (ps := ps); [apply r_tm|exact premises].
    rewrite LiftRenaming.lift_row in row |- *.
    change (Some (j_side (s_signature P) :: sg_ok Γ P ++
      [j_args Γ [y;Y] (sg_ctx es)], lift_result_type P [y;Y] 1) =
      Some (ps, lift_result_type P [y;Y] 1)) in row.
    injection row as <-.
    reflexivity. }
  exact (Logic.proj1 (ambient_operation_after_carrier Σ Γ First Xs (gen P 0) Y (lft P [y;Y] 0)
    (gen P 1) y checked X_typed Y_typed carrier_lift inputs left right)).
Qed.
