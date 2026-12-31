(* The four El components in the variable-width morphism prefix. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CarrierSourceFormation ConeSubstitution ElMorphismFormation
  IdentityComponentScope MorphismContextSubstitution MorphismPrefixFormation MorphismTelescopeFormation
  PlacesAmbientFrame RuleWidths SelfPullReverseComposite SignaturePlacedContextSubstitution SourceSubstitution
  SubstitutionJudgment.
Import ListNotations.

(* The four identity components of El in an arbitrary placed structure. *)

Theorem el_identity_components_typed Σ Γ m d v s es σ h ones {bz} :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  let '(X, E, p) := el_at es σ in
  nth (match es with proj _ :: _ => 1 | _ => 0 end) h (var 0) = id_ob X ->
  let h0 := id_ob E :: h in
  let h1 := swap_one E X p :: h0 in
  let h2 := fst (self_pull E X p) :: h1 in
  derivable Σ (j_tm Γ (one_comp d es (el v s) 0 σ ones) (comp_ty d es (el v s) 0 σ σ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 1 σ ones) (comp_ty d es (el v s) 1 σ σ h0 ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 2 σ ones) (comp_ty d es (el v s) 2 σ σ h1 ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 3 σ ones) (comp_ty d es (el v s) 3 σ σ h2 ones)).
Proof.
  intros registry placed structure.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed structure) as typed.
  pose proof (el_identity_first_components_typed Σ Γ m d v s es σ h ones placed structure) as first.
  pose proof (el_identity_comparisons_from_self_pull_right_unit Σ Γ m d v s es σ h ones
    registry placed structure) as second.
  destruct (el_at es σ) as [[X E] p] eqn:parameters. cbv zeta.
  intro base_identity. destruct typed as (base & total & projection).
  destruct (first base_identity) as (component0 & component1).
  pose proof (self_pull_right_unit_typed Σ Γ E X p registry total base projection) as right.
  destruct (second base_identity right) as (component2 & component3).
  exact (conj component0 (conj component1 (conj component2 component3))).
Qed.

(* The four El components in the variable-width morphism prefix. *)

Local Lemma el_component_ignores_identity d v s es σ τ h j ones ones' :
  comp_ty d es (el v s) j σ τ h ones = comp_ty d es (el v s) j σ τ h ones'.
Proof. reflexivity. Qed.

Local Lemma carrier_type_at_prefix d later earlier σ τ h ones :
  mor_ty d (later ++ carrier :: earlier) (total mor_size earlier) σ τ h ones =
  maps [nth (total entry_size later) σ (var 0)] (nth (total entry_size later) τ (var 0)).
Proof.
  pose proof (CarrierSourceFormation.weakened_carrier_type 0 d later earlier σ τ h ones) as image.
  now rewrite StructureSourceSubstitution.wk_sg_zero in image.
Qed.

Local Lemma canonical_identity_at_carrier d later earlier σ :
  nth (total mor_size later) (one_mor d (later ++ carrier :: earlier) σ) (var 0) =
  id_ob (nth (total entry_size later) σ (var 0)).
Proof.
  replace (total mor_size later) with (total mor_size later + 0) at 1 by lia.
  rewrite <- nth_skipn, signature_identity_suffix.
  cbn [one_mor mor_size seq fold_left one_comp nth].
  now rewrite nth_skipn, Nat.add_0_r.
Qed.

Local Lemma inherited_el_identity m v s es σ {bz} d :
  all_entries m [] [] bz (el v s :: es) ->
  nth (match es with proj _ :: _ => 1 | _ => 0 end)
    (one_mor d es (skipn (entry_size (el v s)) σ)) (var 0) =
  id_ob (fst (fst (el_at es σ))).
Proof.
  intro placed. destruct (top_el_carrier m v s es placed) as [[tail ->]|[B [tail ->]]].
  - pose proof (canonical_identity_at_carrier d [] tail (skipn fib_size σ)) as image.
    cbn [app total] in image.
    change (nth 0 (one_mor d (carrier :: tail) (skipn fib_size σ)) (var 0) =
      id_ob (nth (fib_size + 0) σ (var 0))).
    now rewrite <- nth_skipn.
  - pose proof (canonical_identity_at_carrier d [proj B] tail (skipn fib_size σ)) as image.
    cbn [app total mor_size entry_size] in image. rewrite Nat.add_0_r, nth_skipn in image.
    change (nth 1 (one_mor d (proj B :: carrier :: tail) (skipn fib_size σ)) (var 0) =
      id_ob (nth (fib_size + 1) σ (var 0))).
    exact image.
Qed.

Local Lemma inherited_el_map_at_prefix Σ Γ m bz d v s es σ τ h j :
  all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  length σ = total entry_size (el v s :: es) -> length τ = total entry_size (el v s :: es) ->
  j <= mor_size (el v s) ->
  derivable Σ (j_args Γ h (morphism_prefix (Sg d (el v s :: es)) σ τ (one_mor d (el v s :: es) σ)
    (total mor_size es + j))) ->
  derivable Σ (j_tm Γ (nth ((match es with proj _ :: _ => 1 | _ => 0 end) + j) h (var 0))
    (maps [fst (fst (el_at es σ))] (fst (fst (el_at es τ))))).
Proof.
  intros placed scope display widthσ widthτ bound args.
  destruct (top_el_carrier m v s es placed) as [[tail ->]|[B [tail ->]]].
  all: set (e := el v s) in *.
  - change (derivable Σ (j_tm Γ (nth j h (var 0))
      (maps [nth (total entry_size [e]) σ (var 0)] (nth (total entry_size [e]) τ (var 0))))).
    assert (earlier : total mor_size tail < total mor_size (carrier :: tail) + j) by (cbn [total mor_size]; lia).
    assert (upto : total mor_size (carrier :: tail) + j <= total mor_size (e :: carrier :: tail))
      by (cbn [total]; lia).
    pose proof (typed_morphism_prefix_at Σ Γ m bz d (e :: carrier :: tail) σ τ _ h
      _ _ placed scope display widthσ widthτ (one_mor_length _ _ _) earlier upto args) as selected.
    change (mor_ty d (e :: carrier :: tail) (total mor_size tail) σ τ
      (skipn ((total mor_size (carrier :: tail) + j) - total mor_size tail) h)
      (one_mor d (e :: carrier :: tail) σ))
      with (mor_ty d ([e] ++ carrier :: tail) (total mor_size tail) σ τ
      (skipn ((total mor_size (carrier :: tail) + j) - total mor_size tail) h)
      (one_mor d (e :: carrier :: tail) σ)) in selected.
    rewrite carrier_type_at_prefix in selected.
    replace (total mor_size (carrier :: tail) + j - S (total mor_size tail)) with j in selected
      by (cbn [total mor_size]; lia).
    exact selected.
  - change (derivable Σ (j_tm Γ (nth (1 + j) h (var 0))
      (maps [nth (total entry_size [e; proj B]) σ (var 0)] (nth (total entry_size [e; proj B]) τ (var 0))))).
    assert (earlier : total mor_size tail < total mor_size (proj B :: carrier :: tail) + j)
      by (cbn [total mor_size]; lia).
    assert (upto : total mor_size (proj B :: carrier :: tail) + j <= total mor_size (e :: proj B :: carrier :: tail))
      by (cbn [total]; lia).
    pose proof (typed_morphism_prefix_at Σ Γ m bz d (e :: proj B :: carrier :: tail) σ τ _ h
      _ _ placed scope display widthσ widthτ (one_mor_length _ _ _) earlier upto args) as selected.
    replace (e :: proj B :: carrier :: tail) with ([e; proj B] ++ carrier :: tail) in selected by reflexivity.
    rewrite carrier_type_at_prefix in selected.
    replace (total mor_size (proj B :: carrier :: tail) + j - S (total mor_size tail)) with (1 + j) in selected
      by (cbn [total mor_size]; lia).
    exact selected.
Qed.

Lemma el_component_from_morphism_prefix Σ Γ m bz d v s es σ τ h j :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (el v s :: es))) ->
  j < mor_size (el v s) ->
  let ones := one_mor d (el v s :: es) σ in
  derivable Σ (j_args Γ h (morphism_prefix (Sg d (el v s :: es)) σ τ ones (total mor_size es + j))) ->
  derivable Σ (j_ty Γ (comp_ty d es (el v s) j σ τ h (skipn (mor_size (el v s) - j) ones))).
Proof.
  intros registry placed scope display source target bound ones prefix.
  pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ target) as widthτ. rewrite sg_ctx_length in widthτ.
  eapply el_component_type_formed; [exact registry|exact placed|exact source|exact target|exact bound| |].
  - pose proof (inherited_el_map_at_prefix Σ Γ m bz d v s es σ τ h j placed scope display widthσ widthτ
      (Nat.lt_le_incl _ _ bound) prefix) as inherited.
    destruct (el_at es σ) as [[X E] p], (el_at es τ) as [[X' E'] p']; cbn [fst] in inherited.
    intros _. exact inherited.
  - intros i earlier.
    pose proof (typed_earlier_entry_component Σ Γ m bz d es (el v s) σ τ h j i placed scope display
      widthσ widthτ earlier (Nat.lt_le_incl _ _ bound) prefix) as typed.
    now rewrite (el_component_ignores_identity d v s es σ τ (skipn (j-i) h) i
      (entry_identity_prefix d es (el v s) σ i) (skipn (mor_size (el v s) - j) ones)) in typed.
Qed.

Lemma numbered_el_component_formed Σ Γ m bz d v s es σ τ j :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (el v s :: es))) ->
  j < mor_size (el v s) ->
  let P := Sg d (el v s :: es) in
  let ones := one_mor d (el v s :: es) σ in
  let i := total mor_size es + j in
  let T := morphism_prefix P σ τ ones i in
  derivable Σ (j_ctx (T ++ Γ)) ->
  derivable Σ (j_ty (T ++ Γ) (numbered_morphism_type P σ τ ones i)).
Proof.
  intros checked placed scope display source target bound P ones i T formed.
  pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ target) as widthτ. rewrite sg_ctx_length in widthτ.
  assert (inside : i <= total mor_size (el v s :: es)) by (unfold i; cbn [total]; lia).
  set (W := wk_sg i P).
  set (earlier := entries (wk_sg i (Sg d es))).
  assert (weak_entries : entries W = el v s :: earlier) by reflexivity.
  assert (weak_width : total mor_size earlier = total mor_size es)
    by exact (RuleWidths.wk_signature_mor_length i (Sg d es)).
  assert (widthT : length T = i) by apply morphism_prefix_length.
  pose proof (generic_morphism_prefix_arguments Σ Γ m bz d (el v s :: es) σ τ i checked
    placed scope display widthσ widthτ inside formed) as generic.
  cbv zeta in generic. fold P W T in generic.
  destruct (morphism_signature_weakening (length Γ) i d (el v s :: es) m placed scope display)
    as (placedW & scopeW & displayW).
  fold P W in placedW, scopeW, displayW.
  rewrite <- widthT, <- length_app in scopeW, displayW.
  assert (shape : sg_ctx (entries W) = sub_ctx (shift_variables i) (sg_ctx (el v s :: es))).
  {
    unfold W, P. rewrite ConeSubstitution.wk_sg_as_sub.
    exact (placed_signature_context_action (shift_variables i) d m [] [] bz _ placed [] _ eq_refl).
  }
  assert (sourceW : derivable Σ (j_args (T ++ Γ) (map (wk i) σ) (sg_ctx (entries W)))).
  { rewrite shape. pose proof (weaken_relative_arguments Σ Γ T σ _ checked formed source) as image.
    now rewrite widthT in image. }
  assert (targetW : derivable Σ (j_args (T ++ Γ) (map (wk i) τ) (sg_ctx (entries W)))).
  { rewrite shape. pose proof (weaken_relative_arguments Σ Γ T τ _ checked formed target) as image.
    now rewrite widthT in image. }
  rewrite weak_entries in placedW, displayW, sourceW, targetW.
  replace W with (Sg d (el v s :: earlier)) in scopeW, generic by reflexivity.
  assert (count : total mor_size earlier + j = i) by (unfold i; now rewrite weak_width).
  pose proof (el_component_from_morphism_prefix Σ (T ++ Γ) m _ d v s earlier
    (map (wk i) σ) (map (wk i) τ) (vs 0 i) j checked placedW scopeW displayW sourceW targetW bound)
    as component.
  rewrite count in component.
  specialize (component generic).
  change (derivable Σ (j_ty (T ++ Γ)
    (mor_ty d (el v s :: earlier) i (map (wk i) σ) (map (wk i) τ) (vs 0 i) (map (wk i) ones)))).
  rewrite <- count at 1. rewrite mor_type_at_entry_component.
  pose proof (weakened_morphism_identity_at_placement (length Γ) d (el v s :: es) i σ
    (m := m) (bz := bz) placed scope display widthσ) as weak_identity.
  fold P W ones in weak_identity. rewrite weak_entries in weak_identity.
  now rewrite <- weak_identity.
Qed.

Theorem el_entry_morphism_formation Σ Γ m bz d v s es σ τ :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (el v s :: es))) ->
  let source := skipn (entry_size (el v s)) σ in
  let target := skipn (entry_size (el v s)) τ in
  let P := Sg d es in let small_ones := one_mor d es source in
  derivable Σ (j_ctx (mor_ctx P source target small_ones ++ Γ)) ->
  derivable Σ (j_args Γ small_ones (mor_ctx P source source small_ones)) ->
  let P' := Sg d (el v s :: es) in
  let ones := one_mor d (el v s :: es) σ in
  derivable Σ (j_ctx (mor_ctx P' σ τ ones ++ Γ)) /\
  derivable Σ (j_args Γ ones (mor_ctx P' σ σ ones)).
Proof.
  intros checked placed scope display source target u t P small_ones formed identity P' ones.
  apply (morphism_entry_prefix_formation Σ Γ m bz d es (el v s) σ τ)
    ; [exact placed|exact scope|exact display|exact source|exact formed|exact identity| |].
  - intros j bound prefix.
    exact (numbered_el_component_formed Σ Γ m bz d v s es σ τ j checked placed scope display source target bound prefix).
  - intros j bound prefix _.
    pose proof (inherited_el_identity m v s es σ d placed) as inherited.
    fold u small_ones in inherited.
    pose proof (el_identity_components_typed Σ Γ m d v s es σ small_ones [] checked placed source)
      as typed.
    destruct (el_at es σ) as [[X E] p] eqn:values.
    cbn [fst] in inherited.
    destruct (typed inherited) as (first & second & third & fourth).
    cbn [one_comp] in first, second, third, fourth.
    rewrite values in first, second, third, fourth.
    change (j < 4) in bound.
    destruct j as [|[|[|[|j]]]]; [| | | |lia].
    all: rewrite (el_component_ignores_identity d v s es σ σ prefix _ prefix []).
    all: unfold prefix; cbn [entry_identity_prefix seq fold_left one_comp Nat.add].
    all: fold u small_ones; rewrite ?values.
    + exact first.
    + exact second.
    + exact third.
    + exact fourth.
Qed.

Lemma el_total_source_map_typed Σ Γ m bz d v s es σ τ h :
  all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d (el v s :: es)) σ τ (one_mor d (el v s :: es) σ))) ->
  let i := fib_size - 1 in
  let result := object_source_map d (el v s :: es) σ τ h (var i) in
  fst result = [nth i σ (var 0)] /\
  derivable Σ (j_tm Γ (snd result) (maps [nth i σ (var 0)] (nth i τ (var 0)))).
Proof.
  intros placed scope display source target morphism i result.
  pose proof (arguments_length _ _ _ _ source) as widthσ. rewrite sg_ctx_length in widthσ.
  pose proof (arguments_length _ _ _ _ target) as widthτ. rewrite sg_ctx_length in widthτ.
  assert (prefix : total mor_size es < total mor_size (el v s :: es))
    by (cbn [total mor_size]; lia).
  pose proof (typed_morphism_prefix_at Σ Γ m bz d (el v s :: es) σ τ _ h
    (total mor_size (el v s :: es)) (total mor_size es) placed scope display
    widthσ widthτ (one_mor_length _ _ _) prefix (Nat.le_refl _) morphism) as selected.
  assert (at_total : forall h',
    mor_ty d (el v s :: es) (total mor_size es) σ τ h' (one_mor d (el v s :: es) σ) =
    maps [nth i σ (var 0)] (nth i τ (var 0))).
  { intro h'. cbn [mor_ty]. now rewrite Nat.leb_refl, Nat.sub_diag. }
  rewrite at_total in selected.
  replace (total mor_size (el v s :: es) - S (total mor_size es)) with (mor_size (el v s) - 1)
    in selected by (cbn [total mor_size]; lia).
  assert (selected_index : source_comp_index (el v s :: es) (var i) = Some (mor_size (el v s) - 1))
    by reflexivity.
  unfold result, object_source_map. rewrite selected_index.
  split; [|exact selected]. cbn [fst]. f_equal.
  change (at_ σ i = nth i σ (var 0)). unfold at_.
  apply nth_indep. unfold i. rewrite widthσ. change (7 < 8 + total entry_size es). lia.
Qed.

Theorem el_total_source_map_at_record Σ Γ m bz d v s later es σ τ h ones :
  all_entries m [] [] bz (el v s :: es) ->
  scoped_sg (length Γ) (Sg d (el v s :: es)) -> scoped_ctx (length Γ) (sg_ctx (el v s :: es)) ->
  derivable Σ (j_args Γ σ (sg_ctx (later ++ el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (later ++ el v s :: es))) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d (later ++ el v s :: es)) σ τ (one_mor d (later ++ el v s :: es) σ))) ->
  let i := fib_size - 1 in
  let plain := el v s :: es in
  let u := skipn (total entry_size later) σ in let t := skipn (total entry_size later) τ in
  exists f,
    source_map self_pull d (later ++ plain) σ τ h ones
      (of_ty (wk (total entry_size later) (var i)) (Some (length plain))) = Some ([nth i u (var 0)], f) /\
    derivable Σ (j_tm Γ f (maps [nth i u (var 0)] (nth i t (var 0)))).
Proof.
  intros placed scope display source target morphism i plain u t.
  destruct (typed_signature_arguments_at_prefix Σ Γ d later plain σ τ h source target morphism)
    as (src & tgt & mor).
  set (k := skipn (total mor_size later) h).
  pose proof (el_total_source_map_typed Σ Γ m bz d v s es u t k placed scope display src tgt mor) as mapped.
  change (fst (object_source_map d plain u t k (var i)) = [nth i u (var 0)] /\
    derivable Σ (j_tm Γ (snd (object_source_map d plain u t k (var i)))
      (maps [nth i u (var 0)] (nth i t (var 0))))) in mapped.
  cbn [source_map]. rewrite length_app.
  replace (length later + length plain - length plain) with (length later) by lia.
  rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  cbn [firstn skipn app]. rewrite app_nil_r, unwk_wk. fold u t k.
  destruct (object_source_map d plain u t k (var i)) as [inputs f].
  cbn [fst snd] in mapped. destruct mapped as [-> typed]. now exists f.
Qed.
