(* Substitution in the displayed columns of an over-value declaration. *)
From Stdlib Require Import Arith List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax
  SignatureContextSubstitution SignatureStarPartsSubstitution StructurePairSubstitution
  ConeSubstitution PasteSubstitution SignatureInversePremises StructureSourceSubstitution.
Import ListNotations.

Lemma declared_index_inside es A records o :
  declared es = (A, records, o) -> A <> star -> o < total entry_size es.
Proof.
  intros declaration nonstar.
  destruct es as [|e es]; cbn [declared] in declaration.
  - now injection declaration as <- <- <-.
  - destruct e; cbn [declared] in declaration;
      try solve [now injection declaration as <- <- <-].
    + injection declaration as <- <- <-. cbn [total entry_size]. lia.
    + destruct es as [|e es]; cbn [declared] in declaration.
      * now injection declaration as <- <- <-.
      * destruct e; cbn [declared] in declaration; injection declaration as <- <- <-;
          try contradiction. cbn [total entry_size]. lia.
Qed.

Lemma wk_fam_data_substitution f j v s G :
  sub_fam (up_sub j f) (wk_fam j (Fam v s G)) =
  wk_fam j (sub_fam f (Fam v s G)).
Proof.
  unfold wk_fam, sub_fam, ren, wk. cbn [tr_fam].
  f_equal. rewrite !map_map. apply map_ext. intro t.
  apply SourceSubstitution.sub_wk_ambient.
Qed.

Lemma fam_projections_substitution f v s G :
  length G = fib_size ->
  fam_total (sub_fam f (Fam v s G)) = sub f (fam_total (Fam v s G)) /\
  fam_map (sub_fam f (Fam v s G)) = sub f (fam_map (Fam v s G)).
Proof.
  intros width. apply (SourceSubstitution.value_projections_substitution f (itself (var 0) (Fam v s G))).
  repeat constructor. exact width.
Qed.

Lemma protected_fam_weakened_projections f es X v s G j :
  el_of es X = Some (Fam v s G) ->
  let F := wk_fam j (Fam v s G) in
  let g := up_sub j (up_sub (total entry_size es) f) in
  fam_total F = sub g (fam_total F) /\ fam_map F = sub g (fam_map F).
Proof.
  intros found. cbv zeta.
  destruct (protected_el_substitution f _ _ _ found) as [_ still].
  pose proof (el_of_fibration_width _ _ _ found (var 0)) as width.
  inversion width as [|? ? size ?]; subst.
  change (length G = fib_size) in size.
  set (F := wk_fam j (Fam v s G)).
  set (g := up_sub j (up_sub (total entry_size es) f)).
  assert (stable : sub_fam g F = F).
  { unfold F, g. now rewrite wk_fam_data_substitution, still. }
  assert (size' : length (map (wk j) G) = fib_size) by now rewrite length_map.
  pose proof (fam_projections_substitution g v s (map (wk j) G) size') as action.
  change (fam_total (sub_fam g F) = sub g (fam_total F) /\
          fam_map (sub_fam g F) = sub g (fam_map F)) in action.
  now rewrite stable in action.
Qed.

Local Lemma declared_map_substitution f es A r o w X v s G :
  declared es = (A, r, o) ->
  A = maps [val_source w] (var X) ->
  el_of es X = Some (Fam v s G) ->
  let g := up_sub (total entry_size es) f in
  target_of (sub_ty g A) = X /\
  target_fam (substitute_entries f es) (sub_ty g A) = Fam v s G /\
  o < total entry_size es /\ X < total entry_size es.
Proof.
  intros declaration -> found.
  destruct (protected_el_substitution f _ _ _ found) as [kept _].
  split.
  - change ((match sub (up_sub (total entry_size es) f) (var X) with var i => i | _ => 0 end) = X).
    now rewrite kept.
  - unfold target_fam. rewrite target_el_of_substituted_entries.
    change (el_of es (target_of (maps [val_source w] (var X)))) with (el_of es X).
    rewrite found. split; [reflexivity|]. split.
    + eapply declared_index_inside; [exact declaration|discriminate].
    + destruct (lt_dec X (total entry_size es)); [assumption|].
      rewrite el_of_outside in found by lia. discriminate.
Qed.

Local Lemma protected_entry_index_lifted f n j i :
  i < n -> sub (up_sub j (up_sub n f)) (var (i + j)) = var (i + j).
Proof. intros bound. change (up_sub j (up_sub n f) (i + j) = var (i + j)). rewrite up_sub_nested. apply up_sub_keeps. lia. Qed.

Local Lemma over_value_display_substitution f es j w records A r o X v s G vis hid bz :
  j < 4 -> declared es = (A, r, o) ->
  A = maps [val_source w] (var X) ->
  el_of es X = Some (Fam v s G) -> star_term vis hid bz w ->
  part_ty (substitute_entries f es) (over_value (sub_value (up_sub (total entry_size es) f) w) records) j =
  sub_ty (up_sub j (up_sub (total entry_size es) f)) (part_ty es (over_value w records) j).
Proof.
  intros bound declaration shape found placed.
  destruct (declared_map_substitution f _ _ _ _ _ _ _ _ _ declaration shape found)
    as (target & family & inside_o & inside_X).
  set (local := up_sub (total entry_size es) f) in *.
  destruct (star_term_weakened_substitution _ _ _ local _ j placed) as (valueTotal & valueMap & valueSource).
  destruct (protected_fam_weakened_projections f _ _ _ _ _ j found) as [totalF mapF].
  set (F := wk_fam j (Fam v s G)) in *.
  cbn [part_ty]. rewrite declared_substituted_entries, declaration.
  fold local. rewrite target, family.
  assert (target_original : target_of A = X) by (now rewrite shape).
  assert (family_original : target_fam es A = Fam v s G).
  { unfold target_fam. now rewrite target_original, found. }
  rewrite target_original, family_original. fold F.
  rewrite valueTotal, valueMap, valueSource.
  set (g := up_sub j local) in *. fold local g in totalF, mapF.
  pose proof (protected_entry_index_lifted f (total entry_size es) j X inside_X) as keepX.
  pose proof (protected_entry_index_lifted f (total entry_size es) j o inside_o) as keepo.
  fold local g in keepX, keepo.
  destruct j as [|[|[|[|j]]]]; [| | | |lia].
  - rewrite InverseResidualSubstitution.subst_maps, <- totalF. reflexivity.
  - rewrite subst_eqT, InverseResidualSubstitution.subst_maps, !subst_thenm, keepX, keepo, <- totalF, <- mapF. reflexivity.
  - unfold pull. rewrite inv1_substitution, SourceSubstitution.subst_pull_part, keepX, keepo, <- totalF, <- mapF. reflexivity.
  - unfold pull. rewrite inv2_substitution, SourceSubstitution.subst_pull_part, subst_into_pull,
      keepX, keepo, <- totalF, <- mapF. reflexivity.
Qed.

Lemma over_value_parts_substitution f d m vis hid bz es w records :
  entry_ok m vis hid bz es (over_value w records) ->
  entry_parts_substitution f d (over_value w records) es.
Proof.
  intros placed j bound.
  inversion placed as [| | | | |? ? ? ? ? ? ? X v s G ? ? declaration term| | | | |]; subst.
  destruct (declared es) as [[A r] o] eqn:declared_.
  destruct declaration as [shape found].
  apply (over_value_display_substitution f es j w records A r o X v s G (es ++ vis) hid bz);
    assumption.
Qed.

Lemma over_value_first_parts_substitution f d m vis hid bz es w records :
  entry_ok m vis hid bz es (over_value_first w records) ->
  entry_parts_substitution f d (over_value_first w records) es.
Proof.
  intros placed j bound.
  assert (zero : j = 0) by (cbn [entry_size] in bound; lia).
  subst j.
  inversion placed as [| | | | | | | |? ? ? ? ? ? X v s G ? declaration term| |]; subst.
  destruct (declared es) as [[A r] o] eqn:declared_.
  destruct declaration as [shape found].
  change (part_ty (substitute_entries f es) (over_value (sub_value (up_sub (total entry_size es) f) w) records) 0 =
    sub_ty (up_sub 0 (up_sub (total entry_size es) f)) (part_ty es (over_value w records) 0)).
  apply (over_value_display_substitution f es 0 w records A r o X v s G (es ++ vis) hid bz);
    [lia|assumption|assumption|assumption|assumption].
Qed.
