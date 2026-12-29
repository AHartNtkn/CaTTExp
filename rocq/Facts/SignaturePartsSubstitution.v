(* Substitution in the displayed part types of declarations over the star or over a value. *)
From Stdlib Require Import Arith List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax
  SignatureContextSubstitution StructurePairSubstitution ConeSubstitution PasteSubstitution
  PullConeSubstitution StructureSourceSubstitution Substitution.
Import ListNotations.

Local Definition sub_boundary f (bs : list (tm * tm)) : list (tm * tm) :=
  map (fun ab => (sub f (fst ab), sub f (snd ab))) bs.

Lemma star_ends_substitution f F G :
  star_ends (sub_value f F) (sub_value f G) =
  let '(W, V) := star_ends F G in (sub_value f W, sub_value f V).
Proof.
  unfold star_ends, star_sign. rewrite !value_sign_substitution.
  now destruct (value_sign F) as [[[] ?]|], (value_sign G) as [[[] ?]|].
Qed.

Local Lemma star_ends_placed vis hid bz F G W V :
  star_term vis hid bz F -> star_term vis hid bz G ->
  star_ends F G = (W, V) -> star_term vis hid bz W /\ star_term vis hid bz V.
Proof.
  unfold star_ends. destruct (star_sign F G); intros left right ends;
    inversion ends; subst; split; assumption.
Qed.

Lemma star_term_weakened_projections vis hid bz w (placed : star_term vis hid bz w) n :
  val_total (wkv n w) = wk n (val_total w) /\
  val_map (wkv n w) = wk n (val_map w) /\
  val_source (wkv n w) = wk n (val_source w).
Proof.
  unfold wkv, wk_value. rewrite ren_value_as_sub.
  destruct (star_term_projections_substitution _ _ _ _ placed (fun i => var (n + i)))
    as [total maps].
  rewrite total, maps, (star_term_source_substitution _ _ _ _ placed).
  now rewrite <- !ConeSubstitution.ren_as_sub.
Qed.

Lemma star_term_weakened_substitution vis hid bz f w j :
  star_term vis hid bz w ->
    val_total (wkv j (sub_value f w)) = sub (up_sub j f) (val_total (wkv j w)) /\
    val_map (wkv j (sub_value f w)) = sub (up_sub j f) (val_map (wkv j w)) /\
    val_source (wkv j (sub_value f w)) = sub (up_sub j f) (val_source (wkv j w)).
Proof.
  intros placed.
  destruct (star_term_weakened_projections _ _ _ _ placed j) as (total & maps & source).
    rewrite total, maps, source, !SourceSubstitution.sub_wk_ambient.
    unfold wkv, wk_value. rewrite ren_value_as_sub.
    rewrite (StructureSourceSubstitution.sub_value_comp w f (fun i => var (j + i))
      (fun i => wk j (f i))) by
      (intro i; symmetry; apply SourceSubstitution.wk_as_sub).
    destruct (star_term_projections_substitution _ _ _ _ placed
      (fun i => wk j (f i))) as [total' maps'].
    rewrite total', maps', (star_term_source_substitution _ _ _ _ placed).
  repeat split; symmetry; rewrite SourceSubstitution.wk_as_sub;
    apply sub_tm_comp; intro i; symmetry; apply SourceSubstitution.wk_as_sub.
Qed.

Local Lemma star_initial_second_substitution vis hid bz f W V :
  star_term vis hid bz W -> star_term vis hid bz V ->
  let A W V :=
    let W' := wkv 1 W in let V' := wkv 1 V in
    eqT (maps [val_total W'] (val_source W'))
      (thenm (val_total W') (val_total V') (val_source W') (var 0) (val_map V'))
      (val_map W') in
  A (sub_value f W) (sub_value f V) = sub_ty (up_sub 1 f) (A W V).
Proof.
  intros left right. cbv zeta.
  destruct (star_term_weakened_substitution _ _ _ f _ 1 left) as (totalW & mapW & sourceW).
  destruct (star_term_weakened_substitution _ _ _ f _ 1 right) as (totalV & mapV & _).
  rewrite totalW, mapW, sourceW, totalV, mapV.
  rewrite subst_eqT, subst_thenm. reflexivity.
Qed.

Local Lemma star_boundary_substitution f bs T S_ :
  star_boundary_types (sub_ty f T) (sub_ty (up_sub 1 f) S_) (sub_boundary f bs) =
  let '(D, E) := star_boundary_types T S_ bs in (sub_ty f D, sub_ty (up_sub 1 f) E).
Proof.
  revert bs T S_. fix IH 1. intros bs. destruct bs as [|a [|b bs]]; intros T S_; try reflexivity.
  cbn [star_boundary_types sub_boundary map fst snd].
  pose proof (eq_fst_substitution f (Pair T S_ (fst a) (snd a))
    (Pair T S_ (fst b) (snd b))) as first.
  pose proof (eq_snd_over_substitution f (Pair T S_ (fst a) (snd a))
    (Pair T S_ (fst b) (snd b))) as second.
  unfold sub_pair in first, second. cbn [pT pS fst_ snd_] in first, second.
  rewrite <- first, <- second. fold (sub_boundary f bs).
  apply IH.
Qed.

Lemma star_types_substitution vis hid bz f F G bs :
  star_term vis hid bz F -> star_term vis hid bz G ->
  star_types (sub_value f F) (sub_value f G) (sub_boundary f bs) =
  let '(A, B) := star_types F G bs in (sub_ty f A, sub_ty (up_sub 1 f) B).
Proof.
  intros left right. unfold star_types. rewrite star_ends_substitution.
  destruct (star_ends F G) as [W V] eqn:ends.
  destruct (star_ends_placed _ _ _ _ _ _ _ left right ends) as [placedW placedV].
  destruct (star_term_projections_substitution _ _ _ _ placedW f) as [totalW _].
  destruct (star_term_projections_substitution _ _ _ _ placedV f) as [totalV _].
  pose proof (star_initial_second_substitution _ _ _ f _ _ placedW placedV) as second.
  cbv beta zeta in second |- *. rewrite totalW, totalV, second.
  change (maps [sub f (val_total W)] (sub f (val_total V)))
    with (sub_ty f (maps [val_total W] (val_total V))).
  apply star_boundary_substitution.
Qed.

Local Lemma star_first_type_substitution vis hid bz f F G bs :
  star_term vis hid bz F -> star_term vis hid bz G ->
  star_first_type (sub_value f F) (sub_value f G) (sub_boundary f bs) =
  sub_ty f (star_first_type F G bs).
Proof.
  intros left right. unfold star_first_type. rewrite star_ends_substitution.
  destruct (star_ends F G) as [W V] eqn:ends.
  destruct (star_ends_placed _ _ _ _ _ _ _ left right ends) as [placedW placedV].
  destruct (star_term_projections_substitution _ _ _ _ placedW f) as [totalW _].
  destruct (star_term_projections_substitution _ _ _ _ placedV f) as [totalV _].
  rewrite totalW, totalV.
  set (T := maps [val_total W] (val_total V)).
  change (maps [sub f (val_total W)] (sub f (val_total V))) with (sub_ty f T).
  generalize T. clear T. induction bs as [|a bs IH]; intros T; [reflexivity|].
  cbn [sub_boundary map fold_left fst snd]. rewrite <- subst_eqT. apply IH.
Qed.

Lemma star_cell_parts_substitution f d m vis hid bz es k F G records bs :
  entry_ok m vis hid bz es (star_cell k F G records bs) ->
  entry_parts_substitution f d (star_cell k F G records bs) es.
Proof.
  intros placed.
  assert (left : star_term (es ++ vis) hid bz F) by (now inversion placed).
  assert (right : star_term (es ++ vis) hid bz G) by (now inversion placed).
  intros j bound.
  set (g := up_sub (total entry_size es) f).
  change ((match star_types (sub_value g F) (sub_value g G) (sub_boundary g bs) with
      | (A, B) => let '(W, V) := star_ends (sub_value g F) (sub_value g G) in
        match j with
        | 0 => A | 1 => B | 2 => Inv1 (wk 2 (val_total W)) (wk 2 (val_total V))
        | _ => Inv2 (wk 3 (val_total W)) (wk 3 (val_total V)) (var 2) (var 0)
        end end) =
    sub_ty (up_sub j g) (part_ty es (star_cell k F G records bs) j)).
  cbn [part_ty]. rewrite (star_types_substitution _ _ _ g _ _ _ left right), star_ends_substitution.
  destruct (star_types F G bs) as [A B].
  destruct (star_ends F G) as [W V] eqn:ends.
  destruct j as [|[|[|[|j]]]].
  - symmetry. apply StructureSourceSubstitution.sub_ty_agree_globally.
    apply SignatureContextSubstitution.up_sub_zero.
  - reflexivity.
  - destruct (star_ends_placed _ _ _ _ _ _ _ left right ends) as [placedW placedV].
    destruct (star_term_projections_substitution _ _ _ _ placedW g) as [totalW _].
    destruct (star_term_projections_substitution _ _ _ _ placedV g) as [totalV _].
    rewrite totalW, totalV, inv1_substitution, !SourceSubstitution.sub_wk_ambient.
    reflexivity.
  - destruct (star_ends_placed _ _ _ _ _ _ _ left right ends) as [placedW placedV].
    destruct (star_term_projections_substitution _ _ _ _ placedW g) as [totalW _].
    destruct (star_term_projections_substitution _ _ _ _ placedV g) as [totalV _].
    rewrite totalW, totalV, inv2_substitution, !SourceSubstitution.sub_wk_ambient.
    reflexivity.
  - destruct k, bs; cbn [entry_size] in bound; lia.
Qed.

Lemma star_cell_first_parts_substitution f d m vis hid bz es F G records bs :
  entry_ok m vis hid bz es (star_cell_first F G records bs) ->
  entry_parts_substitution f d (star_cell_first F G records bs) es.
Proof.
  intros placed.
  assert (left : star_term (es ++ vis) hid bz F) by (now inversion placed).
  assert (right : star_term (es ++ vis) hid bz G) by (now inversion placed).
  intros j bound. assert (j = 0) by (cbn [entry_size] in bound; lia). subst j.
  set (g := up_sub (total entry_size es) f).
  change (star_first_type (sub_value g F) (sub_value g G) (sub_boundary g bs) =
    sub_ty (up_sub 0 g) (star_first_type F G bs)).
  rewrite (star_first_type_substitution _ _ _ g _ _ _ left right).
  symmetry. apply StructureSourceSubstitution.sub_ty_agree_globally.
  apply SignatureContextSubstitution.up_sub_zero.
Qed.

(* The displayed columns of an over-value declaration. *)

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
  { unfold F, g. now rewrite sub_wk_family, still. }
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
  inversion placed as [| | | | |? ? ? ? ? ? ? X v s G ? ? ? declaration term| | | | |]; subst.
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
  inversion placed as [| | | | | | | |? ? ? ? ? ? X v s G ? ? declaration term| |]; subst.
  destruct (declared es) as [[A r] o] eqn:declared_.
  destruct declaration as [shape found].
  change (part_ty (substitute_entries f es) (over_value (sub_value (up_sub (total entry_size es) f) w) records) 0 =
    sub_ty (up_sub 0 (up_sub (total entry_size es) f)) (part_ty es (over_value w records) 0)).
  apply (over_value_display_substitution f es 0 w records A r o X v s G (es ++ vis) hid bz);
    [lia|assumption|assumption|assumption|assumption].
Qed.
