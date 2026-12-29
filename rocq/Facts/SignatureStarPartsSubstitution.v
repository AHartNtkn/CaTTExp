(* The displayed part types of a cell over the star, including its cut. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PlacesAmbientSyntax SignatureContextSubstitution
  StructurePairSubstitution ConeSubstitution PasteSubstitution Substitution.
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
