From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import Def19FamilyBoundaryActions.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import SourceSubstitution StructurePairSubstitution
  Substitution ConeSubstitution PasteSubstitution.
Local Abbreviation v := var.

Import ListNotations.

Local Opaque thenm eqT pull_sg family_map_into_pull.

Definition filler_lift_pair F W X a b value :=
  let E := fam_total F in let p := fam_map F in
  let A := pull_sg E W X p a in let B := pull_sg E W X p b in
  let N := gen B 0 in
  let '(m, c) := family_map_into_pull F W X a b value in
  Pair (mapT N (gen A 0))
    (eqm (wk 1 N) (wk 1 W)
      (thenm (wk 1 N) (wk 1 (gen A 0)) (wk 1 W) (var 0) (wk 1 (gen A 2)))
      (wk 1 (gen B 2))) m c.

Lemma filler_lift_pair_substitution f v s G W X a b value :
  length G = fib_size ->
  let F := Fam v s G in
  sub_pair f (filler_lift_pair F W X a b value) =
  filler_lift_pair (sub_fam f F) (sub f W) (sub f X) (sub f a) (sub f b)
    (sub_pair f value).
Proof.
  intro width. cbn zeta.
  pose proof (filler_into_pull_substitution f v s G W X a b value width) as terms.
  cbn zeta in terms.
  unfold filler_lift_pair. cbn zeta.
  destruct (family_map_into_pull (Fam v s G) W X a b value) as [m c].
  rewrite <- terms. cbn [fst snd sub_pair pT pS fst_ snd_].
  destruct (filler_family_projections f v s G width) as [total map_].
  rewrite total, map_. unfold sub_pair. cbn [pT pS fst_ snd_]. f_equal.
  - unfold mapT. rewrite InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    now rewrite !subst_pull_part.
  - unfold eqm, mapT. rewrite subst_eqT, InverseResidualSubstitution.subst_maps.
    cbn [sub_args map].
    rewrite subst_thenm, !sub_wk_ambient.
    now rewrite !subst_pull_part.
Qed.

Local Lemma filler_weakened_pull_project v s G W X a i :
  length G = fib_size ->
  gen (pull_sg (fam_total (wk_fam 1 (Fam v s G))) (wk 1 W) (wk 1 X)
    (fam_map (wk_fam 1 (Fam v s G))) (wk 1 a)) i =
  wk 1 (gen (pull_sg (fam_total (Fam v s G)) W X (fam_map (Fam v s G)) a) i).
Proof.
  intros width.
  change (wk_fam 1 (Fam v s G)) with (Fam v s (map (wk 1) G)).
  assert (family : Fam v s (map (wk 1) G) =
    sub_fam (fun j => var (1 + j)) (Fam v s G)).
  { cbn [sub_fam tr_fam]. f_equal. apply map_ext. apply wk_as_sub. }
  rewrite family.
  destruct (filler_family_projections (fun j => var (1 + j)) v s G width) as [total map_].
  rewrite total, map_, !wk_as_sub. symmetry. apply subst_pull_part.
Qed.

Lemma filler_star_boundary_pair variance s G W X a b left right :
  length G = fib_size ->
  let F := Fam variance s G in
  let '(fl, cl) := family_map_into_pull F W X a b left in
  let '(fr, cr) := family_map_into_pull F W X a b right in
  let from := pulled W b X F in let to := pulled W a X F in
  let '(L,R) := match variance with Cart => (to,from) | Cocart => (from,to) end in
  star_types L R [(fl,cl); (fr,cr)] =
  (eq_fst (filler_lift_pair F W X a b left) (filler_lift_pair F W X a b right),
   eq_snd_over (filler_lift_pair F W X a b left) (filler_lift_pair F W X a b right)).
Proof.
  intros width. cbn zeta.
  unfold filler_lift_pair. cbn zeta.
  destruct (family_map_into_pull (Fam variance s G) W X a b left) as [fl cl].
  destruct (family_map_into_pull (Fam variance s G) W X a b right) as [fr cr].
  destruct variance; unfold star_types, star_ends, star_sign;
    cbn [value_sign family_sign star_boundary_types fst snd].
  - change (wkv 1 (pulled W a X (Fam Cocart s G))) with
      (pulled (wk 1 W) (wk 1 a) (wk 1 X) (wk_fam 1 (Fam Cocart s G))).
    change (wkv 1 (pulled W b X (Fam Cocart s G))) with
      (pulled (wk 1 W) (wk 1 b) (wk 1 X) (wk_fam 1 (Fam Cocart s G))).
    cbn [val_total val_map val_source]. unfold pull.
    now rewrite !filler_weakened_pull_project by exact width.
  - change (wkv 1 (pulled W a X (Fam Cart s G))) with
      (pulled (wk 1 W) (wk 1 a) (wk 1 X) (wk_fam 1 (Fam Cart s G))).
    change (wkv 1 (pulled W b X (Fam Cart s G))) with
      (pulled (wk 1 W) (wk 1 b) (wk 1 X) (wk_fam 1 (Fam Cart s G))).
    cbn [val_total val_map val_source]. unfold pull.
    now rewrite !filler_weakened_pull_project by exact width.
Qed.

Definition filler_boundary_entry variance s G W X a b left right :=
  let F := Fam variance s G in
  let from := pulled W b X F in let to := pulled W a X F in
  let '(L,R) := match variance with Cart => (to,from) | Cocart => (from,to) end in
  star_cell Eq L R (Some 3)
    [family_map_into_pull F W X a b left; family_map_into_pull F W X a b right].

Lemma filler_boundary_entry_substitution f variance s G W X a b left right :
  length G = fib_size ->
  sub_entry f (filler_boundary_entry variance s G W X a b left right) =
  filler_boundary_entry variance s (sub_args f G) (sub f W) (sub f X) (sub f a) (sub f b)
    (sub_pair f left) (sub_pair f right).
Proof.
  intro width.
  pose proof (filler_into_pull_substitution f variance s G W X a b left width) as left_terms.
  pose proof (filler_into_pull_substitution f variance s G W X a b right width) as right_terms.
  cbn zeta in left_terms, right_terms.
  unfold filler_boundary_entry.
  destruct (family_map_into_pull (Fam variance s G) W X a b left) as [fl cl].
  destruct (family_map_into_pull (Fam variance s G) W X a b right) as [fr cr].
  destruct variance; unfold sub_entry; cbn [tr_entry tr_value map fst snd]; fold sub sub_fam.
  - change (Fam Cocart s (sub_args f G)) with (sub_fam f (Fam Cocart s G)).
    now rewrite <- left_terms, <- right_terms.
  - change (Fam Cart s (sub_args f G)) with (sub_fam f (Fam Cart s G)).
    now rewrite <- left_terms, <- right_terms.
Qed.

Lemma filler_boundary_parts es variance s G W X a b left right :
  length G = fib_size ->
  let e := filler_boundary_entry variance s G W X a b left right in
  let F := Fam variance s G in
  (part_ty es e 0, part_ty es e 1) =
  (eq_fst (filler_lift_pair F W X a b left) (filler_lift_pair F W X a b right),
   eq_snd_over (filler_lift_pair F W X a b left) (filler_lift_pair F W X a b right)).
Proof.
  intro width. cbn zeta.
  pose proof (filler_star_boundary_pair variance s G W X a b left right width) as shape.
  cbn zeta in shape.
  unfold filler_boundary_entry.
  destruct (family_map_into_pull (Fam variance s G) W X a b left) as [fl cl].
  destruct (family_map_into_pull (Fam variance s G) W X a b right) as [fr cr].
  destruct variance; cbn [part_ty]; rewrite shape; reflexivity.
Qed.

Lemma filler_boundary_parts_substitution f es es' variance s G W X a b left right :
  length G = fib_size ->
  let e := filler_boundary_entry variance s G W X a b left right in
  (part_ty es' (sub_entry f e) 0, part_ty es' (sub_entry f e) 1) =
  (sub_ty f (part_ty es e 0), sub_ty (up_sub 1 f) (part_ty es e 1)).
Proof.
  intros width. cbn zeta.
  pose proof (filler_boundary_parts es variance s G W X a b left right width) as original.
  cbn zeta in original.
  rewrite filler_boundary_entry_substitution by exact width.
  rewrite filler_boundary_parts by (unfold sub_args; now rewrite length_map).
  pose proof (f_equal fst original) as first.
  pose proof (f_equal snd original) as second. cbn [fst snd] in first, second.
  rewrite first, second, eq_fst_substitution, eq_snd_over_substitution.
  now rewrite !filler_lift_pair_substitution by exact width.
Qed.
