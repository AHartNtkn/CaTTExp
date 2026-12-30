(* The first morphism field of a full row viewed at its shortened signature. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution LiftComponentSubstitution MorphismPrefixFormation MorphismTelescopeFormation
  PlacesAmbientSyntax RuleWidths SignaturePrefixes SourceSubstitution.
Import ListNotations.

Local Lemma first_part_morphism_width e :
  mor_size e = 2 ->
  0 < entry_size e /\ entry_size (first_part e) = 1 /\ mor_size (first_part e) = 1.
Proof.
  destruct e as [|B|v s|A R|u|w q|t u bs q|k F G q bs|w q|t q|F G q bs];
    cbn [mor_size entry_size first_part]; intro full; try discriminate; try (split; [lia|now split]).
  destruct k, bs; cbn; split; try lia; now split.
Qed.

Local Lemma first_part_entry_component d es e σ τ h ones :
  mor_size e = 2 ->
  let s := skipn (entry_size e - 1) σ in let t := skipn (entry_size e - 1) τ in
  comp_ty d es (first_part e) 0 s t h ones = comp_ty d es e 0 σ τ h ones /\
  one_comp d es (first_part e) 0 s ones = one_comp d es e 0 σ ones.
Proof.
  intros full s t.
  destruct (first_part_morphism_width e full) as (positive & first_width & _).
  assert (tail : forall u : list tm, skipn 1 (skipn (entry_size e - 1) u) = skipn (entry_size e) u).
  {
    intro u. rewrite <- MorphismPrefixFormation.skipn_sum.
    replace (entry_size e - 1 + 1) with (entry_size e) by lia. reflexivity.
  }
  assert (value : forall u : list tm, nth 0 (skipn (entry_size e - 1) u) (var 0) =
    nth (entry_size e - 1) u (var 0)).
  { intro u. now rewrite nth_skipn, Nat.add_0_r. }
  pose proof (first_part_type es e) as first_type.
  pose proof (first_part_sources es e) as first_sources.
  unfold s, t.
  destruct e; cbn [mor_size] in full; try discriminate;
    cbn [first_part comp_ty one_comp cut] in *;
    rewrite !Nat.sub_0_r;
    try rewrite first_width;
    change (1 - 1) with 0;
    rewrite !tail, !value, first_type, first_sources;
    now split.
Qed.

Lemma identity_at_first_part d es e σ :
  mor_size e = 2 ->
  one_mor d (first_part e :: es) (skipn (entry_size e - 1) σ) =
  entry_identity_prefix d es e σ 1.
Proof.
  intros full.
  destruct (first_part_morphism_width e full) as (positive & first_width & first_mor).
  cbn [one_mor]. rewrite first_mor, first_width.
  change (seq 0 1) with [0]. cbn [fold_left].
  rewrite <- MorphismPrefixFormation.skipn_sum.
  replace (entry_size e - 1 + 1) with (entry_size e) by lia.
  rewrite (Logic.proj2 (first_part_entry_component d es e σ σ [] _ full)).
  reflexivity.
Qed.

Theorem morphism_context_at_first_part d es e σ τ ones :
  mor_size e = 2 ->
  morphism_prefix (Sg d (e :: es)) σ τ ones (S (total mor_size es)) =
  mor_ctx (Sg d (first_part e :: es)) (skipn (entry_size e - 1) σ)
    (skipn (entry_size e - 1) τ) (skipn 1 ones).
Proof.
  intros full.
  destruct (first_part_morphism_width e full) as (positive & first_width & first_mor).
  change (mor_ctx (Sg d (first_part e :: es)) _ _ _) with
    (morphism_prefix (Sg d (first_part e :: es)) (skipn (entry_size e - 1) σ)
      (skipn (entry_size e - 1) τ) (skipn 1 ones) (sg_mor (Sg d (first_part e :: es)))).
  cbn [sg_mor entries total]. rewrite first_mor. cbn [Nat.add].
  rewrite !morphism_prefix_extend, !morphism_context_at_entry_prefix, first_width, first_mor, full.
  rewrite <- !MorphismPrefixFormation.skipn_sum.
  replace (entry_size e - 1 + 1) with (entry_size e) by lia.
  f_equal.
  set (m := total mor_size es). set (f := shift_variables m).
  set (D := substitute_entries f es). set (E := sub_entry (up_sub (total entry_size es) f) e).
  set (S := map (wk m) σ). set (T := map (wk m) τ). set (O := map (wk m) ones).
  unfold numbered_morphism_type. cbn [dir_of].
  rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction.
  cbn [entries]. rewrite !substitute_entries_cons.
  rewrite LiftComponentSubstitution.sub_first_part.
  change (mor_ty d (E :: D) m S T (vs 0 m) O =
    mor_ty d (first_part E :: D) m (map (wk m) (skipn (entry_size e - 1) σ))
      (map (wk m) (skipn (entry_size e - 1) τ)) (vs 0 m) (map (wk m) (skipn 1 ones))).
  cbn [mor_ty].
  assert (widthD : total mor_size D = m) by exact (substituted_signature_mor_size f (Sg First es)).
  assert (widthE : entry_size E = entry_size e) by exact (sub_entry_size _ _).
  assert (fullE : mor_size E = 2).
  { unfold E. now rewrite sub_entry_mor_size. }
  destruct (first_part_morphism_width E fullE) as (_ & _ & shortE).
  rewrite widthD, Nat.leb_refl, Nat.sub_diag, fullE, shortE, !Nat.sub_0_r.
  rewrite <- !skipn_map. fold S T O.
  rewrite <- MorphismPrefixFormation.skipn_sum. cbn [Nat.add].
  rewrite <- widthE.
  symmetry. now apply (Logic.proj1 (first_part_entry_component d D E S T (vs 0 m) (skipn 2 O) fullE)).
Qed.

Lemma ordinary_cut_identity d es e σ j :
  mor_size e <= 2 -> j < mor_size e ->
  entry_identity_prefix d es e σ j =
  one_mor d (cut e j es) (skipn (entry_size e - j) σ).
Proof.
  intros width index. destruct j as [|[|j]]; try lia.
  - unfold entry_identity_prefix. cbn [seq fold_left cut]. now rewrite Nat.sub_0_r.
  - symmetry. exact (identity_at_first_part d es e σ ltac:(lia)).
Qed.

Lemma ordinary_cut_morphism_context d es e σ τ ones j :
  mor_size e <= 2 -> j < mor_size e ->
  morphism_prefix (Sg d (e :: es)) σ τ ones (total mor_size es + j) =
  mor_ctx (Sg d (cut e j es)) (skipn (entry_size e - j) σ) (skipn (entry_size e - j) τ)
    (skipn (mor_size e - j) ones).
Proof.
  intros width index. destruct j as [|[|j]]; try lia.
  - rewrite !Nat.sub_0_r, Nat.add_0_r. apply morphism_context_at_entry_prefix.
  - assert (full : mor_size e = 2) by lia.
    rewrite Nat.add_1_r, full. exact (morphism_context_at_first_part d es e σ τ ones full).
Qed.
