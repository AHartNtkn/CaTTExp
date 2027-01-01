From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import TransportSourcePullback.
From CaTTExp.Facts Require Import TransportDirectedCoherences.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import ConeSubstitution PullConeSubstitution
  StructurePairSubstitution SignaturePartsSubstitution SourceSubstitution
  NamedTermSubstitution PasteSubstitution SelfPullDataSubstitution
  EndpointPathNormalForms PostcompositionSubstitution SignatureOverCellPartsSubstitution
  Substitution UnaryArrowTransport.
Local Abbreviation v := var.

Import ListNotations.

Local Opaque thenm eqT paste glue pull_sg cone_beta.

Lemma filler_pull_lift_substitution f E W X p a args :
  sub f (lft (pull_sg E W X p a) args 0) =
  lft (pull_sg (sub f E) (sub f W) (sub f X) (sub f p) (sub f a))
    (sub_args f args) 0.
Proof.
  change (lft (sub_sg f (pull_sg E W X p a)) (sub_args f args) 0 =
    lft (pull_sg (sub f E) (sub f W) (sub f X) (sub f p) (sub f a)) (sub_args f args) 0).
  now rewrite subst_pull_sg.
Qed.

Lemma filler_assoc_substitution f W H X Y a b c :
  sub f (assoc W H X Y a b c) =
  assoc (sub f W) (sub f H) (sub f X) (sub f Y)
    (sub f a) (sub f b) (sub f c).
Proof. unfold assoc; now rewrite subst_gencoh. Qed.

Lemma filler_whisk_eq_substitution f W H X a b c z :
  sub f (whisk_eq W H X a b c z) =
  whisk_eq (sub f W) (sub f H) (sub f X)
    (sub f a) (sub f b) (sub f c) (sub f z).
Proof. unfold whisk_eq; now rewrite subst_gencoh. Qed.

Lemma filler_h1_substitution f W X :
  sub_hom f (H1 W X) = H1 (sub f W) (sub f X).
Proof. reflexivity. Qed.

Lemma filler_source_args_substitution f E H X p b W h :
  sub_args f (pullback_source_args E H X p b W h) =
  pullback_source_args (sub f E) (sub f H) (sub f X) (sub f p)
    (sub f b) (sub f W) (sub f h).
Proof.
  unfold pullback_source_args. cbn zeta.
  cbn [sub_args map]. rewrite subst_glue, filler_h1_substitution.
  cbn [sub_args map]. rewrite filler_assoc_substitution.
  now rewrite !subst_thenm, !subst_pull_part.
Qed.

Lemma filler_source_map_substitution f E H X p b W h :
  sub f (pullback_source_map E H X p b W h) =
  pullback_source_map (sub f E) (sub f H) (sub f X) (sub f p)
    (sub f b) (sub f W) (sub f h).
Proof.
  unfold pullback_source_map.
  now rewrite filler_pull_lift_substitution, filler_source_args_substitution.
Qed.

Lemma filler_source_base_substitution f E H X p b W h :
  sub f (pullback_source_base_comparison E H X p b W h) =
  pullback_source_base_comparison (sub f E) (sub f H) (sub f X) (sub f p)
    (sub f b) (sub f W) (sub f h).
Proof.
  unfold pullback_source_base_comparison.
  rewrite pull_cone_beta_substitution, filler_source_args_substitution; [reflexivity|reflexivity|lia].
Qed.

Lemma filler_family_projections f v s G :
  length G = fib_size ->
  fam_total (sub_fam f (Fam v s G)) = sub f (fam_total (Fam v s G)) /\
  fam_map (sub_fam f (Fam v s G)) = sub f (fam_map (Fam v s G)).
Proof.
  intro width.
  change (part_of (sub_args f G) 0 = sub f (part_of G 0) /\
    part_of (sub_args f G) 1 = sub f (part_of G 1)).
  split; apply SourceSubstitution.subst_part_of; unfold fib_size in width; lia.
Qed.

Lemma filler_into_pull_substitution f v s G W X a b value :
  length G = fib_size ->
  let F := Fam v s G in
  let '(m, c) := family_map_into_pull F W X a b value in
  (sub f m, sub f c) =
  family_map_into_pull (sub_fam f F) (sub f W) (sub f X) (sub f a) (sub f b)
    (sub_pair f value).
Proof.
  intros width. cbn zeta.
  destruct (filler_family_projections f v s G width) as [total map_].
  unfold family_map_into_pull. cbn zeta.
  rewrite total, map_, filler_pull_lift_substitution, pull_cone_beta_substitution
    by (cbn; lia).
  cbn [sub_pair snd_ fst_ sub_args map]. now rewrite !subst_pull_part.
Qed.

Local Lemma filler_three_paths_substitution f W X a b c d l m n :
  sub f (three_endpoint_paths W X a b c d l m n) =
  three_endpoint_paths (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f d)
    (sub f l) (sub f m) (sub f n).
Proof. unfold three_endpoint_paths. now rewrite subst_glue, subst_mH. Qed.

Lemma filler_post_equation_substitution f W H X a b q z :
  sub f (term (postc (Cel (Hm W H a b) z) X q)) =
  term (postc (Cel (Hm (sub f W) (sub f H) (sub f a) (sub f b)) (sub f z))
    (sub f X) (sub f q)).
Proof.
  pose proof (f_equal term (postc_substitution f (Hm W H a b) z X q ltac:(discriminate))) as action.
  change (sub f (term (postc (Cel (Hm W H a b) z) X q)) =
    term (postc (Cel (sub_hom f (Hm W H a b)) (sub f z)) (sub f X) (sub f q))) in action.
  now rewrite subst_hm in action.
Qed.

Lemma filler_post_eqT_substitution f W H X a b q z :
  sub f (term (postc (Cel (view (eqT (maps [W] H) a b)) z) X q)) =
  term (postc (Cel (view (eqT (maps [sub f W] (sub f H)) (sub f a) (sub f b))) (sub f z))
    (sub f X) (sub f q)).
Proof. apply filler_post_equation_substitution. Qed.

Lemma filler_base_end_substitution f W M H X k d q beta a :
  sub f (base_end W M H X k d q beta a) =
  base_end (sub f W) (sub f M) (sub f H) (sub f X)
    (sub f k) (sub f d) (sub f q) (sub f beta) (sub f a).
Proof.
  unfold base_end, TransportDirectedCoherences.post_path. cbn zeta.
  rewrite subst_glue, filler_h1_substitution. cbn [sub_args map].
  unfold eqm, mapT.
  now rewrite filler_post_eqT_substitution, filler_assoc_substitution, !subst_thenm.
Qed.

Lemma filler_restriction_substitution f v s G W H X h a b value :
  length G = fib_size ->
  let F := Fam v s G in
  sub_pair f (restricted_family_map F W H X h a b value) =
  restricted_family_map (sub_fam f F) (sub f W) (sub f H) (sub f X)
    (sub f h) (sub f a) (sub f b) (sub_pair f value).
Proof.
  intros width. cbn zeta.
  destruct (filler_family_projections f v s G width) as [total map_].
  unfold restricted_family_map at 2. cbn zeta. rewrite total, map_.
  unfold restricted_family_map, sub_pair. cbn [pT pS fst_ snd_].
  f_equal.
  - unfold mapT. rewrite InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    now rewrite subst_pull_part, subst_thenm.
  - unfold mapT. rewrite subst_eqT, InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    rewrite subst_thenm, !sub_wk_ambient.
    now rewrite !subst_thenm, !subst_pull_part, !subst_thenm.
  - now rewrite subst_thenm, filler_source_map_substitution, !subst_pull_part, subst_thenm.
  - rewrite filler_three_paths_substitution, subst_glue, filler_h1_substitution.
    cbn [sub_args map].
    rewrite filler_base_end_substitution, filler_assoc_substitution,
      filler_source_base_substitution, subst_wh, subst_assoc3.
    now rewrite !subst_thenm, !filler_source_map_substitution, !subst_pull_part, !subst_thenm.
Qed.

Lemma filler_unary_transport_substitution f v s G W X a b t :
  length G = fib_size ->
  sub_pair f (transport 1 (Fam v s G) (view (unary_arrow 0 W X a b)) t) =
  transport 1 (sub_fam f (Fam v s G))
    (view (unary_arrow 0 (sub f W) (sub f X) (sub f a) (sub f b))) (sub f t).
Proof.
  intro width; destruct v; apply SignatureOverCellPartsSubstitution.comma_pair_substitution;
    exact width.
Qed.
