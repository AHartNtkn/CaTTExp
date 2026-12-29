(* The displayed comparison pair for transport over a fibration. *)
From Stdlib Require Import PeanoNat List Lia.
From CaTTExp.Kernel Require Import Structures.
From CaTTExp.Facts Require Import PlacesAmbientSyntax SignatureOverValuePartsSubstitution StructurePairSubstitution
  ConeSubstitution PullConeSubstitution CompositionSubstitution FibrationShapeSubstitution
  PasteSubstitution NamedTermSubstitution PlacesAmbientTransportInputs StructureSourceSubstitution.
Import ListNotations.

Local Lemma comma_signature_carrier_cone v s E X p :
  carrier_cone (entries (comma_sg v s E X p)).
Proof.
  destruct v, s;
    match goal with |- carrier_cone ?es => set (xs := es) end.
  all: eapply (carrier_cone_field [nth 1 xs carrier; nth 2 xs carrier]);
    try solve [reflexivity | exact (Nat.le_0_l 1)].
  all: eapply (carrier_cone_field [nth 2 xs carrier]);
    try solve [reflexivity | exact (Nat.le_0_l 1)].
  all: eapply (carrier_cone_field []);
    try solve [reflexivity | exact (Nat.le_0_l 1)].
  all: apply carrier_cone_base.
Qed.

Local Lemma comma_cone_beta_substitution f v s E X p σ :
  length σ = 4 ->
  sub f (cone_beta (comma_sg v s E X p) σ 2) =
  cone_beta (comma_sg v s (sub f E) (sub f X) (sub f p)) (sub_args f σ) 2.
Proof.
  intros size. rewrite <- comma_sig_substitution.
  apply PullConeSubstitution.cone_beta_carrier_cone_substitution.
  - apply comma_signature_carrier_cone.
  - rewrite size. destruct v, s; reflexivity.
  - destruct v, s; change (0 < 2 < 4); lia.
Qed.

Local Lemma lft_comma_substitution f v s E X p args j :
  sub f (lft (comma_sg v s E X p) args j) =
  lft (comma_sg v s (sub f E) (sub f X) (sub f p)) (sub_args f args) j.
Proof.
  change (lft (sub_sg f (comma_sg v s E X p)) (sub_args f args) j =
    lft (comma_sg v s (sub f E) (sub f X) (sub f p)) (sub_args f args) j).
  now rewrite comma_sig_substitution.
Qed.

Local Lemma gen_comma_substitution f v s E X p j :
  sub f (gen (comma_sg v s E X p) j) =
  gen (comma_sg v s (sub f E) (sub f X) (sub f p)) j.
Proof.
  change (gen (sub_sg f (comma_sg v s E X p)) j =
    gen (comma_sg v s (sub f E) (sub f X) (sub f p)) j).
  now rewrite comma_sig_substitution.
Qed.

Local Lemma comma_pair_substitution f v s G So X k u w r :
  length G = fib_size ->
  sub_pair f (comma_pair (Fam v s G) So X k u w r) =
  comma_pair (Fam v s (sub_args f G)) (sub f So) (sub f X) k (sub f u) (sub f w) (sub f r).
Proof.
  intros width.
  destruct (fam_projections_substitution f v s G width) as [total projectMap].
  change (fam_total (Fam v s (sub_args f G)) = sub f (fam_total (Fam v s G))) in total.
  change (fam_map (Fam v s (sub_args f G)) = sub f (fam_map (Fam v s G))) in projectMap.
  pose proof (SourceSubstitution.subst_part_of f G 2 ltac:(unfold fib_size in width; lia)) as part2.
  pose proof (SourceSubstitution.subst_part_of f G 3 ltac:(unfold fib_size in width; lia)) as part3.
  unfold sub_pair, comma_pair.
  cbn beta iota zeta delta [pT pS fst_ snd_].
  rewrite total, projectMap, part2, part3.
  f_equal.
  - rewrite InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    now rewrite SourceSubstitution.subst_pull_part.
  - rewrite subst_eqT, InverseResidualSubstitution.subst_maps. cbn [sub_args map].
    rewrite subst_thenm, !SourceSubstitution.sub_wk_ambient.
    now rewrite subst_thenm, !SourceSubstitution.subst_pull_part.
  - rewrite subst_thenm, lft_comma_substitution. cbn [sub_args map].
    rewrite subst_gencoh. cbn [sub_args map].
    now rewrite !subst_thenm, !SourceSubstitution.subst_pull_part, gen_comma_substitution.
  - rewrite subst_gencoh. cbn [sub_args map].
    rewrite comma_cone_beta_substitution by reflexivity.
    rewrite lft_comma_substitution. cbn [sub_args map].
    rewrite !subst_gencoh. cbn [sub_args map].
    now rewrite !subst_thenm, !SourceSubstitution.subst_pull_part, !gen_comma_substitution.
Qed.

Local Lemma path_to_substitution f T t :
  sub_tel f (path_to T t) = path_to (sub_ty f T) (sub f t).
Proof. unfold path_to. now rewrite view_substitution, last_gap_substitution. Qed.

Local Lemma subst_path_con f T t C p args :
  sub f (con (path_to T t) C p args) =
  con (path_to (sub_ty f T) (sub f t)) (sub_ty (up_sub 2 f) C) (sub f p) (sub_args f args).
Proof.
  change (con (sub_tel f (path_to T t)) (sub_ty (up_sub 2 f) C) (sub f p) (sub_args f args) =
    con (path_to (sub_ty f T) (sub f t)) (sub_ty (up_sub 2 f) C) (sub f p) (sub_args f args)).
  now rewrite path_to_substitution.
Qed.

Local Lemma subst_path_conb f T t C p :
  sub f (conb (path_from T t) C p) =
  conb (path_from (sub_ty f T) (sub f t)) (sub_ty (up_sub 2 f) C) (sub f p).
Proof.
  change (conb (sub_tel f (path_from T t)) (sub_ty (up_sub 2 f) C) (sub f p) =
    conb (path_from (sub_ty f T) (sub f t)) (sub_ty (up_sub 2 f) C) (sub f p)).
  now rewrite path_from_substitution.
Qed.

Local Lemma subst_pt_conb f b g A u C p :
  sub f (conb (ePt b g A u) C p) =
  conb (ePt b g (sub_ty f A) (sub f u)) (sub_ty (up_sub 2 f) C) (sub f p).
Proof. reflexivity. Qed.

Local Lemma subst_inserted_motive f k n C :
  sub_ty (up_sub k (up_sub n f)) (ren_ty (wk_in k n) C) =
  ren_ty (wk_in k n) (sub_ty (up_sub k f) C).
Proof.
  rewrite <- subst_wk_in. now apply sub_ty_agree_globally, up_sub_nested.
Qed.

Lemma transport_substitution f v s G :
  f 0 = var 0 -> length G = fib_size ->
  forall n H t,
  sub_pair f (transport n (Fam v s G) H t) =
  transport n (sub_fam f (Fam v s G)) (sub_hom f H) (sub f t).
Proof.
  revert f v s G.
  assert (shifted_face : forall f H, rev (faces (sub_hom f H)) =
    map (subst_face f) (rev (faces H))).
  { intros f H. unfold sub_hom. cbn [faces]. symmetry. apply map_rev. }
  intros f v s G keeps_zero width n. revert f v s G keeps_zero width.
  induction n as [|n IH]; intros f v s G keeps_zero width H t; [reflexivity|].
  cbn [transport]. rewrite shifted_face.
  destruct (rev (faces H)) as [|[[k a] b] [|head tail]]; [reflexivity| |].
  - cbn [map subst_face sub_fam tr_fam].
    rewrite PlacesAmbientTransportInputs.sub_hom_initial_inputs by exact keeps_zero.
    rewrite PlacesAmbientTransportInputs.sub_hom_output by exact keeps_zero.
    destruct v; now apply comma_pair_substitution.
  - cbn [map subst_face]. cbv zeta. rewrite <- subst_hom_upto, ty_of_substitution.
    set (H' := upto n H).
    set (A := ty_of H').
    set (g := gap_of H).
    change (gap_of (sub_hom f H)) with g.
    set (F := Fam v s G).
    set (Ta := transport n F H' a).
    set (Tb := transport n F H' b).
    set (Y := transport n (wk_fam 2 F) (view (wk_ty 2 A)) (var 1)).
    pose proof (IH f v s G keeps_zero width H' a) as act_a.
    pose proof (IH f v s G keeps_zero width H' b) as act_b.
    fold F Ta in act_a. fold F Tb in act_b.
    rewrite <- act_a, <- act_b.
    fold F Ta Tb.
    assert (weakened :
      transport n (wk_fam 2 (sub_fam f F)) (view (wk_ty 2 (sub_ty f A))) (var 1) =
      sub_pair (up_sub 2 f) Y).
    { unfold Y.
      pose proof (sub_wk_family f 2 (Fam v s G)) as act_F.
      fold F in act_F. rewrite <- act_F.
      fold F. rewrite <- subst_wk_ty, view_substitution.
      change (wk_fam 2 F) with (Fam v s (map (wk 2) G)).
      symmetry. apply IH; [reflexivity|now rewrite length_map]. }
    rewrite weakened.
    (* Only the lifting and the comparison motives now remain. *)
    unfold sub_pair at 1. cbn beta iota zeta delta [pT pS fst_ snd_].
    rewrite eq_fst_substitution, eq_snd_over_substitution.
    f_equal.
    + unfold sub_pair. cbn [pT fst_].
      rewrite StructureSourceSubstitution.subst_pt_con, subst_eqT, subst_reflT.
      rewrite subst_wk_ty, !SourceSubstitution.sub_wk_ambient.
      reflexivity.
    + rewrite StructureSourceSubstitution.subst_pt_con.
      rewrite eq_snd_substitution, wk_pair_substitution.
      change (wk_tel2 (ePt true g A a)) with (ePt true g (wk_ty 2 A) (wk 2 a)).
      change (wk_tel2 (ePt true g (sub_ty f A) (sub f a))) with
        (ePt true g (wk_ty 2 (sub_ty f A)) (wk 2 (sub f a))).
      rewrite StructureSourceSubstitution.subst_pt_con, subst_path_con.
      rewrite subst_inserted_motive, eq_fst_substitution, subst_path_conb, under1_substitution.
      cbn [sub_args map].
      rewrite subst_pt_conb, StructureSourceSubstitution.subst_pt_con.
      rewrite !subst_eqT, moved_substitution, subst_inserted_motive.
      rewrite !subst_wk_ty, !SourceSubstitution.sub_wk_ambient, !subst_reflT.
      unfold ty_at. rewrite subst_instantiated_type.
      cbn [sub_args map].
      rewrite ConeSubstitution.refl_hom_substitution, view_substitution.
      reflexivity.
Qed.
