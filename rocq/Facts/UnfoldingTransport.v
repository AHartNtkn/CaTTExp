(* Displayed pairs and their transport commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import ConeHeadBounds PrimitiveBuilderHeadBounds
  RecordedSourceMapHeadBounds SignatureOverCellPartsSubstitution StructureSourceMapHeadBounds
  UnfoldingBuilders UnfoldingCell UnfoldingFibration UnfoldingHeadBounds UnfoldingHom
  UnfoldingPlaceLookups UnfoldingPlacementData UnfoldingSubstitution UnfoldingValues.
Import ListNotations.

Section Transport.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Sg' := (unfold_sg h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation F' := (unfold_fam h b).
Local Abbreviation H' := (unfold_hom h b).

Definition unfold_pair a := Pair (T (pT a)) (T (pS a)) (U (fst_ a)) (U (snd_ a)).

Lemma unfold_eq_fst a c : T (eq_fst a c) = eq_fst (unfold_pair a) (unfold_pair c).
Proof. apply unfold_eqT. Qed.

Local Lemma unfold_path_from A t :
  unfold_tel h b (path_from A t) = path_from (T A) (U t).
Proof.
  unfold path_from.
  change (ePt true (gap_of (last_gap (view A))) (T A) (U t) = ePt true (gap_of (last_gap (view (T A)))) (T A) (U t)).
  now rewrite <- unfold_view, <- unfold_last_gap.
Qed.

Local Lemma unfold_path_to A t :
  unfold_tel h b (path_to A t) = path_to (T A) (U t).
Proof.
  unfold path_to.
  change (ePt false (gap_of (last_gap (view A))) (T A) (U t) = ePt false (gap_of (last_gap (view (T A)))) (T A) (U t)).
  now rewrite <- unfold_view, <- unfold_last_gap.
Qed.

Local Lemma unfold_under1 A : T (under1 A) = under1 (T A).
Proof. apply unfold_ren_ty. Qed.

Local Lemma unfold_moved A B t u v o :
  U (moved A B t u v o) = moved (T A) (T B) (U t) (U u) (U v) (U o).
Proof.
  unfold moved.
  change (con (ordinary_motive (unfold_tel h b (path_from A t))) (T (under1 B))
    (U u) [U o; U v] = moved (T A) (T B) (U t) (U u) (U v) (U o)).
  now rewrite unfold_path_from, unfold_under1.
Qed.

Lemma unfold_eq_snd a c o : T (eq_snd a c o) = eq_snd (unfold_pair a) (unfold_pair c) (U o).
Proof.
  unfold eq_snd. rewrite unfold_eqT, unfold_moved, unfold_instantiate_ty.
  reflexivity.
Qed.

Lemma unfold_wk_pair n a : unfold_pair (wk_pair n a) = wk_pair n (unfold_pair a).
Proof.
  unfold unfold_pair, wk_pair. cbn [pT pS fst_ snd_].
  now rewrite unfold_wk_ty, unfold_ren_ty, !unfold_wk.
Qed.

Lemma unfold_eq_snd_over a c :
  T (eq_snd_over a c) = eq_snd_over (unfold_pair a) (unfold_pair c).
Proof. unfold eq_snd_over. now rewrite unfold_eq_snd, !unfold_wk_pair. Qed.

Local Lemma fixed_comma_beta v s :
  U (cone_beta (comma_sg v s (var 0) (var 1) (var 2)) [var 3; var 4; var 5; var 6] 2) =
  cone_beta (comma_sg v s (var 0) (var 1) (var 2)) [var 3; var 4; var 5; var 6] 2.
Proof.
  apply (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b))).
  apply bounded_cone_beta.
  - exact (source_map_head_bounds_from_structures structured_source_maps_head_bounded).
  - unfold comma_sg. apply bounded_sig.
    + destruct v, s; do 4 (constructor; [apply Nat.le_0_l|]); constructor.
    + repeat constructor; apply Nat.le_0_l.
  - repeat constructor; apply Nat.le_0_l.
Qed.

Local Lemma unfold_comma_beta v s E X p a c d e :
  U (cone_beta (comma_sg v s E X p) [a; c; d; e] 2) =
  cone_beta (comma_sg v s (U E) (U X) (U p)) [U a; U c; U d; U e] 2.
Proof.
  pose proof (SignatureOverCellPartsSubstitution.comma_cone_beta_substitution
    (at_ [E; X; p; a; c; d; e]) v s (var 0) (var 1) (var 2) [var 3; var 4; var 5; var 6] eq_refl) as symbolic.
  change (sub (at_ [E; X; p; a; c; d; e])
    (cone_beta (comma_sg v s (var 0) (var 1) (var 2)) [var 3; var 4; var 5; var 6] 2) =
    cone_beta (comma_sg v s E X p) [a; c; d; e] 2) in symbolic.
  rewrite <- symbolic at 1. rewrite unfold_sub_tm, fixed_comma_beta.
  rewrite SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity.
  reflexivity.
Qed.

Local Lemma unfold_comma_lft v s E X p args i :
  U (lft (comma_sg v s E X p) args i) = lft (comma_sg v s (U E) (U X) (U p)) (Args args) i.
Proof. change (lft (Sg' (comma_sg v s E X p)) (Args args) i = lft (comma_sg v s (U E) (U X) (U p)) (Args args) i). now rewrite unfold_comma_sg. Qed.

Local Lemma unfold_comma_gen v s E X p i :
  U (gen (comma_sg v s E X p) i) = gen (comma_sg v s (U E) (U X) (U p)) i.
Proof. change (gen (Sg' (comma_sg v s E X p)) i = gen (comma_sg v s (U E) (U X) (U p)) i). now rewrite unfold_comma_sg. Qed.

Local Lemma unfold_maps_type Xs Z : T (maps Xs Z) = maps (Args Xs) (U Z).
Proof. reflexivity. Qed.

Lemma unfold_comma_pair F X Y k t u r :
  unfold_pair (comma_pair F X Y k t u r) = comma_pair (F' F) (U X) (U Y) k (U t) (U u) (U r).
Proof.
  pose proof (unfold_family_total h b F) as total_image.
  pose proof (unfold_family_map h b F) as map_image.
  destruct F as [v s G|w]; cbn [unfold_fam] in total_image, map_image;
    unfold unfold_pair, comma_pair; cbn beta iota zeta delta [pT pS fst_ snd_ unfold_fam].
  all: rewrite <- total_image, <- map_image.
  all: apply (f_equal4 Pair).
  all: repeat progress (rewrite ?unfold_gencoh, ?unfold_eqT, ?unfold_arrv, ?unfold_thenm,
    ?unfold_wk, ?unfold_comma_beta, ?unfold_comma_lft, ?unfold_comma_gen, ?unfold_pull_part,
    ?unfold_maps_type; cbn [unfold_args unfold_ctx map];
    fold (unfold_tm h b) (unfold_ty h b)).
  all: fold (unfold_args h b); rewrite ?unfold_part_of.
  all: try reflexivity; now destruct v.
Qed.

Local Lemma unfold_reflT A t : U (reflT A t) = reflT (T A) (U t).
Proof. unfold reflT. now rewrite unfold_refl, unfold_last_gap, unfold_view. Qed.

Local Lemma unfold_pt_con d g A t C p args :
  U (con (ordinary_motive (ePt d g A t)) C p args) =
  con (ordinary_motive (ePt d g (T A) (U t))) (T C) (U p) (Args args).
Proof. reflexivity. Qed.

Local Lemma unfold_pt_conb d g A t C p :
  U (conb (ordinary_motive (ePt d g A t)) C p) =
  conb (ordinary_motive (ePt d g (T A) (U t))) (T C) (U p).
Proof. reflexivity. Qed.

Local Lemma unfold_path_con A t C p args :
  U (con (ordinary_motive (path_to A t)) C p args) =
  con (ordinary_motive (path_to (T A) (U t))) (T C) (U p) (Args args).
Proof.
  change (con (ordinary_motive (unfold_tel h b (path_to A t))) (T C) (U p) (Args args) =
    con (ordinary_motive (path_to (T A) (U t))) (T C) (U p) (Args args)).
  now rewrite unfold_path_to.
Qed.

Local Lemma unfold_path_conb A t C p :
  U (conb (ordinary_motive (path_from A t)) C p) =
  conb (ordinary_motive (path_from (T A) (U t))) (T C) (U p).
Proof.
  change (conb (ordinary_motive (unfold_tel h b (path_from A t))) (T C) (U p) =
    conb (ordinary_motive (path_from (T A) (U t))) (T C) (U p)).
  now rewrite unfold_path_from.
Qed.

Lemma unfold_transport n F H t :
  unfold_pair (transport n F H t) = transport n (F' F) (H' H) (U t).
Proof.
  induction n as [|n IH] in F, H, t |- *; [reflexivity|].
  assert (faces_image : rev (faces (H' H)) = map (unfold_face h b) (rev (faces H))).
  { destruct H. symmetry. apply map_rev. }
  cbn [transport]. rewrite faces_image.
  destruct (rev (faces H)) as [|[[k a] c] [|head tail]]; [reflexivity| |].
  - assert (input : nth 0 (inputs (H' H)) (var 0) = U (nth 0 (inputs H) (var 0))).
    { rewrite unfold_inputs. now destruct (inputs H). }
    cbn [map unfold_face]. rewrite input, unfold_place_output.
    destruct F as [[|] s G|w]; apply unfold_comma_pair.
  - cbn [map unfold_face]. cbv zeta.
    rewrite <- unfold_upto, <- unfold_ty_of.
    set (B := ty_of (upto n H)).
    set (Ta := transport n F (upto n H) a).
    set (Tb := transport n F (upto n H) c).
    set (Y := transport n (wk_fam 2 F) (view (wk_ty 2 B)) (var 1)).
    rewrite <- (IH F (upto n H) a), <- (IH F (upto n H) c).
    fold Ta Tb.
    assert (weakened : transport n (wk_fam 2 (F' F)) (view (wk_ty 2 (T B))) (var 1) = unfold_pair Y).
    { unfold Y. rewrite IH, unfold_wk_fam, unfold_view, unfold_wk_ty. reflexivity. }
    rewrite weakened.
    unfold unfold_pair at 1. cbn [pT pS fst_ snd_].
    rewrite unfold_eq_fst, unfold_eq_snd_over.
    apply (f_equal4 Pair); try reflexivity.
    + rewrite unfold_pt_con, unfold_eqT, unfold_reflT, unfold_wk_ty, unfold_wk.
      reflexivity.
    + rewrite unfold_pt_con, unfold_eq_snd, unfold_wk_pair.
      change (wk_tel2 (ePt true (gap_of H) B a)) with (ePt true (gap_of H) (wk_ty 2 B) (wk 2 a)).
      rewrite unfold_pt_con, unfold_path_con, unfold_path_conb.
      cbn [unfold_args map].
      rewrite unfold_pt_conb, unfold_pt_con.
      rewrite !unfold_eqT, !unfold_eq_fst, !unfold_wk_ty, !unfold_wk, !unfold_reflT.
      rewrite unfold_ren_ty, unfold_moved, unfold_under1.
      unfold ty_at. rewrite unfold_instantiate_ty. cbn [unfold_args map].
      rewrite ?unfold_refl, ?unfold_view, ?unfold_ren_ty, ?unfold_eqT, ?unfold_wk_ty, ?unfold_wk. reflexivity.
Qed.

Lemma unfold_cell_transport es : not_var b ->
  unfold_pair (cell_transport es) = cell_transport (unfold_entries h b es).
Proof.
  intros nonvariable. unfold cell_transport. rewrite unfold_declared.
  destruct (declared es) as [[A rs] o].
  rewrite unfold_transport, unfold_target_fam by exact nonvariable.
  now rewrite <- unfold_view, unfold_dim.
Qed.
End Transport.
