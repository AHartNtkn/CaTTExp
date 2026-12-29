(* Displayed pairs and their transport commute with opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import ConeHeadBounds NamedHeadBounds OperationHeadBounds OperationHeadTraversal
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds RecordedSourceMapHeadBounds RenamingSyntax
  SignatureOverCellPartsSubstitution StructurePairSubstitution StructureSourceMapHeadBounds
  UnfoldingCell UnfoldingHeadBounds UnfoldingHom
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

(* Only these four fibration projections enter [comma_pair]. The other
   positions can be filled with [E] to give the substitution lemma its width. *)
Local Definition comma_data (E p a c : tm) := [E; E; E; E; c; a; p; E].

Local Definition comma_family v s E p a c := Fam v s (comma_data E p a c).

Local Lemma comma_pair_readouts F X Y k t u r :
  comma_pair F X Y k t u r =
  let '(v, s, G) := match F with Fam v s G => (v, s, G) | Val _ => (Cocart, After, []) end in
  comma_pair (comma_family v s (fam_total F) (fam_map F) (part_of G 2) (part_of G 3)) X Y k t u r.
Proof. destruct F; reflexivity. Qed.

Local Lemma unfold_sub_pair f a :
  unfold_pair (sub_pair f a) = sub_pair (fun i => U (f i)) (unfold_pair a).
Proof.
  unfold sub_pair, unfold_pair. cbn [pT pS fst_ snd_].
  rewrite unfold_sub_ty, !unfold_sub_tm.
  f_equal. apply (Logic.proj1 (unfold_substitution h b)).
  now apply UnfoldingSubstitution.unfold_under.
Qed.

Local Lemma sub_pair_ext f g a :
  (forall i, f i = g i) -> sub_pair f a = sub_pair g a.
Proof.
  intro agreement. unfold sub_pair. f_equal.
  - now apply sub_ty_ext.
  - apply sub_ty_ext. intro i. unfold up_sub. now rewrite agreement.
  - exact (f_equal (fun A => snd (base_type A)) (sub_ty_ext (maps [] (fst_ a)) f g agreement)).
  - exact (f_equal (fun A => snd (base_type A)) (sub_ty_ext (maps [] (snd_ a)) f g agreement)).
Qed.

Local Definition comma_pair_template v s k :=
  comma_pair (comma_family v s (var 0) (var 1) (var 2) (var 3))
    (var 4) (var 5) k (var 6) (var 7) (var 8).

Local Lemma bounded_comma_template v s :
  signature_head_bound (comma_sg v s (var 0) (var 5) (var 1)) <= h.
Proof.
  unfold comma_sg. apply bounded_sig.
  - destruct v, s; do 4 (constructor; [apply Nat.le_0_l|]); constructor.
  - repeat constructor; apply bounded_var.
Qed.

Local Ltac comma_template_bounds :=
  repeat match goal with
  | known : ?P |- ?P => exact known
  | |- Forall _ [] => constructor
  | |- Forall _ (_ :: _) => constructor
  | |- bounded_types _ [] => constructor
  | |- bounded_types _ (_ :: _) => constructor
  | |- bounded_terms _ [] => constructor
  | |- bounded_terms _ (_ :: _) => constructor
  | |- _ /\ _ => split
  | |- type_head_bound star <= _ => apply Nat.le_0_l
  | |- type_head_bound (maps _ _) <= _ => apply bounded_maps
  | |- type_head_bound (cell _ _ _ _ _) <= _ => apply bounded_cell
  | |- type_head_bound (eqT _ _ _) <= _ => apply bounded_eqT
  | |- type_head_bound (arrv _ _ _ _ _ _) <= _ => unfold arrv, cellT
  | |- type_head_bound (match ?v with Cocart => _ | Cart => _ end) <= _ => destruct v
  | |- term_head_bound (var _) <= _ => apply bounded_var
  | |- term_head_bound (gencoh _ _ _) <= _ => apply bounded_gencoh
  | |- term_head_bound (gen _ _) <= _ => apply bounded_gen
  | |- term_head_bound (lft _ _ _) <= _ => apply bounded_lift
  | |- term_head_bound (wk _ _) <= _ => apply rename_term_head_bound
  | |- term_head_bound (thenm _ _ _ _ _) <= _ => apply bounded_thenm
  | |- term_head_bound (cone_beta _ _ _) <= _ =>
      apply bounded_cone_beta;
      [exact (source_map_head_bounds_from_structures structured_source_maps_head_bounded)| |]
  | |- signature_head_bound (pull_sg _ _ _ _ _) <= _ => apply bounded_pull_sg
  | |- signature_head_bound (comma_sg _ _ _ _ _) <= _ => apply bounded_comma_template
  end.

Local Lemma comma_template_primary v s k :
  type_head_bound (pT (comma_pair_template v s k)) <= h.
Proof.
  cbn [comma_pair_template comma_family comma_data comma_pair pT fam_total fam_map part_of nth Nat.sub].
  comma_template_bounds.
Qed.

Local Lemma comma_template_secondary v s k :
  type_head_bound (pS (comma_pair_template v s k)) <= h.
Proof.
  cbn [comma_pair_template comma_family comma_data comma_pair pS fam_total fam_map part_of nth Nat.sub].
  comma_template_bounds.
Qed.

Local Lemma comma_template_lift v s k :
  term_head_bound (fst_ (comma_pair_template v s k)) <= h.
Proof.
  cbn [comma_pair_template comma_family comma_data comma_pair fst_ fam_total fam_map part_of nth Nat.sub].
  comma_template_bounds.
Qed.

Local Lemma comma_template_comparison v s k :
  term_head_bound (snd_ (comma_pair_template v s k)) <= h.
Proof.
  cbn [comma_pair_template comma_family comma_data comma_pair snd_ fam_total fam_map part_of nth Nat.sub].
  apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - lazymatch goal with
    | |- context [lft _ ?sigma 0] =>
      assert (arguments : bounded_terms h sigma) by comma_template_bounds
    end.
    comma_template_bounds.
Qed.

Local Lemma comma_pair_template_fixed v s k :
  unfold_pair (comma_pair_template v s k) = comma_pair_template v s k.
Proof.
  pose proof (Logic.proj1 (unfold_head_bounded_syntax h b)) as fixed_ty.
  pose proof (Logic.proj1 (Logic.proj2 (unfold_head_bounded_syntax h b))) as fixed_tm.
  unfold unfold_pair.
  rewrite (fixed_ty _ (comma_template_primary v s k)), (fixed_ty _ (comma_template_secondary v s k)).
  rewrite (fixed_tm _ (comma_template_lift v s k)), (fixed_tm _ (comma_template_comparison v s k)).
  now destruct (comma_pair_template v s k).
Qed.

Local Lemma instantiate_comma_pair_template v s k E p a c X Y t u r :
  sub_pair (at_ [E; p; a; c; X; Y; t; u; r]) (comma_pair_template v s k) =
  comma_pair (comma_family v s E p a c) X Y k t u r.
Proof.
  exact (SignatureOverCellPartsSubstitution.comma_pair_substitution
    (at_ [E; p; a; c; X; Y; t; u; r]) v s (comma_data (var 0) (var 1) (var 2) (var 3))
    (var 4) (var 5) k (var 6) (var 7) (var 8) eq_refl).
Qed.

Local Lemma unfold_comma_family_pair v s k E p a c X Y t u r :
  unfold_pair (comma_pair (comma_family v s E p a c) X Y k t u r) =
  comma_pair (comma_family v s (U E) (U p) (U a) (U c)) (U X) (U Y) k (U t) (U u) (U r).
Proof.
  rewrite <- instantiate_comma_pair_template at 1.
  rewrite unfold_sub_pair, comma_pair_template_fixed.
  rewrite <- (instantiate_comma_pair_template v s k (U E) (U p) (U a) (U c) (U X) (U Y) (U t) (U u) (U r)).
  apply sub_pair_ext. apply unfold_at.
Qed.

Lemma unfold_comma_pair F X Y k t u r :
  unfold_pair (comma_pair F X Y k t u r) = comma_pair (F' F) (U X) (U Y) k (U t) (U u) (U r).
Proof.
  rewrite !comma_pair_readouts.
  pose proof (unfold_family_total h b F) as total_image.
  pose proof (unfold_family_map h b F) as map_image.
  destruct F as [v s G|w]; cbn [unfold_fam] in total_image, map_image;
    cbn beta iota zeta delta [unfold_fam].
  all: rewrite <- total_image, <- map_image.
  - change (unfold_pair (comma_pair (comma_family v s (fam_total (Fam v s G)) (fam_map (Fam v s G))
        (part_of G 2) (part_of G 3)) X Y k t u r) =
      comma_pair (comma_family v s (U (fam_total (Fam v s G))) (U (fam_map (Fam v s G)))
        (part_of (Args G) 2) (part_of (Args G) 3)) (U X) (U Y) k (U t) (U u) (U r)).
    rewrite <- !unfold_part_of. apply unfold_comma_family_pair.
  - apply unfold_comma_family_pair.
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
