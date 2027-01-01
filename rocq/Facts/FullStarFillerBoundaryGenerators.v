(* Reading both dependent components of the filler classifier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryShape FullStarFillerClassifierFormation
  FullStarFillers GeneratorRenaming RenamingSound RuleWidths SourceSubstitution StructurePairInstantiation StructurePairSubstitution Substitution
  TransportFamilyRestriction TypedSliceProjectionSources.
Import ListNotations.

Lemma two_part_comparison_generators_typed Σ Γ es entry L R :
  entry_size entry = 2 ->
  part_ty es entry 0 = eq_fst L R ->
  part_ty es entry 1 = eq_snd_over L R ->
  let n := length (sg_ctx es) in
  let J := Sg Last (entry :: es) in
  let q := gen J in let args := map q (rev (seq 0 n)) in let f := at_ args in
  let l := sub_pair f L in let r := sub_pair f R in
  derivable Σ (j_tm Γ (q 0) star) ->
  derivable Σ (j_tm Γ (q n) (eq_fst l r)) /\
  derivable Σ (j_tm Γ (q (S n)) (eq_snd l r (q n))).
Proof.
  intros entry_width first second n J q args f l r carrier_type.
  assert (shape : sg_ctx (entries J) = part_ty es entry 1 :: part_ty es entry 0 :: sg_ctx es).
  { change (map (part_ty es entry) (rev (seq 0 (entry_size entry))) ++ sg_ctx es =
      part_ty es entry 1 :: part_ty es entry 0 :: sg_ctx es).
    now rewrite entry_width. }
  assert (size : sg_size J = 2+n).
  { unfold J. change (entry_size entry + total entry_size es = 2+n).
    now rewrite <- sg_ctx_length, entry_width. }
  split; apply TypedSliceProjectionSources.typed_generator_from_typed_object; try exact carrier_type;
    rewrite size; try lia.
  - replace (2+n - 1 - n) with 1 by lia. rewrite shape.
    change ((part_ty es entry 0)[^ args] = eq_fst l r).
    unfold l, r, f. now rewrite first, eq_fst_substitution.
  - replace (2+n - 1 - S n) with 0 by lia. rewrite shape, seq_S, rev_app_distr.
    cbn [rev app map Nat.add].
    change ((part_ty es entry 1)[^ (q n :: args)] = eq_snd l r (q n)).
    unfold l, r, f. now rewrite second, instantiate_eq_snd_over.
Qed.

Lemma filler_boundary_generators_typed Σ Γ es v s G W X a b left right :
  length G = fib_size ->
  length (sg_ctx es) = 3 ->
  let F := Fam v s G in
  let J := Sg Last (filler_boundary_entry v s G W X a b left right :: es) in
  let q := gen J in let f := at_ [q 2;q 1;q 0] in
  let l := sub_pair f (filler_lift_pair F W X a b left) in
  let r := sub_pair f (filler_lift_pair F W X a b right) in
  derivable Σ (j_tm Γ (q 0) star) ->
  derivable Σ (j_tm Γ (q 3) (eq_fst l r)) /\
  derivable Σ (j_tm Γ (q 4) (eq_snd l r (q 3))).
Proof.
  intros width prefix F J q f l r carrier_type.
  set (entry := filler_boundary_entry v s G W X a b left right).
  assert (entry_width : entry_size entry = 2) by (unfold entry, filler_boundary_entry; destruct v; reflexivity).
  pose proof (filler_boundary_parts es v s G W X a b left right width) as parts.
  cbv zeta in parts. fold F entry in parts.
  pose proof (f_equal fst parts) as first.
  pose proof (f_equal snd parts) as second.
  cbn [fst snd] in first, second.
  pose proof (two_part_comparison_generators_typed Σ Γ es entry _ _ entry_width first second carrier_type)
    as typed. cbv zeta in typed. rewrite prefix in typed. exact typed.
Qed.

Theorem full_star_filler_boundary_generators_typed Σ Γ v s X G :
  definitions_ok Σ -> length G = fib_size -> derivable Σ (j_tm Γ X star) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  let Q := gen (full_star_fillers v s X G) in
  let F := Fam v s (map (wk 3) G) in
  let H := gen (wk_sg 3 (full_star_arrows X (Fam v s G))) in
  let W := var 2 in let h := var 1 in let X' := wk 3 X in
  let a := H 1 in let b := H 2 in
  let ah := thenm W (H 0) X' h a in let bh := thenm W (H 0) X' h b in
  let '(target, source, target_h, source_h) := match v with
    | Cocart => (b, a, bh, ah)
    | Cart => (a, b, ah, bh)
    end in
  let '(d, projection) := full_star_classifier_value (wk_sg 3 (full_star_arrows X (Fam v s G))) X' F in
  let restricted := restricted_family_map F W (H 0) X' h target source (Pair star star d projection) in
  let supplied := transport 1 F (view (cell To (gap_at s) (mapT W X') ah bh)) (var 0) in
  let f := at_ [Q 2;Q 1;Q 0] in
  let left := sub_pair f (filler_lift_pair F W X' target_h source_h restricted) in
  let right := sub_pair f (filler_lift_pair F W X' target_h source_h supplied) in
  derivable Σ (j_tm Γ (Q 3) (eq_fst left right)) /\
  derivable Σ (j_tm Γ (Q 4) (eq_snd left right (Q 3))).
Proof.
  intros checked width X_type family Q F H W h X' a b ah bh.
  pose proof (full_star_filler_classifier_formed Σ Γ X v s G checked width X_type family) as carrier_type.
  assert (width' : length (map (wk 3) G) = fib_size) by now rewrite length_map.
  set (prefix := full_star_filler_prefix X v s G).
  assert (prefix_width : length (sg_ctx prefix) = 3) by (rewrite sg_ctx_length; reflexivity).
  destruct (full_star_classifier_value (wk_sg 3 (full_star_arrows X (Fam v s G))) X' F)
    as [d projection] eqn:value.
  set (chosen := Pair star star d projection).
  set (supplied := transport 1 F (view (cell To (gap_at s) (mapT W X') ah bh)) (var 0)).
  set (make := fun variance target source target_h source_h =>
    Sg Last (filler_boundary_entry variance s (map (wk 3) G) W X' target_h source_h
      (restricted_family_map F W (H 0) X' h target source chosen) supplied :: prefix)).
  assert (shape : full_star_fillers v s X G = match v with
    | Cocart => make Cocart b a bh ah
    | Cart => make Cart a b ah bh
    end).
  { unfold full_star_fillers. cbv zeta.
    fold H W h X' a b ah bh prefix.
    change (wk_fam 3 (Fam v s G)) with F.
    rewrite value. destruct v; reflexivity. }
  unfold Q. rewrite shape in carrier_type |- *.
  destruct v; cbv beta iota zeta.
  - exact (filler_boundary_generators_typed Σ Γ prefix Cocart s (map (wk 3) G) W X' bh ah
      (restricted_family_map F W (H 0) X' h b a chosen) supplied width' prefix_width carrier_type).
  - exact (filler_boundary_generators_typed Σ Γ prefix Cart s (map (wk 3) G) W X' ah bh
      (restricted_family_map F W (H 0) X' h a b chosen) supplied width' prefix_width carrier_type).
Qed.
