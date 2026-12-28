(* The supports of 1_x, 1 ; f and f ; 1 in the Gray side condition, in every
   dimension. Both composites have the support of f, so f ≡ 1 ; f and f ; 1 ≡ f
   are coherences of the coherence case. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts DesArity DesIdentity DesComposition DesUnits StrictReach StrictHomIndex StrictRowAttachment StrictTensorRows StrictSubstitution.
Import ListNotations.

Section Laws.
Context {K : Type}.
Local Notation C n := (composition_context (K:=K) n).

Lemma identity_case n : coherence_case (disk (K:=K) (S n)) (disk_ty (K:=K) (S n)) (term_support (var (S n + S n)) (disk_ty (K:=K) (S n))) (term_support (var (S n + S n)) (disk_ty (K:=K) (S n))) = true.
Proof.
  rewrite coherence_case_one_full. unfold ends_ok. rewrite disk_endpoints, disk_objects. cbn [var_at hd last Nat.eqb andb]. apply andb_true_iff. split; [apply support_eqb_spec; tauto|].
  unfold variable_full. apply forallb_forall. intros i present. apply in_seq in present as [_ upper]. rewrite disk_len, Nat.max_r in upper by lia.
  apply orb_true_iff. rewrite disk_objects. destruct i as [|[|i]]; [now left|now left|right]. apply uses_variable_spec. exists [S (S i)]. split; [|now left].
  apply down_contains. unfold term_support. cbn [top_support]. destruct (Nat.eq_dec (S (S i)) (S n + S n)) as [->|different]; [now left|]. right. apply disk_type_support; lia.
Qed.
Lemma identity_top n bd (x : Tm K) : top_support (identity n bd x) = match n with 0 => [[]] | _ => [] end.
Proof.
  destruct n as [|n]; [reflexivity|]. unfold identity. cbn [top_support]. pose proof (identity_case n) as full. unfold term_support in full. cbn [top_support] in full. cbn [disk_ty] in *. rewrite full. reflexivity.
Qed.

Lemma composition_entries n v A : In (v, A) (entries (C n)) -> In (v, A) (entries (K:=K) (disk (S n))) \/ (v = 3 + (n + n) /\ A = disk_ty n) \/ (v = 4 + (n + n) /\ A = arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n)))).
Proof.
  unfold composition_context. cbn [entries]. rewrite !in_app_iff. intros [[a|[[= <- <-]|[]]]|[[= <- <-]|[]]]; [now left|right; left|right; right]; (split; [|reflexivity]); cbn [len]; rewrite disk_len; lia.
Qed.
Lemma composition_faces n v w : In w (tuple_faces (cells (C n)) [v]) -> exists i, w = [i] /\ i < v.
Proof.
  cbn [tuple_faces map]. rewrite app_nil_r, in_map_iff. intros (i & <- & found). exists i. split; [reflexivity|]. unfold entry_faces in found.
  destruct (find _ _) as [c|] eqn:e; [|contradiction]. apply find_some in e as [present same]. apply Nat.eqb_eq in same.
  destruct (Nat.eqb_spec (hom_dim c) 0) as [|high]; [contradiction|]. unfold cells in present. apply in_flat_map in present as ([v' A] & listed & made).
  assert (shape : (exists j, A = disk_ty j /\ (v' = j + j \/ v' = S (j + j) \/ v' = 3 + (j + j))) \/ (v' = 4 + (n + n) /\ A = arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n))))).
  { destruct (composition_entries n v' A listed) as [a|[[-> ->]|[-> ->]]]; [left; destruct (disk_entries _ _ _ a) as (j & -> & p); exists j; split; [reflexivity|tauto]|left; exists n; auto|now right]. }
  unfold entry_cell in made. destruct (endpoints A) as [[s [b| | |]]|] eqn:ends_; try contradiction.
  destruct (position b _); [|contradiction]. destruct (cell_boundary A) as [p q] eqn:ends. destruct made as [<-|[]]. cbn [level hom_dim cell_src cell_tgt] in *. subst v'.
  destruct shape as [(j & -> & place)|[-> ->]].
  - destruct j as [|[|j]]; cbn in ends; try (injection ends as <- <-); [now cbn in high|now cbn in high|]. cbn in found. lia.
  - destruct n as [|n]; cbn in ends; injection ends as <- <-; [now cbn in high|]. cbn in found. lia.
Qed.
Lemma composition_down n X w b : (forall x, In x X -> exists i, x = [i] /\ i < b) -> In w (down (C n) X) -> exists i, w = [i] /\ i < b.
Proof.
  intros below. rewrite down_paths. intros (x & steps & start & _ & path). apply below in start. revert start. induction path; [auto|].
  intros (i & -> & le). apply IHpath. unfold face_step in *. match goal with H : In _ (tuple_faces _ [i]) |- _ => destruct (composition_faces _ _ _ H) as (j & -> & lt) end. exists j. split; [reflexivity|lia].
Qed.
Lemma composition_ends_differ n : coherence_case (C (S n)) (disk_ty (K:=K) (S n)) ([[S n + S n]] ++ type_support (disk_ty (K:=K) (S n))) ([[3 + (S n + S n)]] ++ type_support (disk_ty (K:=K) (S n))) = false.
Proof.
  destruct (coherence_case _ _ _ _) eqn:e; [|reflexivity]. rewrite coherence_case_one_full in e. apply andb_true_iff in e as [_ e]. apply andb_true_iff in e as [e _].
  exfalso. pose proof (proj1 (support_eqb_spec _ _) e [3 + (S n + S n)]) as [_ same]. specialize (same ltac:(apply down_contains; now left)).
  apply (composition_down _ _ _ (3 + (S n + S n))) in same; [destruct same as (i & [= <-] & lt); lia|]. intros x [<-|found]; [eexists; split; [reflexivity|lia]|].
  destruct (type_support_below _ _ found) as (i & -> & lt). exists i. split; [reflexivity|lia].
Qed.
Lemma composition_top_chain n : top_chain (homs (C (S n))) = [[2 + (S n + S n)]; [4 + (S n + S n)]].
Proof.
  unfold top_chain. rewrite <- chain_at_top, composition_height, composition_homs, chain_single_hom, composition_row_formula. unfold composition_levels.
  destruct (Nat.ltb_spec (S n) n); [lia|]. destruct (Nat.eqb_spec (S n) n); [lia|]. rewrite Nat.eqb_refl.
  replace (4 + (n + n)) with (2 + (S n + S n)) by lia. now replace (6 + (n + n)) with (4 + (S n + S n)) by lia.
Qed.
Lemma tops_len (s : Sub K) : length (sub_tops s) = sub_len K s.
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_tops sub_len]. rewrite length_app, IH. cbn. lia. Qed.
Lemma composition_image n (bd : Sub K) x y p z q : sub_len K bd = n + n ->
  let tops := sub_tops (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd x) y) p) z) q) in
  nth (2 + (n + n)) tops [] = top_support p /\ nth (4 + (n + n)) tops [] = top_support q.
Proof.
  intros l tops. unfold tops. cbn [sub_tops]. pose proof (tops_len bd) as e. rewrite l in e. rewrite <- !app_assoc. cbn [app].
  split; rewrite app_nth2 by lia; rewrite e; [replace (2 + (n + n) - (n + n)) with 2 by lia|replace (4 + (n + n) - (n + n)) with 4 by lia]; reflexivity.
Qed.
Lemma composition_top n bd x y p z q : sub_len K bd = n + n -> top_support (composition n bd x y p z q) =
  match n with 0 => product_support (top_support p) (top_support q) | _ => top_support p ++ top_support q end.
Proof.
  intros l. destruct (composition_image n bd x y p z q l) as [a b]. unfold composition. cbn [top_support]. set (tops := sub_tops _) in *.
  assert (image : forall m, n = S m -> image_support tops (top_chain (homs (C n))) = top_support p ++ top_support q).
  { intros m ->. rewrite composition_top_chain. unfold image_support. cbn [flat_map image_tuple]. rewrite a, b, !product_right_unit. now rewrite app_nil_r. }
  destruct n as [|n].
  - unfold image_support. change (top_chain (homs (C 0))) with [[2; 4]]. cbn [disk_ty flat_map image_tuple]. cbn [Nat.add] in a, b. rewrite a, b, product_right_unit. apply app_nil_r.
  - specialize (image n eq_refl). change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) at 1. cbv iota.
    change (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) with (disk_ty (K:=K) (S n)). cbn [top_support]. rewrite composition_ends_differ. exact image.
Qed.
Theorem right_unit_top n bd x y p z b' w v : sub_len K bd = n + n -> top_support p = [[v]] -> top_support (composition n bd x y p z (identity n b' w)) = [[v]].
Proof. intros l e. rewrite composition_top, identity_top, e by exact l. now destruct n. Qed.
Theorem left_unit_top n bd x y q z b' w v : sub_len K bd = n + n -> top_support q = [[v]] -> top_support (composition n bd x y (identity n b' w) z q) = [[v]].
Proof. intros l e. rewrite composition_top, identity_top, e by exact l. now destruct n. Qed.
End Laws.
