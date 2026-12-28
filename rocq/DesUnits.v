(* The unary composite of the top cell of a disk, in the Gray side condition.
   Its type is the type of the top cell, so it is a coherence of the operation
   case, and its support is the support of that cell. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GrayBasis GraySupport GraySupportFacts DesArity DesIdentity DesComposition StrictReach StrictHomIndex StrictRowAttachment StrictTensorRows.
Import ListNotations.

Section Units.
Context {K : Type}.
Local Notation D n := (disk (K:=K) (S n)).

Lemma disk_homs n : homs (D n) = [hom_at (D n) 1].
Proof. rewrite homs_by_index, disk_objects. reflexivity. Qed.
Lemma disk_level_top n sign : disk_levels n sign n = [[2 + (n + n)]].
Proof. unfold disk_levels. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. Qed.
Lemma disk_height n : tensor_dim (homs (D n)) = n.
Proof.
  rewrite disk_homs. cbn [tensor_dim fold_right]. rewrite Nat.add_0_r. set (h := hom_at (D n) 1).
  assert (greatest : hom_rows h true n <> []) by (unfold h; rewrite disk_row_formula, disk_level_top; discriminate).
  assert (bound : n <= hom_height h).
  { destruct (Nat.lt_ge_cases (hom_height h) n) as [no|ok]; [|exact ok]. exfalso. apply greatest. unfold hom_rows. now rewrite piece_above. }
  assert (nonempty : hom_cells h <> []).
  { intros none. apply greatest. unfold hom_rows, piece. rewrite none. now destruct (Nat.eqb n (hom_height h)), (Nat.ltb n (hom_height h)). }
  destruct (max_height_present (hom_cells h) nonempty) as (c & present & grade). change (hom_dim c = hom_height h) in grade.
  assert (at_top : In [level c] (hom_rows h true (hom_height h))).
  { unfold hom_rows, piece. rewrite Nat.eqb_refl. apply in_map_iff. exists (level c). split; [reflexivity|].
    apply in_map_iff. exists c. split; [reflexivity|]. apply filter_In. split; [exact present|now apply Nat.eqb_eq]. }
  destruct (Nat.lt_ge_cases n (hom_height h)) as [above|ok]; [|lia]. unfold h at 1 in at_top. rewrite disk_row_formula in at_top. unfold disk_levels in at_top.
  destruct (Nat.ltb_spec (hom_height h) n); [lia|]. destruct (Nat.eqb_spec (hom_height h) n); [lia|]. contradiction.
Qed.
Lemma disk_lower n k : k <= n -> lower_chains k (homs (D n)) = type_support (disk_ty (K:=K) (S k)).
Proof.
  induction k as [|k IH]; intros bound; [reflexivity|]. cbn [lower_chains disk_ty type_support]. rewrite IH by lia.
  rewrite disk_homs, !chain_single_hom, !disk_row_formula. unfold disk_levels. destruct (Nat.ltb_spec k n); [|lia].
  cbn [type_support disk_ty]. replace (2+(k+k)+0) with (S k+S k) by lia. now replace (2+(k+k)+1) with (S (S k+S k)) by lia.
Qed.

(* x → y over the disk whose top cell is x → y *)
Theorem disk_top_side n : gray_side (D n) (disk_ty n) (var (n + n)) (var (S (n + n))) = true.
Proof.
  destruct n as [|n]; [reflexivity|]. apply orb_true_iff. right. change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) at 1. cbn [gray_operation].
  change (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) with (disk_ty (K:=K) (S n)). rewrite !andb_true_iff. split; [|split].
  - unfold ends_ok. rewrite disk_endpoints, disk_objects. reflexivity.
  - apply Nat.eqb_eq. rewrite disk_height. exact (disk_dim (K:=K) (S n)).
  - assert (formula : forall sign, GrayBasis.boundary sign (homs (D (S n))) = type_support (disk_ty (K:=K) (S n)) ++ [[2 + (n + n) + if sign then 1 else 0]]).
    { intros sign. unfold GrayBasis.boundary. rewrite disk_height, Nat.sub_1_r. cbn [Nat.pred]. rewrite disk_lower by lia.
      rewrite disk_homs, chain_single_hom, disk_row_formula. unfold disk_levels. now destruct (Nat.ltb_spec n (S n)); [|lia]. }
    change (S (n + S n)) with (S n + S n). rewrite !formula. replace (S n + S n) with (2 + (n + n)) by lia.
    replace (2 + (n + n) + 0) with (2 + (n + n)) by lia. replace (2 + (n + n) + 1) with (S (2 + (n + n))) by lia.
    split; apply support_eqb_spec; intros w; apply down_congr; intros x; unfold term_support; cbn [top_support]; rewrite !in_app_iff; tauto.
Qed.

(* Its support is the top cell alone: it is not a coherence of the coherence case *)
Lemma disk_entries n v A : In (v, A) (entries (K:=K) (disk n)) -> exists j, A = disk_ty j /\ (v = j + j \/ v = S (j + j)).
Proof.
  induction n as [|n IH]; cbn [disk entries len].
  - intros [[= <- <-]|[]]. exists 0. auto.
  - rewrite !in_app_iff. intros [[found|[[= <- <-]|[]]]|[[= <- <-]|[]]]; [auto|..]; rewrite disk_len; [exists n|exists (S n)]; (split; [reflexivity|lia]).
Qed.
Lemma disk_faces n v w : In w (tuple_faces (cells (K:=K) (disk n)) [v]) -> exists i, w = [i] /\ i < v.
Proof.
  cbn [tuple_faces map]. rewrite app_nil_r, in_map_iff. intros (i & <- & found). exists i. split; [reflexivity|]. unfold entry_faces in found.
  destruct (find _ _) as [c|] eqn:e; [|contradiction]. apply find_some in e as [present same]. apply Nat.eqb_eq in same.
  destruct (Nat.eqb_spec (hom_dim c) 0); [contradiction|]. unfold cells in present. apply in_flat_map in present as ([v' A] & listed & made).
  destruct (disk_entries n v' A listed) as (j & -> & place). unfold entry_cell in made. destruct (endpoints (disk_ty j)) as [[s [b| | |]]|]; try contradiction.
  destruct (position b _); [|contradiction]. destruct (cell_boundary (disk_ty j)) as [p q] eqn:ends. destruct made as [<-|[]]. cbn [level hom_dim cell_src cell_tgt] in *. subst v'.
  destruct j as [|[|j]]; cbn in ends; try (injection ends as <- <-).
  - now cbn in n0.
  - now cbn in n0.
  - cbn in found. lia.
Qed.
Lemma disk_down n X w b : (forall x, In x X -> exists i, x = [i] /\ i < b) -> In w (down (K:=K) (disk n) X) -> exists i, w = [i] /\ i < b.
Proof.
  intros below. rewrite down_paths. intros (x & steps & start & _ & path). apply below in start. revert start. induction path; [auto|].
  intros (i & -> & le). apply IHpath. unfold face_step in *. match goal with H : In _ (tuple_faces _ [i]) |- _ => destruct (disk_faces _ _ _ H) as (j & -> & lt) end. exists j. split; [reflexivity|lia].
Qed.
Lemma type_support_below n x : In x (type_support (disk_ty (K:=K) n)) -> exists i, x = [i] /\ i < n + n.
Proof.
  induction n as [|n IH]; [contradiction|]. destruct n as [|n]; [contradiction|].
  change (In x (type_support (disk_ty (K:=K) (S n)) ++ [[S n + S n]] ++ [[S (S n + S n)]]) -> exists i, x = [i] /\ i < S (S n) + S (S n)). rewrite !in_app_iff.
  intros [found|[[<-|[]]|[<-|[]]]]; [destruct (IH found) as (i & -> & lt)| |]; eexists; (split; [reflexivity|lia]).
Qed.
Lemma ends_differ n : coherence_case (D (S n)) (disk_ty (K:=K) (S n)) ([[S n + S n]] ++ type_support (disk_ty (K:=K) (S n))) ([[S (S n + S n)]] ++ type_support (disk_ty (K:=K) (S n))) = false.
Proof.
  destruct (coherence_case _ _ _ _) eqn:e; [|reflexivity]. rewrite coherence_case_one_full in e. apply andb_true_iff in e as [_ e]. apply andb_true_iff in e as [e _].
  exfalso. pose proof (proj1 (support_eqb_spec _ _) e [S (S n + S n)]) as [_ same]. specialize (same ltac:(apply down_contains; now left)).
  apply (disk_down _ _ _ (S (S n + S n))) in same; [destruct same as (i & [= <-] & lt); lia|]. intros x [<-|found]; [eexists; split; [reflexivity|lia]|].
  destruct (type_support_below _ _ found) as (i & -> & lt). exists i. split; [reflexivity|lia].
Qed.
Lemma disk_top_chain n : top_chain (homs (D n)) = [[S n + S n]].
Proof.
  unfold top_chain. rewrite <- chain_at_top, disk_height, disk_homs, chain_single_hom, disk_row_formula, disk_level_top. now replace (S n + S n) with (2 + (n + n)) by lia.
Qed.
Lemma tops_length n : length (sub_tops (id_sub_n K n)) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [id_sub_n sub_tops]. rewrite length_app, IH. cbn. lia. Qed.
Lemma tops_ids n i : i < n -> nth i (sub_tops (id_sub_n K n)) [] = [[i]].
Proof.
  induction n as [|n IH]; [lia|]. intros below. cbn [id_sub_n sub_tops]. destruct (Nat.eq_dec i n) as [->|other].
  - rewrite app_nth2; rewrite tops_length; [|lia]. now rewrite Nat.sub_diag.
  - rewrite app_nth1 by (rewrite tops_length; lia). apply IH. lia.
Qed.
Theorem unary_top n : top_support (coh (disk (K:=K) n) (disk_ty n) (id_sub_n K (S (n + n)))) = match n with 0 => [] | _ => [[n + n]] end.
Proof.
  destruct n as [|n]; [reflexivity|]. change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))). cbn [top_support].
  assert (image : image_support (sub_tops (id_sub_n K (S (S n + S n)))) (top_chain (homs (D n))) = [[S n + S n]]).
  { rewrite disk_top_chain. unfold image_support. cbn [flat_map image_tuple]. rewrite tops_ids by lia. reflexivity. }
  destruct n as [|n]; [reflexivity|]. change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) at 1.
  cbv iota. change (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) with (disk_ty (K:=K) (S n)). rewrite ends_differ. exact image.
Qed.
End Units.
