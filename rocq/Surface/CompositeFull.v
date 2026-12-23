From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Subst GraySupport GraySupportFacts StrictCell StrictComplex StrictFaces StrictReach Surface.Words Surface.Composites Surface.CompositeSide.
Import ListNotations.

(* The generic composite uses every variable of its glued disks. So Gray.CcV accepts a cell from it to
   any cell of its type with the same support, such as the composite itself: that is the
   side condition of the composite of cells of type ≡ one dimension up
   (Core/SortedComposites.v). *)
Section Full.
Context {K : Type}.
Local Abbreviation glued := (@glued K).
Local Abbreviation id := (fun i : nat => i).

Ltac name_one k p i := let r := fresh "r" in let n := fresh "name" in
  pose proof (right_spec k p i) as n; set (r := right_variable k p i) in *; clearbody r.
Ltac names := unfold within, pair in *; repeat match goal with
  | |- context [right_variable ?k ?p ?i] => name_one k p i
  | H : context [right_variable ?k ?p ?i] |- _ => name_one k p i end.

Lemma glued_full k p q X : k < p -> k < q -> p = S k \/ q = S k -> 2 <= Nat.max p q ->
  (forall w, low k p q (Nat.max p q) w \/ top_cells k p q w -> In w X) -> variable_full (glued k p q) (down (glued k p q) X) = true.
Proof.
  intros lt lt' thin big has. unfold variable_full. apply forallb_forall. intros v here. apply in_seq in here as [_ small].
  assert (small' : v < len (glued k p q)) by (unfold Words.glued in *; rewrite glued_len in *; lia). clear small.
  assert (cell : forall w, low k p q (Nat.max p q) w \/ top_cells k p q w -> In v w -> uses_variable v (down (glued k p q) X) = true).
  { intros w inside at_. apply uses_variable_spec. exists w. split; [now apply down_contains, has|exact at_]. }
  assert (object : In v (objects (glued k p q)) -> existsb (Nat.eqb v) (objects (glued k p q)) = true) by (intros o; apply existsb_exists; exists v; split; [exact o|apply Nat.eqb_refl]).
  rewrite glued_objects in * by exact lt. apply orb_true_iff.
  destruct (variable_cases k p q v lt ltac:(lia) small') as (n & e & where_).
  destruct (Nat.eq_dec n 0) as [->|pos].
  { left. apply object. destruct (Nat.eqb_spec k 0) as [->|ne]; [rewrite (proj2 (Nat.eqb_neq q 0)) by lia|]; cbn [In]; destruct where_ as [[w ->]|[w ->]]; names; lia. }
  right. destruct (Nat.eqb_spec k 0) as [->|ne].
  - assert (which : exists w, In v w /\ (n < Nat.max p q /\ e < 2 /\ pair p q (2 * n + e) w \/ n = Nat.max p q /\ e = 0 /\ pair p q (2 * n + e) w)).
    { destruct where_ as [[w ->]|[w ->]].
      - destruct (Nat.eq_dec q 1) as [one|no].
        + exists [2 * n + e; 2 * p + 2]. split; [now left|]. unfold pair, within in *. destruct (Nat.eq_dec n (Nat.max p q)); [right|left]; repeat split; try lia; left; auto.
        + assert (p = 1 /\ n = 1 /\ e = 0) as (-> & -> & ->) by (unfold within in w; lia). exists [2; 2 * 1 + (2 * 1 + 0)]. split; [now left|]. left. repeat split; try lia. right. auto.
      - rewrite name_high by lia. destruct (Nat.eq_dec p 1) as [one|no].
        + exists [2; 2 * p + (2 * n + e)]. split; [right; left; lia|]. unfold pair, within in *. destruct (Nat.eq_dec n (Nat.max p q)); [right|left]; repeat split; try lia; right; auto.
        + assert (q = 1 /\ n = 1 /\ e = 0) as (-> & -> & ->) by (unfold within in w; lia). exists [2 * 1 + 0; 2 * p + 2]. split; [right; left; lia|]. left. repeat split; try lia. left. auto. }
    destruct which as (w & at_ & [(l & two & pr)|(-> & -> & pr)]); apply (cell w); auto.
    + left. exists n, e. repeat split; auto; lia.
    + right. unfold top_cells. cbn [Nat.eqb]. now rewrite Nat.add_0_r in pr.
  - destruct (Nat.eq_dec v (2 * k + 1)) as [->|away].
    + set (w := [2 * S k]). assert (inside : low k p q (Nat.max p q) w \/ top_cells k p q w).
      { unfold low, top_cells. rewrite (proj2 (Nat.eqb_neq k 0) ne). destruct (Nat.eq_dec (S k) (Nat.max p q)) as [eq|no].
        - right. exists (2 * S k). split; [reflexivity|]. rewrite <- eq. unfold surviving. split; [exists 0; left; unfold within; lia|]. rewrite name_high by lia. lia.
        - left. exists (S k), 0. repeat split; try lia. exists (2 * S k). split; [reflexivity|]. split; [lia|]. left. unfold within. lia. }
      apply uses_variable_spec. exists [2 * k + 1]. split; [|now left]. apply down_paths. exists w, 1. split; [now apply has|].
      split; [rewrite glued_tensor by assumption; lia|]. econstructor; [|constructor]. unfold face_step, w. cbn [tuple_faces]. apply in_app_iff. left.
      rewrite entry_faces_exact by now apply glued_invariant. apply in_app_iff. right. unfold coordinate_face.
      replace (2 * S k) with (2 * S k + 0) by lia. rewrite lookup_first by (unfold within; lia). destruct k as [|k]; [lia|]. now left.
    + assert (which : n < Nat.max p q \/ n = Nat.max p q /\ e = 0) by (destruct where_ as [[w _]|[w _]]; unfold within in w; lia).
      apply (cell [v]); [|now left]. unfold low, top_cells. rewrite (proj2 (Nat.eqb_neq k 0) ne). destruct which as [less|[-> ->]].
      * left. exists n, e. repeat split; try lia. exists v. auto.
      * right. exists v. split; [reflexivity|]. unfold surviving. split; [now exists 0|]. lia.
Qed.

Theorem composite_full fuel k p q (B : Ty K) t u s : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> composite_type fuel k p q = arr B t u ->
  sub_len K s = len (glued k p q) -> (forall i, i < len (glued k p q) -> sub_lookup K s i = var i) ->
  let c := coh (glued k p q) (arr B t u) s in gray_coherence (glued k p q) (arr B t u) c c = true.
Proof.
  intros lt lt' thin enough eq L vals c. pose proof (composite_ends (K := K) fuel k p q lt lt' thin enough) as ends. rewrite eq in ends.
  assert (n : len (glued k p q) = 2 * p + 1 + 2 * (q - k)) by apply glued_len.
  assert (ends_ : ends_ok (glued k p q) (arr B t u) = true).
  { unfold ends_ok. rewrite ends. cbn zeta. rewrite glued_objects by exact lt.
    destruct (Nat.eqb_spec k 0) as [->|ne]; [rewrite (proj2 (Nat.eqb_neq q 0)) by lia|]; cbn [hd last var_at Nat.eqb andb].
    + rewrite name_high by lia. apply Nat.eqb_eq. lia.
    + rewrite name_low by lia. reflexivity. }
  unfold gray_coherence. rewrite coherence_case_one_full, ends_. cbn [andb]. apply andb_true_iff. split; [apply support_eqb_spec; tauto|].
  assert (image : forall w, In w (image_support (sub_tops s) (top_chain (homs (glued k p q)))) <-> top_cells k p q w).
  { intros w. rewrite (image_rename_in s id _ (len (glued k p q))); [|exact vals|lia|].
    - rewrite <- (top_at (K := K)) by assumption. split; [intros (x & here & ->); now rewrite map_id|intros here; exists w; now rewrite map_id].
    - intros x here. apply (top_at (K := K)) in here; auto. rewrite n. now apply top_bounded in here. }
  destruct (Nat.le_gt_cases 2 (Nat.max p q)) as [big|small].
  - apply glued_full; auto. destruct (composite_supports (K := K) fuel k p q B t u lt lt' thin enough big eq) as (sa & st & su).
    destruct (composite_sided (K := K) fuel k p q B t u lt lt' thin enough big eq sa st su) as [_ no].
    pose proof (dim_composite (K := K) fuel k p q lt lt' enough) as d. rewrite eq in d. destruct B as [|C a b]; [cbn in d; lia|].
    intros w here. unfold term_support. apply in_app_iff. destruct here as [here|here].
    + right. change (type_support (arr (arr C a b) t u)) with (type_support (arr C a b) ++ top_support t ++ top_support u). rewrite !in_app_iff, sa, st, su. now apply (low_step k p q).
    + left. unfold c. cbn [top_support]. fold (top_support (K := K)). cbn [type_support] in no |- *. rewrite no. now apply image.
  - assert (k = 0 /\ p = 1 /\ q = 1) as (-> & -> & ->) by lia. destruct fuel as [|fuel]; [lia|]. injection eq as <- <- <-.
    assert (cell : In [2; 4] (down (glued 0 1 1) (term_support c (arr star (var 0) (var (right_variable 0 1 1)))))) by (apply down_contains, in_app_iff; left; apply image; left; auto).
    unfold variable_full. apply forallb_forall. intros v here. apply in_seq in here as [_ below]. rewrite n in below. cbn in below.
    destruct v as [|[|[|[|[|v]]]]]; try reflexivity; [..|lia]; apply orb_true_iff; right; apply uses_variable_spec; exists [2; 4]; (split; [exact cell|cbn; auto]).
Qed.
End Full.
