(* The list former and planar substitution (Core/Multimap.v): their rows fall, and typed
   types are calm when a map may have several inputs.

   A cell in a middle gap of a map has a list as its source, and refl of such a cell keeps
   that list in its index. Every list has rank 1, so the bound [cap] of
   Core/RuleDecidable.v is 1 where these heads occur (Core/KernelDecidable.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.Multimap Core.CheckerComplete Core.RuleDecidable.
Import ListNotations.

(* Typed types are calm when a source with two inputs or more has rank at most cap. *)
Section Wide.
Context {K : Type} (T : table K) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis wide : forall t, 2 <= width K T t -> low_list bonus cap weight t.
Lemma wide_calm_at G A : ok_ty K T G A -> calm bonus cap weight A /\ (forall g, gap_ok (width K T) A (S (S g)) = true -> Forall (low_list bonus cap weight) (mid_srcs_at true A)).
Proof.
  revert G. induction A as [|B IH t u g'|B IH t u]; intros G d.
  - split; [constructor|intros; constructor].
  - assert (dB : ok_ty K T G B) by (inversion d; assumption).
    assert (gB : forall g0, g' = S (S g0) -> gap_ok (width K T) B g' = true) by (intros g0 ->; inversion d; assumption).
    destruct (IH G dB) as [l0 l1]. split.
    + unfold calm. cbn [mid_srcs_at]. destruct g' as [|[|g0]]; [exact l0|exact l0|]. exact (l1 g0 (gB g0 eq_refl)).
    + intros g e. destruct B as [|B0 t0 u0 g0|B0 t0 u0].
      * cbn [gap_ok] in e. apply Nat.leb_le in e. cbn [mid_srcs_at]. constructor; [apply wide; lia|constructor].
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
  - assert (dB : ok_ty K T G B) by (inversion d; assumption). destruct (IH G dB) as [l0 l1]. split; [exact l0|]. intros g e. discriminate.
Qed.
Definition wide_calm G A (d : ok_ty K T G A) : calm bonus cap weight A := proj1 (wide_calm_at G A d).
End Wide.

(* The rows of the list former fall. The arity and the result of planar substitution hold
   lists, so its bonus is one more. *)
Section Rows.
Context {K : Type} (mm : mm_name -> K) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis flat : forall n, bonus (mm (mm_list n)) = 0.
Hypothesis flat_nil : bonus (mm mm_nil) = 0.
Hypothesis none : forall m ix a b, weight (mm m) ix a b = 0.
Hypothesis over_lists : forall a b c, 1 <= bonus (mm (mm_psub a b c)).
Lemma h_sub_rev vs : h_sub bonus cap weight (sub_rev (K := K) vs) = 0.
Proof. induction vs as [|v vs IH]; simpl; [reflexivity|]. now rewrite IH. Qed.
Lemma h_stars_ n : h_ctx bonus cap weight (stars (K := K) n) = 0.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. now rewrite IH. Qed.
Lemma h_objlist vs : h_tm bonus cap weight (objlist mm vs) <= 1.
Proof.
  unfold objlist. destruct vs as [|v [|w vs]]; simpl; rewrite ?flat, ?flat_nil, ?none; [lia|lia|].
  unfold sub_of. rewrite h_sub_rev. lia.
Qed.
Lemma h_hom vs z : h_ty bonus cap weight (mm_hom mm vs z) <= 1.
Proof. pose proof (h_objlist vs) as l. unfold mm_hom. change (Nat.max 0 (Nat.max (h_tm bonus cap weight (objlist mm vs)) 0) <= 1). lia. Qed.
Theorem lists_fall m ix r : mm_rows mm m ix = Some r -> falls_at bonus cap weight (mm m) ix r.
Proof.
  destruct (high_is bonus cap weight) as (h1 & _ & h3 & _). unfold falls_at. rewrite h1, h3. unfold rank.
  destruct m as [n| |a b c], ix; try discriminate; intros [= <-]; cbn [arity result premises h_data size].
  - pose proof (h_stars_ (S (S n))) as z. simpl in z |- *. repeat split; [lia|lia|constructor].
  - cbn. repeat split; [lia|lia|constructor].
  - pose proof (over_lists a b c) as l0. pose proof (h_stars_ (psub_objects a b c)) as l1.
    pose proof (h_hom (psub_L1 a ++ [a] ++ psub_L2 a c) (psub_Z a b c)) as l2. pose proof (h_hom (psub_Phi a b c) a) as l3.
    split; [|split; [|constructor]].
    + change (Nat.max (Nat.max (h_ctx bonus cap weight (stars (psub_objects a b c))) (h_ty bonus cap weight (psub_f_ty mm a b c))) (h_ty bonus cap weight (psub_g_ty mm a b c)) < bonus (mm (mm_psub a b c)) + S (weight (mm (mm_psub a b c)) d_nil 0 0)).
      unfold psub_f_ty, psub_g_ty. lia.
    + eapply Nat.le_lt_trans; [apply h_hom|]. cbn. lia.
Qed.
End Rows.
