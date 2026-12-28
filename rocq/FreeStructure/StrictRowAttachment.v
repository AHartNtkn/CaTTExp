From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictCut StrictSigned
  StrictTensor StrictTensorMap StrictTensorRows.
Import ListNotations.

Lemma remove_first_split a X : In a X -> bag_eq X (a :: remove_first a X).
Proof.
  induction X as [|w X IH]; [contradiction|].
  cbn [In remove_first]. destruct (tuple_eq_dec w a) as [->|different]; [intros; reflexivity|].
  intros [same|found]; [contradiction|].
  transitivity (w :: a :: remove_first a X); [constructor; now apply IH|apply perm_swap].
Qed.

Lemma remove_first_forall (P : tuple -> Prop) w X :
  Forall P X -> Forall P (remove_first w X).
Proof.
  induction 1; [constructor|]. simpl. destruct (tuple_eq_dec x w); [assumption|now constructor].
Qed.

Section Attach.
Context {K : Type} (G : Ctx K).
Local Abbreviation B := (tensor_boundary G).
Local Abbreviation C := (tensor_complex G 0 0).
Local Abbreviation count := (count_occ tuple_eq_dec).

Definition attach_rows (W : rows) h old new f sign k :=
  if Nat.eqb k (S h) then W sign k ++ [f]
  else if sign && Nat.eqb k h then remove_first old (W sign k) ++ [new]
  else W sign k.

Lemma attach_at_new W h old new f sign :
  attach_rows W h old new f sign (S h) = W sign (S h) ++ [f].
Proof. unfold attach_rows. now rewrite Nat.eqb_refl. Qed.

Lemma attach_at_boundary W h old new f sign :
  attach_rows W h old new f sign h =
    if sign then remove_first old (W true h) ++ [new] else W false h.
Proof.
  unfold attach_rows. assert (different : Nat.eqb h (S h) = false) by (apply Nat.eqb_neq; lia).
  now rewrite different, Nat.eqb_refl; destruct sign.
Qed.

Lemma attach_elsewhere W h old new f sign k :
  k <> h -> k <> S h -> attach_rows W h old new f sign k = W sign k.
Proof.
  intros lower upper. unfold attach_rows.
  apply Nat.eqb_neq in lower, upper. now rewrite lower, upper, andb_false_r.
Qed.

Lemma boundary_replace side old new xs :
  In old xs -> B side old = B side new ->
  bag_eq (boundary_bag C side (remove_first old xs ++ [new])) (boundary_bag C side xs).
Proof.
  intros found same. transitivity (boundary_bag C side (old :: remove_first old xs)).
  - unfold boundary_bag. rewrite flat_map_app.
    cbn [flat_map tensor_complex boundary_piece]. rewrite app_nil_r, same.
    apply Permutation_app_comm.
  - apply bag_map_congr. symmetry. now apply remove_first_split.
Qed.

Theorem attach_cellular_rows W h old new f :
  cellular_rows G W ->
  In old (W true h) ->
  degree G old = h -> degree G new = h -> degree G f = S h ->
  (forall sign, B sign old = B sign new) ->
  B false f = [old] -> B true f = [new] ->
  cellular_rows G (attach_rows W h old new f).
Proof.
  intros [graded [zero next]] present d_old d_new d_f linked src_f dst_f.
  split.
  - intros side k. destruct (Nat.eq_dec k (S h)) as [->|not_f].
    + rewrite attach_at_new. apply Forall_app. split; [apply graded|now repeat constructor].
    + destruct (Nat.eq_dec k h) as [->|not_face].
      * rewrite attach_at_boundary. destruct side; [|apply graded].
        apply Forall_app. split; [apply remove_first_forall, graded|now repeat constructor].
      * now rewrite attach_elsewhere; [apply graded| |].
  - split.
    + intros side. destruct h as [|h].
      * rewrite attach_at_boundary. destruct side; [|apply zero].
        eapply signed_trans; [|exact (zero true)].
        apply signed_components; cbn [signed_boundary fst snd];
          exact (boundary_replace _ _ _ _ present (linked _)).
      * rewrite attach_elsewhere by lia. apply zero.
    + intros side k.
      destruct (Nat.eq_dec k h) as [->|not_lower].
      * rewrite attach_at_new. unfold row_difference. rewrite !attach_at_boundary.
        apply signed_balance.
        pose proof (proj1 (signed_balance _ _) (next side h)) as old_boundary.
        assert (row : bag_eq (W true h) ([old] ++ remove_first old (W true h)))
          by now apply remove_first_split.
        apply bag_counts. intros a.
        apply (proj1 (bag_counts _ _)) with (a:=a) in old_boundary, row.
        unfold signed_boundary, linear_boundary in *.
        rewrite !flat_map_app. cbn [flat_map]. rewrite src_f, dst_f.
        unfold row_difference in old_boundary. cbn [fst snd] in *.
        rewrite !app_nil_r, !count_occ_app in *. cbn [count_occ] in *. lia.
      * destruct (Nat.eq_dec (S k) h) as [at_boundary|up_elsewhere].
        -- rewrite at_boundary, attach_at_boundary.
           unfold row_difference. rewrite !attach_elsewhere by lia.
           rewrite <- at_boundary at 2.
           destruct side; [|exact (next false k)].
           eapply signed_trans; [|now rewrite <- at_boundary; apply next].
           apply signed_components; cbn [signed_boundary fst snd];
             exact (boundary_replace _ _ _ _ present (linked _)).
        -- rewrite attach_elsewhere by lia. unfold row_difference.
           destruct (Nat.eq_dec k (S h)) as [->|elsewhere].
           ++ rewrite !attach_at_new.
              pose proof (next side (S h)) as e. unfold row_difference in e.
              intros a. specialize (e a). unfold coefficient in *.
              cbn [fst snd] in *. rewrite !count_occ_app. lia.
           ++ now rewrite !attach_elsewhere by assumption; apply next.
Qed.

End Attach.
