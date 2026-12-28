From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictSubstitution
  StrictTensor StrictSigned StrictTensorMap.
Import ListNotations.

Definition signed_sum {A} (f : A -> signed) xs : signed :=
  (flat_map (fun x => fst (f x)) xs, flat_map (fun x => snd (f x)) xs).

Lemma signed_zero (X : signed) :
  signed_eq (signed_add ([], []) X) X /\ signed_eq (signed_add X ([], [])) X.
Proof. destruct X. split; intros a; unfold coefficient, signed_add; cbn; now rewrite ?app_nil_r. Qed.

Lemma signed_sum_add {A} (f g : A -> signed) xs :
  signed_eq (signed_sum (fun i => signed_add (f i) (g i)) xs)
            (signed_add (signed_sum f xs) (signed_sum g xs)).
Proof. apply signed_components; cbn; apply flat_map_sum. Qed.

Lemma signed_sum_congr {A} (f g : A -> signed) xs :
  (forall i, In i xs -> signed_eq (f i) (g i)) ->
  signed_eq (signed_sum f xs) (signed_sum g xs).
Proof.
  induction xs as [|i xs IH]; intros same; [intros a; reflexivity|].
  exact (signed_add_congr _ _ _ _ (same i (or_introl eq_refl))
    (IH (fun j found => same j (or_intror found)))).
Qed.

Lemma signed_sum_map {A B} (f : B -> signed) (g : A -> B) xs :
  signed_sum f (map g xs) = signed_sum (fun i => f (g i)) xs.
Proof. unfold signed_sum. now rewrite !flat_map_map_comp. Qed.

Lemma signed_sum_append {A} (f : A -> signed) xs ys :
  signed_sum f (xs ++ ys) = signed_add (signed_sum f xs) (signed_sum f ys).
Proof. unfold signed_sum, signed_add. cbn. now rewrite !flat_map_app. Qed.

Lemma orient_zero k : orient k ([], []) = ([], []).
Proof. unfold orient. now destruct (flip k true). Qed.

Lemma product_empty_right X : product_support X [] = [].
Proof. induction X; cbn [product_support flat_map map app]; auto. Qed.

Section TensorRows.
Context {K : Type} (G : Ctx K).

Definition rows := bool -> nat -> bag.
Definition tensor_rows (L R : rows) sign k :=
  flat_map (fun i => product_support (L sign i) (R (flip i sign) (k - i))) (seq 0 (S k)).
Definition row_difference (W : rows) k : signed := (W true k, W false k).

Definition cellular_rows (W : rows) :=
  (forall sign k, Forall (fun w => degree G w = k) (W sign k)) /\
  (forall sign, signed_eq (signed_boundary G (W sign 0)) ([], [])) /\
  (forall sign k, signed_eq (signed_boundary G (W sign (S k))) (row_difference W k)).

Lemma add_degree i j X Y :
  Forall (fun w => degree G w = i) X ->
  Forall (fun w => degree G w = j) Y ->
  Forall (fun w => degree G w = i + j) (product_support X Y).
Proof.
  intros left right. eapply product_forall; [exact left|exact right|].
  intros p q graded_p graded_q. now rewrite degree_app, graded_p, graded_q.
Qed.

Lemma tensor_rows_graded L R sign k :
  cellular_rows L -> cellular_rows R ->
  Forall (fun w => degree G w = k) (tensor_rows L R sign k).
Proof.
  intros [grade_L _] [grade_R _].
  unfold tensor_rows. apply Forall_forall. intros w member.
  apply in_flat_map in member as (i & index & member).
  apply in_seq in index as [_ bound].
  pose proof (add_degree i (k-i) _ _ (grade_L sign i) (grade_R (flip i sign) (k-i))) as graded.
  apply Forall_forall with (x:=w) in graded; [|exact member]. lia.
Qed.

Lemma signed_boundary_sum {A} (f : A -> bag) xs :
  signed_boundary G (flat_map f xs) =
  signed_sum (fun i => signed_boundary G (f i)) xs.
Proof.
  assert (fuse : forall sign, flat_map (tensor_boundary G sign) (flat_map f xs) =
    flat_map (fun i => flat_map (tensor_boundary G sign) (f i)) xs).
  { intros sign. induction xs; [reflexivity|]. simpl. now rewrite flat_map_app, IHxs. }
  unfold signed_boundary, signed_sum, linear_boundary. now rewrite !fuse.
Qed.

Lemma one_tensor_row L R sign i k :
  i <= k ->
  signed_eq
    (signed_add (signed_left (row_difference L i) (R (flip (S i) sign) (k - i)))
                (signed_right (L sign i) (orient i (row_difference R (k - i)))))
    (product_support (L true i) (R (flip i true) (k - i)),
     product_support (L false i) (R (flip i false) (k - i))).
Proof.
  intros _. assert (opposite : flip i false = negb (flip i true)) by exact (flip_not i true).
  intros w. unfold signed_add, signed_left, signed_right, row_difference, orient, coefficient.
  cbn [fst snd flip]. destruct sign; rewrite !opposite;
    destruct (flip i true); cbn [negb fst snd signed_reverse]; rewrite !count_occ_app; lia.
Qed.

Theorem tensor_rows_cellular L R :
  cellular_rows L -> cellular_rows R -> cellular_rows (tensor_rows L R).
Proof.
  intros left right. split; [intros; now apply tensor_rows_graded|].
  destruct left as [grade_L [zero_L next_L]], right as [grade_R [zero_R next_R]].
  split.
  - intros sign. unfold tensor_rows. cbn [seq flat_map flip Nat.sub]. rewrite app_nil_r.
    eapply signed_trans.
    + apply signed_boundary_product. apply grade_L.
    + eapply signed_trans.
      * apply signed_add_congr.
        -- apply signed_left_congr, zero_L.
        -- apply signed_right_congr. exact (zero_R sign).
      * apply signed_components; cbn [signed_add signed_left signed_right fst snd product_support flat_map];
          now rewrite product_empty_right.
  - intros sign k.
    set (A := fun i => signed_left (signed_boundary G (L sign i)) (R (flip i sign) (S k - i))).
    set (B := fun i => signed_right (L sign i)
      (orient i (signed_boundary G (R (flip i sign) (S k - i))))).
    unfold tensor_rows at 1. rewrite signed_boundary_sum.
    eapply signed_trans.
    + eapply signed_sum_congr. intros i index.
      exact (signed_boundary_product G i (L sign i) (R (flip i sign) (S k - i)) (grade_L sign i)).
    + eapply signed_trans; [apply signed_sum_add|].
      assert (first : signed_eq (signed_sum A (seq 0 (S (S k))))
        (signed_sum (fun i => signed_left (row_difference L i) (R (flip (S i) sign) (k - i)))
          (seq 0 (S k)))).
      { change (seq 0 (S (S k))) with (0 :: seq 1 (S k)).
        eapply signed_trans with (Y := signed_add ([], []) (signed_sum A (seq 1 (S k)))).
        - change (signed_eq (signed_add (A 0) (signed_sum A (seq 1 (S k))))
                    (signed_add ([], []) (signed_sum A (seq 1 (S k))))).
          apply signed_add_congr.
          + eapply signed_trans; [apply signed_left_congr, zero_L|intros w; reflexivity].
          + intros w. reflexivity.
        - cbn [signed_add fst snd app].
          replace (seq 1 (S k)) with (map S (seq 0 (S k))) by apply seq_shift.
          rewrite signed_sum_map. apply signed_sum_congr.
          intros i _. unfold A. cbn [Nat.sub].
          apply signed_left_congr, next_L. }
      assert (second : signed_eq (signed_sum B (seq 0 (S (S k))))
        (signed_sum (fun i => signed_right (L sign i)
          (orient i (row_difference R (k - i)))) (seq 0 (S k)))).
      { rewrite seq_S, signed_sum_append. cbn [Nat.add].
        eapply signed_trans with (Y := signed_add (signed_sum B (seq 0 (S k))) ([], [])).
        - apply signed_add_congr; [intros w; reflexivity|].
          change (signed_eq (signed_add (B (S k)) ([], [])) ([], [])).
          eapply signed_trans; [apply (proj2 (signed_zero _))|].
          unfold B. rewrite Nat.sub_diag.
          eapply signed_trans.
          + apply signed_right_congr, orient_congr, zero_R.
          + rewrite orient_zero. apply signed_components; cbn [signed_right fst snd];
              now rewrite product_empty_right.
        - eapply signed_trans; [apply (proj2 (signed_zero _))|].
          apply signed_sum_congr. intros i index.
          apply in_seq in index as [_ bound]. unfold B.
          replace (S k - i) with (S (k - i)) by lia.
          apply signed_right_congr, orient_congr, next_R. }
      eapply signed_trans; [apply signed_add_congr; [exact first|exact second]|].
      eapply signed_trans; [apply signed_sym, signed_sum_add|].
      change (signed_eq (signed_sum (fun i =>
          signed_add (signed_left (row_difference L i) (R (flip (S i) sign) (k-i)))
                     (signed_right (L sign i) (orient i (row_difference R (k-i))))) (seq 0 (S k)))
        (signed_sum (fun i =>
          (product_support (L true i) (R (flip i true) (k-i)),
           product_support (L false i) (R (flip i false) (k-i)))) (seq 0 (S k)))).
      apply signed_sum_congr. intros i index. apply in_seq in index as [_ bound].
      apply one_tensor_row. lia.
Qed.

End TensorRows.

Lemma flip_odd i sign : flip i sign = if Nat.odd i then negb sign else sign.
Proof.
  induction i as [|i IH]; [reflexivity|].
  cbn [flip]. rewrite IH, Nat.odd_succ, <- Nat.negb_odd.
  now destruct (Nat.odd i), sign.
Qed.

Definition hom_rows (h : hom) sign k := map (fun i => [i]) (piece h k sign).

Lemma singleton_product xs Y : product_support (map (fun i => [i]) xs) Y = product_cell xs Y.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (map (cons x) Y ++ product_support (map (fun i => [i]) xs) Y =
          map (cons x) Y ++ product_cell xs Y).
  now rewrite IH.
Qed.

Lemma chain_tensor_rows h hs :
  forall sign k, chain sign k (h :: hs) = tensor_rows (hom_rows h) (fun sign k => chain sign k hs) sign k.
Proof.
  intros sign k. unfold tensor_rows, hom_rows. cbn [chain].
  apply flat_map_ext. intros i.
  now rewrite singleton_product, flip_odd.
Qed.

Section HomRows.
Context {K : Type} (G : Ctx K).

Lemma empty_tensor_rows : cellular_rows G (fun sign k => chain sign k []).
Proof.
  split.
  - intros sign [|k]; cbn [chain Nat.eqb]; repeat constructor.
  - split.
    + intros sign a. reflexivity.
    + intros sign k a. unfold row_difference, coefficient, signed_boundary, linear_boundary.
      cbn [chain Nat.eqb fst snd flat_map]. now rewrite !BinInt.Z.sub_diag.
Qed.

Theorem chain_rows_cellular hs :
  Forall (fun h => cellular_rows G (hom_rows h)) hs ->
  cellular_rows G (fun sign k => chain sign k hs).
Proof.
  intros rows. induction rows as [|h hs cells rest IH]; [apply empty_tensor_rows|].
  pose proof (tensor_rows_cellular G _ _ cells IH) as [graded [zero next]].
  split.
  - intros sign k. rewrite chain_tensor_rows. apply graded.
  - split.
    + intros sign. rewrite chain_tensor_rows. exact (zero sign).
    + intros sign k. unfold row_difference in *. rewrite !chain_tensor_rows. exact (next sign k).
Qed.

End HomRows.

From CaTTExp.FreeStructure Require Import StrictSupports.

Section TensorTowers.
Context {K : Type} (G : Ctx K).

Inductive hom_path : nat -> nat -> list hom -> Prop :=
| empty_hom_path : forall x, hom_path x x []
| step_hom_path : forall x mid y h hs,
    (forall sign k, Forall (tensor_basis G x mid k) (hom_rows h sign k)) ->
    (forall sign, exists w, bag_eq (hom_rows h sign 0) [w]) ->
    cellular_rows G (hom_rows h) ->
    hom_path mid y hs ->
    hom_path x y (h :: hs).

Lemma chain_path_basis x y hs : hom_path x y hs ->
  forall sign k, Forall (tensor_basis G x y k) (chain sign k hs).
Proof.
  intros path. induction path as [x|x mid y h hs ordered _ _ _ IH].
  - intros sign [|k]; cbn [chain Nat.eqb]; [repeat constructor|constructor].
  - intros sign k. rewrite chain_tensor_rows. unfold tensor_rows.
    apply Forall_forall. intros w member. apply in_flat_map in member as (i & index & member).
    apply in_seq in index as [_ bound]. replace k with (i + (k - i)) by lia.
    pose proof (product_forall (tensor_basis G x mid i) (tensor_basis G mid y (k-i))
      (tensor_basis G x y (i+(k-i))) _ _ (ordered sign i) (IH (flip i sign) (k-i))
      (fun a b one two => tensor_basis_app G a b x mid y i (k-i) one two)) as composed.
    exact (proj1 (Forall_forall _ _) composed w member).
Qed.

Lemma chain_path_unit x y hs : hom_path x y hs ->
  forall sign, exists w, bag_eq (chain sign 0 hs) [w].
Proof.
  intros path. induction path as [x|x mid y h hs _ unit _ _ IH]; intros sign.
  - exists []. reflexivity.
  - rewrite chain_tensor_rows. unfold tensor_rows. cbn [seq flat_map flip Nat.sub].
    rewrite app_nil_r. now apply product_singleton.
Qed.

Lemma chain_path_rows x y hs : hom_path x y hs ->
  Forall (fun h => cellular_rows G (hom_rows h)) hs.
Proof. induction 1; now constructor. Qed.

Theorem tensor_tower_cell x y hs : hom_path x y hs ->
  forall sign n, is_cell (tensor_complex G x y) n (tensor_tower hs sign n).
Proof.
  intros path sign n. apply tensor_tower_from_rows.
  - intros side. destruct (chain_path_unit x y hs path side) as [w counts].
    exists w. split; [exact counts|].
    pose proof (chain_path_basis x y hs path side 0) as all.
    apply (Permutation_Forall counts) in all. now inversion all.
  - intros side k _. exact (chain_path_basis x y hs path side (S k)).
  - intros side k _. destruct (chain_rows_cellular G hs (chain_path_rows x y hs path)) as [_ [_ boundary]].
    exact (proj1 (signed_balance _ _) (boundary side k)).
Qed.

End TensorTowers.

Section Paths.
Context {K : Type} (G : Ctx K).

Definition valid_hom x y h :=
  (forall sign k, Forall (tensor_basis G x y k) (hom_rows h sign k)) /\
  (forall sign, exists w, bag_eq (hom_rows h sign 0) [w]) /\
  cellular_rows G (hom_rows h).

Lemma hom_path_concat x y z hs ks :
  hom_path G x y hs -> hom_path G y z ks -> hom_path G x z (hs ++ ks).
Proof.
  induction 1 as [x|x mid y h hs typed unit boundary run IH]; intros rest; [exact rest|].
  cbn [app]. econstructor; eauto.
Qed.

Lemma hom_path_snoc x y z hs h :
  hom_path G x y hs -> valid_hom y z h -> hom_path G x z (hs ++ [h]).
Proof.
  intros prefix [typed [unit valid]]. eapply hom_path_concat; [exact prefix|].
  econstructor; [exact typed|exact unit|exact valid|constructor].
Qed.

Lemma hom_path_unsnoc x y hs h :
  hom_path G x y (hs ++ [h]) -> exists mid, hom_path G x mid hs /\ valid_hom mid y h.
Proof.
  revert x y. induction hs as [|q hs IH]; intros x y path; cbn [app] in path.
  - inversion path; subst. match goal with H : hom_path _ _ _ [] |- _ => inversion H; subst end.
    exists x. split; [constructor|]. unfold valid_hom; tauto.
  - inversion path as [|x' head y' q' rest typed unit valid tail]; subst.
    destruct (IH head y tail) as (mid & prefix & final).
    exists mid. split; [|exact final]. econstructor; eassumption.
Qed.

End Paths.
