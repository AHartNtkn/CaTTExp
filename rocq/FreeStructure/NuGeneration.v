From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Sorting.Permutation ZArith.BinInt ZArith.Znat Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisAtoms ComplexOrder.
Import ListNotations.
Open Scope Z_scope.

Section PositiveRows.
Context {B : Type} (decide : forall a b : B, {a = b} + {a <> b}).
Local Definition value (xs : list B) f := evaluate (positive_chain xs) f.
Local Definition coefficient (xs : list B) a := count_occ decide xs a.

Local Definition coefficient_list (support : list B) (c : B -> nat) :=
  flat_map (fun a => repeat a (c a)) (nodup decide support).

Local Lemma realize_coefficients (support : list B) (c : B -> nat) :
  (forall a, ~ In a support -> c a = O) ->
  (forall a, coefficient (coefficient_list support c) a = c a) /\
  (forall a, In a (coefficient_list support c) -> In a support).
Proof.
  intro zero.
  unfold coefficient_list.
  split.
  - intro a. assert (H : forall l, NoDup l ->
      coefficient (flat_map (fun b => repeat b (c b)) l) a =
      if in_dec decide a l then c a else O).
    { intros l unique. induction unique as [|b l absent unique IH].
      - reflexivity.
      - cbn [flat_map]. unfold coefficient in *. rewrite count_occ_app, IH.
        destruct (decide b a) as [->|different].
        + rewrite count_occ_repeat_eq. destruct (in_dec decide a l) as [inside|outside];
            [contradiction|]. destruct (in_dec decide a (a::l)) as [present|missing].
          * lia.
          * exfalso. apply missing. simpl. now left.
          * reflexivity.
        + rewrite count_occ_repeat_neq by congruence.
          destruct (in_dec decide a l) as [inside|outside];
            destruct (in_dec decide a (b::l)) as [present|missing]; try lia.
          * exfalso. apply missing. now right.
          * simpl in present. destruct present; contradiction. }
    rewrite H by apply NoDup_nodup.
    destruct (in_dec decide a (nodup decide support)) as [inside|outside]; auto.
    symmetry. apply zero. intro inside. apply outside. now apply nodup_In.
  - intros a inside. apply in_flat_map in inside as (b & listed & repeated).
    apply repeat_spec in repeated. subst b. now apply nodup_In in listed.
Qed.

Local Lemma values_from_coefficients (xs ys : list B) :
  (forall a, coefficient xs a = coefficient ys a) ->
  forall f, value xs f = value ys f.
Proof.
  intro same. apply positive_chain_equiv with (eq_dec := decide).
  now apply (Permutation_count_occ decide).
Qed.

Local Lemma signed_row_exists (p q r : list B)
    (c := fun a => Z.of_nat (coefficient p a) + Z.of_nat (coefficient q a) -
                   Z.of_nat (coefficient r a)) :
  (forall a, 0 <= c a) ->
  exists xs, (forall f, value xs f = value p f + value q f - value r f) /\
             (forall a, In a xs -> In a p \/ In a q).
Proof.
  intro nonnegative.
  destruct (realize_coefficients (p ++ q) (fun a => Z.to_nat (c a))) as (counts & included).
  { intros a absent. unfold c, coefficient. assert (p_zero : count_occ decide p a = O) by
      (apply (count_occ_not_In decide); intro inside; apply absent; apply in_or_app; tauto).
    assert (q_zero : count_occ decide q a = O) by
      (apply (count_occ_not_In decide); intro inside; apply absent; apply in_or_app; tauto).
    rewrite p_zero, q_zero.
    lia. }
  set (xs := coefficient_list (p ++ q) (fun a => Z.to_nat (c a))) in *.
  assert (balance : forall f, value (xs ++ r) f = value (p ++ q) f).
  { apply values_from_coefficients. intro a. unfold coefficient in *.
    rewrite !count_occ_app, counts. pose proof (nonnegative a). unfold c, coefficient in *.
    lia. }
  exists xs. split.
  - intro f. specialize (balance f). unfold value in *. rewrite !evaluate_positive_app in balance.
    lia.
  - intros a inside. now apply in_app_or, included.
Qed.

End PositiveRows.

Section CanonicalAtoms.
Context (K : directed_complex) (decide : forall a b : dc_basis K, {a = b} + {a <> b}).

Local Definition chain_part (part : bool) (c : chain (dc_basis K)) :=
  coefficient_list decide (map fst c) (fun a =>
    Z.to_nat (if part then basis_coefficient decide a c else - basis_coefficient decide a c)).

Local Lemma part_coefficients c s a :
  coefficient decide (chain_part s c) a =
  Z.to_nat (if s then basis_coefficient decide a c else - basis_coefficient decide a c).
Proof.
  unfold chain_part. refine ((proj1 (realize_coefficients decide (map fst c)
    (fun b => Z.to_nat (if s then basis_coefficient decide b c else - basis_coefficient decide b c)) _)) a).
  intros b absent. assert (zero : basis_coefficient decide b c = 0).
  { unfold basis_coefficient. rewrite (evaluate_agree c _ (fun _ => 0)), evaluate_zero.
    - reflexivity.
    - intros d k occurs. destruct (decide d b) as [->|different]; [|reflexivity].
      exfalso. apply absent. exact (in_map fst c (b,k) occurs). }
  rewrite zero. now destruct s.
Qed.

Local Lemma parts_agree c (neg pos : list (dc_basis K)) :
  (forall f, evaluate c f = value pos f - value neg f) ->
  (forall a, In a neg -> ~ In a pos) ->
  forall s f, value (chain_part s c) f = value (if s then pos else neg) f.
Proof.
  intros boundary disjoint s.
  apply values_from_coefficients with (decide := decide).
  intro a. rewrite part_coefficients.
  specialize (boundary (fun b => if decide b a then 1 else 0)).
  fold (basis_coefficient decide a c) in boundary.
  unfold value in boundary. rewrite !evaluate_positive_occ in boundary. rewrite boundary.
  destruct (in_dec decide a neg) as [present|absent].
  - apply disjoint in present. apply (count_occ_not_In decide) in present.
    unfold coefficient. rewrite present. destruct s; lia.
  - apply (count_occ_not_In decide) in absent.
    unfold coefficient. rewrite absent. destruct s; lia.
Qed.

Local Fixpoint atom_rows (b : dc_basis K) (h : nat) (s : bool) : list (dc_basis K) :=
  match h with
  | O => [b]
  | S h' => chain_part s (extend dc_boundary (positive_chain (atom_rows b h' false)))
  end.

Definition canonical_atom_table (b : dc_basis K) : table K :=
  fun i s => if (i <=? dc_degree b)%nat then atom_rows b (dc_degree b - i)%nat s else [].

Local Lemma canonical_atom_equal b x :
  basis_atom K b x -> table_eq K (canonical_atom_table b) x.
Proof.
  intros [valid top disjoint].
  assert (rows : forall h i, (i + h = dc_degree b)%nat ->
    forall s f, value (atom_rows b h s) f = row K x i s f).
  { induction h as [|h IH]; intros i height s f.
    - replace i with (dc_degree b) by lia. unfold row. now rewrite top.
    - cbn [atom_rows].
      replace (row K x i s f) with (value (if s then x i true else x i false) f) by now destruct s.
      + apply parts_agree.
        * intro g. rewrite evaluate_extend. apply (eq_trans (IH (S i) ltac:(lia) false _)).
          apply (nu_boundary _ _ _ valid i false g).
        * apply disjoint. lia.
  }
  intros i s f. unfold canonical_atom_table at 1.
  change (value (if (i <=? dc_degree b)%nat then atom_rows b (dc_degree b - i)%nat s else []) f =
     row K x i s f).
  destruct (i <=? dc_degree b)%nat eqn:test.
  - apply Nat.leb_le in test. apply rows. lia.
  - apply Nat.leb_gt in test. unfold row. now rewrite (nu_truncate _ _ _ valid).
Qed.

Local Lemma table_eq_permutation x y :
  table_eq K x y -> forall i s, Permutation (x i s) (y i s).
Proof.
  intros equal i s. apply (Permutation_count_occ decide). intro a.
  specialize (equal i s (fun b => if decide b a then 1 else 0)).
  unfold row in equal. rewrite !evaluate_positive_occ in equal. lia.
Qed.

Theorem canonical_basis_atoms :
  unital_basis K -> forall b, basis_atom K b (canonical_atom_table b).
Proof.
  intros unital b. destruct (unital b) as (x & witness).
  pose proof (canonical_atom_equal b x witness) as equal.
  pose proof (table_eq_permutation _ _ equal) as perm.
  destruct witness as [[grade augment boundary top truncate] singleton disjoint].
  constructor.
  - constructor.
    + intros i s. exact (Permutation_Forall (Permutation_sym (perm i s)) (grade i s)).
    + intros s. now rewrite equal.
    + intros i s f. rewrite !equal. apply boundary.
    + intros f. rewrite !equal. apply top.
    + intros i s high. unfold canonical_atom_table. apply Nat.leb_gt in high. now rewrite high.
  - intros s. unfold canonical_atom_table. rewrite Nat.leb_refl, Nat.sub_diag. reflexivity.
  - intros i low a neg pos. exact (disjoint i low a (Permutation_in a (perm i false) neg)
                                                     (Permutation_in a (perm i true) pos)).
Qed.

End CanonicalAtoms.

Section Cuts.
Context (K : directed_complex) (decide : forall a b : dc_basis K, {a = b} + {a <> b}).

(* Equality of the rows in degrees strictly above k. *)
Definition same_above k (x y : table K) :=
  forall i, (k < i)%nat -> forall s f, row K x i s f = row K y i s f.

(* Evaluating the interface from either side gives the same signed row.
   A negative coefficient would occur in both of the forbidden rows. *)
Local Lemma cut_row k (x p q : table K) :
  row_equation K x k -> row_equation K p k -> row_equation K q k ->
  (forall f, row K x (S k) false f = row K p (S k) false f + row K q (S k) false f) ->
  (forall a, In a (p k false) -> ~ In a (q k true)) ->
  exists h, (forall f, value h f = row K x k false f + row K p k true f - row K p k false f) /\
    (forall a, In a h -> In a (x k false) \/ In a (p k true)).
Proof.
  intros dx dp dq split disjoint.
  apply (signed_row_exists decide (x k false) (p k true) (p k false)).
  intros a. cbv beta zeta. unfold coefficient.
  set (test := fun b => if decide b a then 1 else 0).
  specialize (split (boundary_test K test)).
  rewrite dx, dp, dq in split.
  unfold row, test in split. rewrite !evaluate_positive_occ in split.
  destruct (in_dec decide a (p k false)) as [inside|absent].
  - apply disjoint in inside. apply (count_occ_not_In decide) in inside.
    lia.
  - apply (count_occ_not_In decide) in absent. lia.
Qed.

Local Definition cut_piece k (x p : table K) (neg pos : list (dc_basis K)) : table K :=
  fun i side => match Nat.compare i k with
  | Lt => x i side
  | Eq => if side then pos else neg
  | Gt => p i side
  end.

Local Lemma piece_below k x p neg pos i s : (i < k)%nat ->
  cut_piece k x p neg pos i s = x i s.
Proof. intros H. unfold cut_piece. now rewrite (proj2 (Nat.compare_lt_iff _ _) H). Qed.

Local Lemma piece_above k x p neg pos i s : (k < i)%nat ->
  cut_piece k x p neg pos i s = p i s.
Proof. intros H. unfold cut_piece. now rewrite (proj2 (Nat.compare_gt_iff _ _) H). Qed.

Local Lemma piece_at k x p neg pos s :
  cut_piece k x p neg pos k s = if s then pos else neg.
Proof. unfold cut_piece. now rewrite Nat.compare_refl. Qed.

Local Lemma piece_valid n k x p (neg pos : list (dc_basis K)) :
  (k < n)%nat -> nu_cell K n x ->
  (forall i, (k < i)%nat -> forall s, Forall (fun a => dc_degree a = i) (p i s)) ->
  (forall i, (n < i)%nat -> forall s, p i s = []) ->
  (forall f, row K p n false f = row K p n true f) ->
  (forall i, (k <= i)%nat -> row_equation K p i) ->
  Forall (fun a => dc_degree a = k) neg -> Forall (fun a => dc_degree a = k) pos ->
  (forall f, value pos f - value neg f = row K p k true f - row K p k false f) ->
  (forall (s : bool) f, value (if s then pos else neg) (boundary_test K f) =
             row K x k s (boundary_test K f)) ->
  (k = O -> forall (s : bool), value (if s then pos else neg) dc_augmentation = 1) ->
  nu_cell K n (cut_piece k x p neg pos).
Proof.
  intros kn [grades aug dx top trunc] gp tp ep dp gn gs jump lower zero.
  constructor.
  - intros i s. destruct (Nat.lt_trichotomy i k) as [lt|[->|gt]].
    + rewrite piece_below by assumption. apply grades.
    + rewrite piece_at. now destruct s.
    + rewrite piece_above by assumption. now apply gp.
  - intro s. unfold row. destruct k.
    + rewrite piece_at. now apply zero.
    + rewrite piece_below by lia. apply aug.
  - intros i s f. unfold row.
    destruct (Nat.lt_trichotomy i k) as [lt|[->|gt]].
    + rewrite !(piece_below k x p neg pos i) by assumption.
      destruct (Nat.eq_dec (S i) k) as [same|different].
      * rewrite same at 1. rewrite piece_at. specialize (lower s f). unfold value, row in lower.
        rewrite lower, <- same. apply dx.
      * rewrite piece_below by lia. apply dx.
    + rewrite (piece_above k x p neg pos (S k)) by lia. rewrite !piece_at. unfold value in jump. rewrite jump.
      apply dp. lia.
    + rewrite !piece_above by lia. apply dp. lia.
  - intros f. unfold row. rewrite !piece_above by lia. apply ep.
  - intros i s H. rewrite piece_above by lia. now apply tp.
Qed.

(* The pieces above the cut are allowed to be sums of atom tables. *)
Record balanced_table n (p : table K) : Prop := {
  balanced_grade : forall i s, Forall (fun a => dc_degree a = i) (p i s);
  balanced_truncate : forall i, (n < i)%nat -> forall s, p i s = [];
  balanced_top : forall f, row K p n false f = row K p n true f;
  balanced_equation : forall i, row_equation K p i;
  balanced_augmentation : row K p O false dc_augmentation = row K p O true dc_augmentation
}.

Theorem ordered_table_cut n k (x p q : table K) :
  (k < n)%nat -> nu_cell K n x -> balanced_table n p -> balanced_table n q ->
  (forall i, (k < i)%nat -> forall s f, row K x i s f = row K p i s f + row K q i s f) ->
  (forall a, In a (p k false) -> ~ In a (q k true)) ->
  exists y z, nu_cell K n y /\ nu_cell K n z /\ same_above k y p /\ same_above k z q /\
    matches K k y z /\ table_eq K x (compose K k y z).
Proof.
  intros kn valid P Q split disjoint.
  destruct (cut_row k x p q (nu_boundary _ _ _ valid k) (balanced_equation _ _ P k)
    (balanced_equation _ _ Q k) (split (S k) ltac:(lia) false) disjoint) as (h & bridge & included).
  assert (jump : forall f, value h f = row K x k true f + row K q k false f - row K q k true f).
  { intro f. pose proof (split (S k) ltac:(lia) false (boundary_test K f)) as H.
    rewrite (nu_boundary _ _ _ valid k), (balanced_equation _ _ P k),
      (balanced_equation _ _ Q k) in H.
    rewrite bridge. lia. }
  assert (graded : Forall (fun a => dc_degree a = k) h).
  { apply Forall_forall. intros a H. apply included in H as [H|H].
    - exact ((proj1 (Forall_forall _ _)) (nu_grade _ _ _ valid k false) a H).
    - exact ((proj1 (Forall_forall _ _)) (balanced_grade _ _ P k true) a H). }
  assert (lower : forall f,
    value h (boundary_test K f) = row K x k false (boundary_test K f) /\
    value h (boundary_test K f) = row K x k true (boundary_test K f)).
  { intro f. destruct k as [|k].
    - assert (all_zero : forall l, Forall (fun a => dc_degree a = O) l ->
         value l (boundary_test K f) = 0).
      { intros l H. induction H as [|a l deg grades IH]; [reflexivity|].
        unfold value in *. rewrite evaluate_positive_cons, IH.
        unfold boundary_test. destruct (dc_boundary a) as [|[b j] t] eqn:E; [reflexivity|].
        assert (inside : In (b,j) (dc_boundary a)) by (rewrite E; now left).
        pose proof (dc_boundary_degree _ _ _ inside). lia. }
      change (value h (boundary_test K f) = value (x O false) (boundary_test K f) /\
              value h (boundary_test K f) = value (x O true) (boundary_test K f)).
      rewrite (all_zero h graded), (all_zero _ (nu_grade _ _ _ valid O false)),
        (all_zero _ (nu_grade _ _ _ valid O true)). auto.
    - rewrite bridge, (balanced_equation _ _ P k true f), (balanced_equation _ _ P k false f).
      rewrite (nu_boundary _ _ _ valid k true f), (nu_boundary _ _ _ valid k false f). lia. }
  assert (aug : k = O -> value h dc_augmentation = 1).
  { intros ->. rewrite bridge, (nu_augment _ _ _ valid false), <- (balanced_augmentation _ _ P).
    lia. }
  exists (cut_piece k x p (x k false) h), (cut_piece k x q h (x k true)).
  split.
  - apply piece_valid; try assumption; try solve [intros; eapply balanced_grade; eassumption | eapply balanced_truncate; eassumption | eapply balanced_top; eassumption | intros; eapply balanced_equation; eassumption | eapply nu_grade; eassumption].
    + intro f. rewrite bridge. unfold row, value. lia.
    + intros [] f; cbn; [apply (proj2 (lower f))|reflexivity].
    + intros H []; cbn; [now apply aug|rewrite H; apply (nu_augment _ _ _ valid false)].
  - split.
    + apply piece_valid; try assumption; try solve [intros; eapply balanced_grade; eassumption | eapply balanced_truncate; eassumption | eapply balanced_top; eassumption | intros; eapply balanced_equation; eassumption | eapply nu_grade; eassumption].
      * intro f. rewrite jump. unfold row, value. lia.
      * intros [] f; cbn; [reflexivity|apply (proj1 (lower f))].
      * intros H []; cbn; [rewrite H; apply (nu_augment _ _ _ valid true)|now apply aug].
    + split.
      * intros i H s f. unfold row. now rewrite piece_above.
      * split.
        -- intros i H s f. unfold row. now rewrite piece_above.
        -- split.
           ++ intros i s f. unfold row.
              destruct (Nat.lt_trichotomy i k) as [lt|[->|gt]].
              ** rewrite !face_below, !piece_below by assumption. reflexivity.
              ** now rewrite !face_at, !piece_at.
              ** now rewrite !face_above by assumption.
           ++ intros i s f.
              destruct (Nat.lt_trichotomy i k) as [lt|[->|gt]].
              ** rewrite compose_below by assumption. unfold row. now rewrite piece_below.
              ** rewrite compose_at. unfold row. rewrite !piece_at. now destruct s.
              ** rewrite compose_above by assumption.
                 unfold row at 2 3. rewrite !piece_above by assumption. now apply split.
Qed.

End Cuts.

Section AtomSums.
Context (K : directed_complex) (atom : dc_basis K -> table K)
  (valid_atom : forall b, basis_atom K b (atom b)).

Definition zero_table : table K := fun _ _ => [].

Definition atom_sum (bs : list (dc_basis K)) : table K :=
  fun i s => flat_map (fun b => atom b i s) bs.

Lemma atom_sum_cons b bs i s f :
  row K (atom_sum (b :: bs)) i s f =
  row K (atom b) i s f + row K (atom_sum bs) i s f.
Proof. unfold row, atom_sum. apply evaluate_positive_app. Qed.

Lemma atom_sum_append bs cs i s f :
  row K (atom_sum (bs ++ cs)) i s f =
  row K (atom_sum bs) i s f + row K (atom_sum cs) i s f.
Proof. unfold row, atom_sum. rewrite flat_map_app. apply evaluate_positive_app. Qed.

Lemma atom_sum_permutation bs cs :
  Permutation bs cs -> table_eq K (atom_sum bs) (atom_sum cs).
Proof.
  intros perm i s f. induction perm.
  - reflexivity.
  - rewrite !atom_sum_cons. now rewrite IHperm.
  - rewrite !atom_sum_cons. lia.
  - congruence.
Qed.

Local Lemma atom_is_balanced b n :
  (dc_degree b <= n)%nat -> balanced_table K n (atom b).
Proof.
  intros degree. destruct (valid_atom b) as [[grades aug boundary top trunc] singleton disjoint].
  constructor; auto.
  - intros i H s. apply trunc. lia.
  - intro f. destruct (Nat.eq_dec (dc_degree b) n) as [same|different].
    + now rewrite <- same.
    + unfold row. rewrite !trunc by lia. reflexivity.
  - now rewrite !aug.
Qed.

Lemma atom_sum_balanced n bs :
  Forall (fun b => (dc_degree b <= n)%nat) bs -> balanced_table K n (atom_sum bs).
Proof.
  intros degrees. induction degrees as [|b bs degree degrees IH].
  - constructor; intros; constructor.
  - pose proof (atom_is_balanced b n degree) as P.
    destruct P as [gp tp ep dp ap], IH as [gq tq eq dq aq].
    constructor.
    + intros i s. change (Forall (fun a => dc_degree a = i) (atom b i s ++ atom_sum bs i s)). apply Forall_app. auto.
    + intros i H s. change (atom b i s ++ atom_sum bs i s = []). now rewrite tp, tq by assumption.
    + intro f. now rewrite !atom_sum_cons, ep, eq.
    + intros i s f. rewrite !atom_sum_cons. rewrite dp, dq. lia.
    + now rewrite !atom_sum_cons, ap, aq.
Qed.

Local Lemma atom_sum_at_degree k bs :
  Forall (fun b => dc_degree b = k) bs ->
  forall s, atom_sum bs k s = bs.
Proof.
  intros grades s. induction grades as [|b bs degree grades IH]; [reflexivity|].
  cbn [atom_sum flat_map]. change (atom b k s ++ atom_sum bs k s = b :: bs).
  rewrite IH, <- degree, (atom_top _ _ _ (valid_atom b)). reflexivity.
Qed.

Local Lemma atom_sum_above_degree k bs :
  Forall (fun b => dc_degree b = k) bs ->
  forall i, (k < i)%nat -> forall s, atom_sum bs i s = [].
Proof.
  intros grades i above s. induction grades as [|b bs degree grades IH]; [reflexivity|].
  cbn [atom_sum flat_map]. change (atom b i s ++ atom_sum bs i s = []).
  rewrite IH, (nu_truncate _ _ _ (atom_cell _ _ _ (valid_atom b))) by lia. reflexivity.
Qed.

End AtomSums.

Section AtomExpansion.
Context (K : directed_complex) (decide : forall a b : dc_basis K, {a = b} + {a <> b})
  (atom : dc_basis K -> table K) (valid_atom : forall b, basis_atom K b (atom b)).

Local Lemma atom_expansion n k x b :
  nu_cell K n x -> (k < dc_degree b)%nat -> same_above K k x (atom b) ->
  exists w, Forall (fun a => dc_degree a = k) w /\
    forall s f, row K x k s f = row K (atom b) k s f + value w f.
Proof.
  intros valid bk same.
  assert (diff : forall f, row K x k false f - row K (atom b) k false f =
                    row K x k true f - row K (atom b) k true f).
  { intro f. pose proof (same (S k) ltac:(lia) false (boundary_test K f)) as H.
    rewrite (nu_boundary _ _ _ valid k),
      (nu_boundary _ _ _ (atom_cell _ _ _ (valid_atom b)) k) in H. lia. }
  destruct (signed_row_exists decide (x k false) [] (atom b k false)) as (w & values & inside).
  { intros a. cbv beta zeta. unfold coefficient.
    specialize (diff (fun a' => if decide a' a then 1 else 0)). unfold row in diff.
    rewrite !evaluate_positive_occ in diff.
    destruct (in_dec decide a (atom b k false)) as [present|absent].
    - pose proof (atom_disjoint _ _ _ (valid_atom b) k bk a present) as H.
      apply (count_occ_not_In decide) in H. lia.
    - apply (count_occ_not_In decide) in absent. lia. }
  exists w. split.
  - apply Forall_forall. intros a H. apply inside in H as [H|[]].
    exact ((proj1 (Forall_forall _ _)) (nu_grade _ _ _ valid k false) a H).
  - intros s f. specialize (values f). specialize (diff f).
    change (value w f = row K x k false f + 0 - row K (atom b) k false f) in values.
    destruct s; lia.
Qed.

Local Lemma degree_zero_augmentation (b : dc_basis K) :
  dc_degree b = O -> dc_augmentation b = 1.
Proof.
  intro degree. pose proof (nu_augment _ _ _ (atom_cell _ _ _ (valid_atom b)) false) as H.
  unfold row in H. rewrite <- degree, (atom_top _ _ _ (valid_atom b)) in H.
  rewrite evaluate_positive_cons in H. cbn in H. lia.
Qed.

Local Lemma augmentation_counts l :
  Forall (fun a : dc_basis K => dc_degree a = O) l ->
  value l dc_augmentation = Z.of_nat (length l).
Proof.
  induction 1 as [|b bs degree grades IH]; [reflexivity|].
  unfold value in *. rewrite evaluate_positive_cons, IH, degree_zero_augmentation by assumption.
  cbn [length]. lia.
Qed.

End AtomExpansion.

Local Lemma list_witness_dec {B : Type} (P : B -> Prop)
    (decide_P : forall a, {P a} + {~ P a}) (bs : list B) :
  {exists a, In a bs /\ P a} + {~ exists a, In a bs /\ P a}.
Proof.
  induction bs as [|b bs [found|none]].
  - right. intros (a & [] & present).
  - left. destruct found as (a & inside & present). exists a. split; [now right|assumption].
  - destruct (decide_P b) as [yes|no].
    + left. exists b. split; [now left|assumption].
    + right. intros (a & [->|inside] & present); [contradiction|].
      apply none. now exists a.
Defined.

Local Fixpoint no_backwards {B} (E : B -> B -> Prop) (bs : list B) : Prop :=
  match bs with
  | [] => True
  | b :: rest => (forall c, In c rest -> ~ E c b) /\ no_backwards E rest
  end.

Section Ordering.
Context {B : Type} (E R : B -> B -> Prop)
  (decide_E : forall a b, {E a b} + {~ E a b})
  (oriented : forall a b, E a b -> R a b)
  (trans : forall a b c, R a b -> R b c -> R a c)
  (irrefl : forall a, ~ R a a).

(* If every listed vertex has a predecessor, transitivity turns any
   sufficiently long descending walk into too many distinct vertices. *)
Local Lemma listed_source b bs :
  In b bs -> exists a, In a bs /\ forall c, In c bs -> ~ E c a.
Proof.
  intro inside.
  set (source := fun a => ~ exists c, In c bs /\ E c a).
  assert (decide_source : forall a, {source a} + {~ source a}).
  { intro a. unfold source. destruct (list_witness_dec (fun c => E c a) (fun c => decide_E c a) bs);
      [right; tauto|now left]. }
  destruct (list_witness_dec source decide_source bs) as [(a & present & no_pred)|none].
  - exists a. split; [assumption|]. intros c listed edge. apply no_pred. now exists c.
  - exfalso.
    assert (predecessor : forall a, In a bs -> exists c, In c bs /\ R c a).
    { intros a listed. destruct (list_witness_dec (fun c => E c a) (fun c => decide_E c a) bs)
        as [(c & present & edge)|absent].
      - exists c. auto.
      - exfalso. apply none. now exists a. }
    assert (walk : forall m a, In a bs -> exists cs, length cs = m /\ incl cs bs /\
      NoDup cs /\ (forall c, In c cs -> R c a)).
    { induction m as [|m IH]; intros a listed.
      - exists []. split; [reflexivity|]. split; [intros c []|]. split; [constructor|intros c []].
      - destruct (predecessor a listed) as (d & present & before).
        destruct (IH d present) as (cs & count & subset & distinct & earlier).
        exists (d::cs). split; [cbn; now rewrite count|].
        split.
        + intros c [<-|member]; auto.
        + split.
          * constructor; [|assumption]. intro member. exact (irrefl d (earlier d member)).
          * intros c [<-|member]; [assumption|]. exact (trans c d a (earlier c member) before). }
    destruct (walk (S (length bs)) b inside) as (cs & count & subset & distinct & earlier).
    pose proof (NoDup_incl_length distinct subset). lia.
Qed.

Local Lemma sort_no_backwards bs :
  exists cs, Permutation bs cs /\ no_backwards E cs.
Proof.
  remember (length bs) as size eqn:count. revert bs count.
  induction size as [size IH] using lt_wf_ind.
  intros [|b bs] count.
  - exists []. split; [reflexivity|exact I].
  - destruct (listed_source b (b::bs) ltac:(now left)) as (a & inside & source).
    apply in_split in inside as (prefix & suffix & split).
    assert (shorter : (length (prefix ++ suffix) < size)%nat).
    { rewrite split, length_app in count. rewrite length_app. cbn in count. lia. }
    destruct (IH _ shorter _ eq_refl) as (cs & perm & sorted).
    exists (a::cs). split.
    + rewrite split. apply Permutation_sym. eapply Permutation_trans.
      * apply perm_skip. exact (Permutation_sym perm).
      * apply Permutation_middle.
    + cbn. split; [|assumption]. intros c member.
      apply source. rewrite split. apply (Permutation_in c (Permutation_sym perm)) in member.
      apply in_app_or in member as [member|member]; apply in_or_app; auto. right. now right.
Qed.

End Ordering.

Section Generation.
Context (K : directed_complex) (decide : forall a b : dc_basis K, {a = b} + {a <> b})
  (atom : dc_basis K -> table K) (valid_atom : forall b, basis_atom K b (atom b))
  (R : nat -> dc_basis K -> dc_basis K -> Prop)
  (trans : forall k a b c, R k a b -> R k b c -> R k a c)
  (irrefl : forall k a, ~ R k a a)
  (orients : forall k a b c, (k < dc_degree a)%nat -> (k < dc_degree b)%nat ->
    In c (atom a k true) -> In c (atom b k false) -> R k a b).

Local Lemma atom_dimension n k x b :
  nu_cell K n x -> (k < dc_degree b)%nat -> same_above K k x (atom b) ->
  (dc_degree b <= n)%nat.
Proof.
  intros valid degree same. destruct (Nat.le_gt_cases (dc_degree b) n) as [bound|large]; auto.
  specialize (same (dc_degree b) degree false (fun _ => 1)).
  unfold row in same. rewrite (nu_truncate _ _ _ valid _ _ large),
    (atom_top _ _ _ (valid_atom b)) in same. discriminate.
Qed.

Local Definition overlap k a b :=
  (k < dc_degree a)%nat /\ (k < dc_degree b)%nat /\
  exists c, In c (atom a k true) /\ In c (atom b k false).

Local Lemma overlap_dec k a b : {overlap k a b} + {~ overlap k a b}.
Proof.
  unfold overlap. destruct (k <? dc_degree a)%nat eqn:ha.
  - apply Nat.ltb_lt in ha. destruct (k <? dc_degree b)%nat eqn:hb.
    + apply Nat.ltb_lt in hb.
      destruct (list_witness_dec (fun c => In c (atom b k false))
        (fun c => in_dec decide c (atom b k false)) (atom a k true)).
      * left. auto.
      * right. tauto.
    + apply Nat.ltb_ge in hb. right. lia.
  - apply Nat.ltb_ge in ha. right. lia.
Defined.

Local Lemma overlap_oriented k a b : overlap k a b -> R k a b.
Proof. intros (ha & hb & c & pos & neg). now apply (orients k a b c). Qed.

Local Definition one_or_zero k (x : table K) :=
  same_above K k x (zero_table K) \/
  exists b, (k < dc_degree b)%nat /\ same_above K k x (atom b).

Context (n : nat) (P : table K -> Prop).
Context (respects : forall x y, table_eq K x y -> P x -> P y)
  (on_atoms : forall b, (dc_degree b <= n)%nat -> P (atom b))
  (on_composites : forall k y z, (k < n)%nat -> nu_cell K n y -> nu_cell K n z ->
    matches K k y z -> P y -> P z -> P (compose K k y z)).

(* Split off the first atom. The suffix is shorter, while the peeled
   factor agrees with one atom above k. *)
Local Lemma sorted_sum_generation k x bs :
  (k < n)%nat -> nu_cell K n x ->
  Forall (fun b => (k < dc_degree b <= n)%nat) bs ->
  no_backwards (overlap k) bs ->
  same_above K k x (atom_sum K atom bs) ->
  (forall y, nu_cell K n y -> one_or_zero k y -> P y) -> P x.
Proof.
  intros kn valid bounds. revert x valid.
  induction bounds as [|b bs [above bound] bounds IH]; intros x valid sorted sum lower.
  - apply lower; [exact valid|now left].
  - destruct bs as [|c bs].
    + apply lower; [exact valid|]. right. exists b. split; [exact above|].
      intros i H s f. rewrite (sum i H s f), atom_sum_cons.
      change (row K (atom b) i s f + 0 = row K (atom b) i s f). lia.
    + destruct sorted as [first sorted].
      assert (disjoint : forall a, In a (atom b k false) ->
               ~ In a (atom_sum K atom (c::bs) k true)).
      { intros a inside other. unfold atom_sum in other.
        apply in_flat_map in other as (d & listed & occur).
        apply (first d listed). split.
        - exact (proj1 ((proj1 (Forall_forall _ _)) bounds d listed)).
        - split; [exact above|]. now exists a. }
      assert (degree_bounds : Forall (fun d => (dc_degree d <= n)%nat) (c::bs)).
      { apply Forall_forall. intros d listed. exact (proj2 ((proj1 (Forall_forall _ _)) bounds d listed)). }
      destruct (ordered_table_cut K decide n k x (atom b) (atom_sum K atom (c::bs))
        kn valid (atom_is_balanced K atom valid_atom b n bound)
        (atom_sum_balanced K atom valid_atom n _ degree_bounds)) as
          (y & z & cy & cz & yrows & zrows & matches_yz & composed).
      * intros i H s f. rewrite (sum i H s f). apply atom_sum_cons.
      * exact disjoint.
      * eapply respects; [apply table_eq_sym; exact composed|].
        apply (on_composites k y z kn cy cz matches_yz).
        -- apply lower; [exact cy|]. right. now exists b.
        -- now apply IH.
Qed.

Local Lemma atom_generation_base x : nu_cell K n x -> one_or_zero O x -> P x.
Proof.
  intros valid [zeros|(b & high & same)].
  - assert (row_zero_eq : forall f, row K x O false f = row K x O true f).
    { intro f. specialize (zeros 1%nat ltac:(lia) false (boundary_test K f)).
      rewrite (nu_boundary _ _ _ valid O) in zeros.
      change (row K x O true f - row K x O false f = 0) in zeros. lia. }
    pose proof (nu_augment _ _ _ valid false) as augment.
    change (value (x O false) dc_augmentation = 1) in augment.
    rewrite (augmentation_counts K atom valid_atom _ (nu_grade _ _ _ valid O false)) in augment.
    remember (x O false) as l eqn:eq_l. destruct l as [|b l]; [discriminate|].
    destruct l as [|c l]; [|simpl in augment; lia].
    pose proof (nu_grade _ _ _ valid O false) as grade. rewrite <- eq_l in grade.
    inversion grade as [|? ? degree rest]; subst.
    eapply respects; [|apply (on_atoms b); lia].
    intros i s f. destruct i as [|i].
    + unfold row at 1. pose proof (atom_top _ _ _ (valid_atom b) s) as top.
      rewrite degree in top. rewrite top.
      change (value [b] f = row K x O s f).
      destruct s; [rewrite <- row_zero_eq|]; unfold row; now rewrite <- eq_l.
    + rewrite (zeros (S i) ltac:(lia) s f). unfold row.
      rewrite (nu_truncate _ _ _ (atom_cell _ _ _ (valid_atom b))) by lia. reflexivity.
  - destruct (atom_expansion K decide atom valid_atom n O x b valid high same) as (w & grades & expanded).
    pose proof (expanded false dc_augmentation) as aug.
    rewrite (nu_augment _ _ _ valid false),
      (nu_augment _ _ _ (atom_cell _ _ _ (valid_atom b)) false),
      (augmentation_counts K atom valid_atom w grades) in aug.
    assert (w = []) by (apply length_zero_iff_nil; lia).
    subst w.
    eapply respects; [|apply on_atoms; eapply atom_dimension; eassumption].
    intros [|i] s f.
    + specialize (expanded s f). change (value [] f) with 0 in expanded. lia.
    + symmetry. apply same. lia.
Qed.

Local Lemma atom_generation_step k x :
  (k < n)%nat -> nu_cell K n x -> one_or_zero (S k) x ->
  (forall y, nu_cell K n y -> one_or_zero k y -> P y) -> P x.
Proof.
  intros kn valid congruent lower.
  assert (expansion : exists bs, Forall (fun b => (k < dc_degree b <= n)%nat) bs /\
                    same_above K k x (atom_sum K atom bs)).
  { destruct congruent as [zero|(b & larger & same)].
    - exists (x (S k) false). split.
      + apply Forall_forall. intros b inside.
        pose proof ((proj1 (Forall_forall _ _)) (nu_grade _ _ _ valid (S k) false) b inside).
        cbv beta in *. lia.
      + intros i high s f. destruct (Nat.eq_dec i (S k)) as [->|different].
        * unfold row at 2. rewrite (atom_sum_at_degree K atom valid_atom _ _
            (nu_grade _ _ _ valid (S k) false) s).
          destruct s; [|reflexivity].
          pose proof (zero (S (S k)) ltac:(lia) false (boundary_test K f)) as H.
          rewrite (nu_boundary _ _ _ valid (S k)) in H.
          change (row K x (S k) true f - row K x (S k) false f = 0) in H.
          unfold row in H |- *. lia.
        * rewrite (zero i ltac:(lia) s f). unfold row.
          rewrite (atom_sum_above_degree K atom valid_atom _ _ (nu_grade _ _ _ valid (S k) false)) by lia.
          reflexivity.
    - destruct (atom_expansion K decide atom valid_atom n (S k) x b valid larger same)
        as (w & grades & sums).
      exists (b :: w). split.
      + constructor.
        * split; [lia|eapply atom_dimension; eassumption].
        * apply Forall_forall. intros d inside.
          pose proof ((proj1 (Forall_forall _ _)) grades d inside). cbv beta in *. lia.
      + intros i high s f. rewrite atom_sum_cons.
        destruct (Nat.eq_dec i (S k)) as [->|different].
        * unfold row at 3. rewrite (atom_sum_at_degree K atom valid_atom _ _ grades s).
          apply sums.
        * rewrite (same i ltac:(lia) s f). unfold row at 3.
          rewrite (atom_sum_above_degree K atom valid_atom _ _ grades) by lia.
          change (row K (atom b) i s f = row K (atom b) i s f + 0). lia. }
  destruct expansion as (bs & grades & sum).
  destruct (sort_no_backwards (overlap k) (R k) (overlap_dec k) (overlap_oriented k) (trans k) (irrefl k) bs) as (cs & perm & sorted).
  apply (sorted_sum_generation k x cs kn valid); try assumption.
  - exact (Permutation_Forall perm grades).
  - intros i high s f. rewrite (sum i high s f). apply atom_sum_permutation. exact perm.
Qed.

(* Start with the zero table above n. The level induction replaces an
   agreement above S k with a sorted sum above k. *)
Theorem nu_atom_induction x : nu_cell K n x -> P x.
Proof.
  assert (by_level : forall k x, nu_cell K n x -> one_or_zero k x -> P x).
  { induction k as [|k IH]; [exact atom_generation_base|].
    intros y valid above. destruct (Nat.lt_ge_cases k n) as [high|low].
    - now apply (atom_generation_step k y high valid above).
    - apply IH; [exact valid|]. left. intros i Hi s f. unfold row, zero_table.
      rewrite (nu_truncate _ _ _ valid) by lia. reflexivity. }
  intro valid. apply (by_level n x valid). left.
  intros i Hi s f. unfold row, zero_table.
  now rewrite (nu_truncate _ _ _ valid).
Qed.

End Generation.

Section StrongOrder.
Context (K : directed_complex) (decide : forall a b : dc_basis K, {a = b} + {a <> b})
  (atom : dc_basis K -> table K) (valid_atom : forall b, basis_atom K b (atom b))
  (R : dc_basis K -> dc_basis K -> Prop)
  (trans : forall a b c, R a b -> R b c -> R a c)
  (signed : forall a b, (basis_coefficient decide b (dc_boundary a) < 0 -> R b a) /\
                       (0 < basis_coefficient decide b (dc_boundary a) -> R a b)).

Local Lemma positive_value_witness {B : Type} (xs : list B) (f : B -> Z) :
  0 < value xs f -> exists b, In b xs /\ 0 < f b.
Proof.
  induction xs as [|b xs IH]; [cbn; lia|].
  unfold value in *. rewrite evaluate_positive_cons.
  intro sum. destruct (0 <? f b) eqn:compare.
  - apply Z.ltb_lt in compare.
    exists b. split; [now left|exact compare].
  - apply Z.ltb_ge in compare.
    destruct (IH ltac:(lia)) as (a & inside & H). exists a. split; [now right|exact H].
Qed.

Local Lemma atom_step b i c s :
  (i < dc_degree b)%nat -> In c (atom b i s) ->
  exists a, In a (atom b (S i) s) /\ (if s then R a c else R c a).
Proof.
  intros below inside.
  pose proof (atom_disjoint _ _ _ (valid_atom b) i below c) as disjoint.
  pose proof (nu_boundary _ _ _ (atom_cell _ _ _ (valid_atom b)) i s
      (fun a => if decide a c then 1 else 0)) as boundary.
  unfold row in boundary at 2 3. rewrite !evaluate_positive_occ in boundary.
  destruct s.
  - assert (negative : count_occ decide (atom b i false) c = O).
    { apply (count_occ_not_In decide). intro occurs. exact (disjoint occurs inside). }
    apply (count_occ_In decide) in inside.
    assert (positive : 0 < row K (atom b) (S i) true
      (boundary_test K (fun a => if decide a c then 1 else 0))) by lia.
    apply positive_value_witness in positive as (a & listed & sign).
    exists a. split; [exact listed|]. now apply (proj2 (signed a c)).
  - apply disjoint in inside as absent.
    apply (count_occ_not_In decide) in absent. apply (count_occ_In decide) in inside.
    assert (positive : 0 < value (atom b (S i) false)
      (fun a => - boundary_test K (fun a' => if decide a' c then 1 else 0) a)).
    { unfold value. change (fun a => - boundary_test K (fun a' => if decide a' c then 1 else 0) a)
         with (fun a => (-1) * boundary_test K (fun a' => if decide a' c then 1 else 0) a).
      rewrite evaluate_factor_left. unfold row in boundary. lia. }
    apply positive_value_witness in positive as (a & listed & sign).
    exists a. split; [exact listed|]. apply (proj1 (signed a c)).
    change (0 < - basis_coefficient decide c (dc_boundary a)) in sign. lia.
Qed.

Lemma strong_order_orients_atoms k b c s :
  (k < dc_degree b)%nat -> In c (atom b k s) ->
  if s then R b c else R c b.
Proof.
  assert (by_height : forall h k, (k + S h = dc_degree b)%nat ->
      forall c s, In c (atom b k s) -> if s then R b c else R c b).
  { induction h as [|h IH]; intros i height a t inside.
    - destruct (atom_step b i a t ltac:(lia) inside) as (d & listed & order).
      replace (S i) with (dc_degree b) in listed by lia.
      rewrite (atom_top _ _ _ (valid_atom b)) in listed.
      destruct listed as [->|[]]. exact order.
    - destruct (atom_step b i a t ltac:(lia) inside) as (d & listed & order).
      pose proof (IH (S i) ltac:(lia) d t listed) as path.
      destruct t; eapply trans; eassumption. }
  intros low inside. apply (by_height (dc_degree b - S k)%nat k); [lia|exact inside].
Qed.

End StrongOrder.

Theorem nu_atom_induction_strong K decide n (P : table K -> Prop) :
  unital_basis K -> strongly_loop_free K decide ->
  (forall x y, table_eq K x y -> P x -> P y) ->
  (forall b a, (dc_degree b <= n)%nat -> basis_atom K b a -> P a) ->
  (forall k y z, (k < n)%nat -> nu_cell K n y -> nu_cell K n z ->
     matches K k y z -> P y -> P z -> P (compose K k y z)) ->
  forall x, nu_cell K n x -> P x.
Proof.
  intros unital (R & irrefl & trans & signed) respects on_atoms on_composites.
  set (atom := canonical_atom_table K decide).
  pose proof (canonical_basis_atoms K decide unital) as valid_atom.
  change (forall b, basis_atom K b (atom b)) in valid_atom.
  apply (nu_atom_induction K decide atom valid_atom (fun _ => R)); auto.
  intros k a b c degree_a degree_b pos neg.
  pose proof (strong_order_orients_atoms K decide atom valid_atom R trans signed k a c true degree_a pos) as ac.
  pose proof (strong_order_orients_atoms K decide atom valid_atom R trans signed k b c false degree_b neg) as cb.
  exact (trans a c b ac cb).
  intros b degree. now apply (on_atoms b).
Qed.
