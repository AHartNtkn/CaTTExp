(* The coherence rule accepts the composites of SortedWords.v in every dimension.

   The composite of sort m of a p-cell and a q-cell is a coherence over two glued disks
   with ≡ at the levels from m on. Let M = m - 1.
   - [glued_pairs]: contraction leaves the disk of dimension M if k ≥ M, and otherwise the two disks of
     dimensions min(p, M) and min(q, M), glued along the same cell. κ keeps the variables below
     dimension M. It sends the two variables of a dimension n ≥ M to one cell, which is refl of the one before ([value]).
   - [values_face]: so κ sends the source and the target of a composite of dimension > M to the same
     term h, and its type becomes h ≡ h.
   - [composite_accepted]: CaTT's condition holds for h ≡ h. If the type of h has a level ≡, it is of the form
     h' ≡ h', and [join_above] goes up from there. If not, h is the composite of
     arrows, and it uses every variable of the glued disks ([composite_full]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Subst Pasting PastingCheck GraySupport GraySupportFacts StrictFaces StrictReach StrictComplex Surface.Words Surface.Composites Surface.CompositeSide Surface.CompositeFull.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Dag Core.Contract Core.ContractDeep Core.ContractOrder Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.ContractPaths Core.PairContexts Core.Raise.
Import ListNotations.
Module C := CaTTExp.Surface.Composites.
Module CS := CaTTExp.Surface.CompositeSide.
Local Abbreviation E := Empty_set.
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation right := W.right_variable.

Section Values.
Context {K : Type} (rule : coh_name -> K) (M : nat).
Local Abbreviation m := (S M).
Local Abbreviation up_ty := (up_ty rule m). Local Abbreviation up_tm := (up_tm rule m). Local Abbreviation up_ctx := (up_ctx rule m). Local Abbreviation up_sub := (up_sub rule m).
Local Abbreviation level_ty := (level_ty (K := K) m).
Local Abbreviation refl_ := (refl_ rule).

(* The n-source of a disk with the variables [name], after contraction, and its type.
   Up to dimension M it is a variable, and then it is refl of the one before. *)
Fixpoint low (name : nat -> nat) n : Ty K * Tm K := match n with
  | 0 => (star, var (name 0))
  | S n => let '(A, a) := low name n in if m <=? S n then (eqv A a a, refl_ A a) else (arr A (var (name (2 * n))) (var (name (2 * n + 1))), var (name (2 * S n))) end.
Definition low_ty name n := fst (low name n).
Definition low_tm name n := snd (low name n).
(* What contraction sends the variable 2n + e of the disk to *)
Definition value name n e : Tm K := if m <=? S n then low_tm name n else var (name (2 * n + e)).
Lemma low_var name n : n <= M -> low_tm name n = var (name (2 * n)).
Proof. destruct n as [|n]; [reflexivity|]. intros le. unfold low_tm. cbn [low]. destruct (low name n) as [A a]. now rewrite (proj2 (Nat.leb_gt _ _)) by lia. Qed.
Lemma value_var name n e : n < M -> value name n e = var (name (2 * n + e)).
Proof. intros lt. unfold value. now rewrite (proj2 (Nat.leb_gt _ _)) by lia. Qed.
Lemma value_low name n e : M <= n -> value name n e = low_tm name n.
Proof. intros le. unfold value. now rewrite (proj2 (Nat.leb_le _ _)) by lia. Qed.
Lemma value_zero name n : value name n 0 = low_tm name n.
Proof. destruct (Nat.lt_ge_cases n M); [rewrite value_var, low_var by lia; now rewrite Nat.add_0_r|now apply value_low]. Qed.
Lemma low_ty_step name n : low_ty name (S n) = level_ty (S n) (low_ty name n) (value name n 0) (value name n 1).
Proof.
  unfold level_ty, value, low_ty, low_tm. cbn [low]. destruct (low name n) as [A a]. destruct (m <=? S n); cbn [fst snd]; [reflexivity|]. now rewrite Nat.add_0_r.
Qed.
Lemma low_tm_step name n : M <= n -> low_tm name (S n) = refl_ (low_ty name n) (low_tm name n).
Proof. intros le. unfold low_ty, low_tm. cbn [low]. destruct (low name n) as [A a]. now rewrite (proj2 (Nat.leb_le _ _)) by lia. Qed.
Lemma up_globe name n : up_ty (W.globe name (S n)) = level_ty (S n) (up_ty (W.globe name n)) (var (name (2 * n))) (var (name (2 * n + 1))).
Proof. cbn. now rewrite W.dim_globe. Qed.
Lemma low_globe name n : n <= M -> low_ty name n = up_ty (W.globe name n).
Proof. induction n as [|n IH]; intros le; [reflexivity|]. rewrite low_ty_step, up_globe, IH by lia. rewrite !value_var by lia. now rewrite Nat.add_0_r. Qed.
Lemma low_same f g n e : (forall i, i <= 2 * n + e -> f i = g i) -> value f n e = value g n e.
Proof.
  intros same. unfold value. destruct (m <=? S n) eqn:le; [|now rewrite same by lia]. apply Nat.leb_le in le.
  assert (all : forall j, j <= n -> low f j = low g j); [|unfold low_tm; now rewrite all by lia].
  induction j as [|j IH]; intros small; cbn [low]; [now rewrite same by lia|]. rewrite IH by lia. destruct (low g j). now rewrite !same by lia.
Qed.
Lemma globe_value name name' n k : (forall j e, j < n -> e < 2 -> sub_lookup k (name (2 * j + e)) = value name' j e) -> subst_ty (up_ty (W.globe name n)) k = low_ty name' n.
Proof.
  induction n as [|n IH]; intros vals; [reflexivity|]. rewrite up_globe, level_subst, IH by (intros; apply vals; lia). cbn [subst_tm]. rewrite low_ty_step.
  rewrite <- (Nat.add_0_r (2 * n)) at 1. now rewrite !vals by lia.
Qed.

(* ** The glued disks after contraction *)
Definition within n p e := n < p /\ e < 2 \/ n = p /\ e = 0.
Definition name2 k p : nat -> nat := if k <? M then right k (Nat.min p M) else id.
Definition left_ctx k p q : Old.Ctx E := if k <? M then W.glued k (Nat.min p M) (Nat.min q M) else W.disk M.
(* The values of κ *)
Record values k p q (s : Sub K) : Prop := {
  values_len : sub_len s = 2 * p + 1 + 2 * (q - k);
  values_first : forall j e, within j p e -> sub_lookup s (2 * j + e) = value id j e;
  values_second : forall j e, within j q e -> sub_lookup s (right k p (2 * j + e)) = value (name2 k p) j e }.
Lemma name2_low k p i : i < 2 * k -> name2 k p i = i.
Proof. intros lt. unfold name2. destruct (k <? M); [now apply C.name_low|reflexivity]. Qed.
Lemma value_mid k p : value id k 1 = value (name2 k p) k 0.
Proof.
  unfold name2. destruct (Nat.ltb_spec k M) as [lt|le]; [|now rewrite !value_low by lia]. rewrite !value_var by lia. now rewrite Nat.add_0_r, C.name_mid.
Qed.

Section Typed.
Context (T : table K).
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation pairs := (pairs rule T).

(* One more pair on a disk *)
Definition grown n (G : Ctx K) name : Ctx K := if m <=? S n then G else extend (extend G (up_ty (W.globe name n))) (up_ty (W.globe name (S n))).
Lemma pair_disk D G k n name name' : pairs D G k -> ok_ty D (up_ty (W.globe name n)) -> ok_tm D (var (name (2 * n))) (up_ty (W.globe name n)) ->
  (forall j e, within j n e -> sub_lookup k (name (2 * j + e)) = value name' j e) -> name (2 * n + 1) = len D ->
  (S n < m -> name' (2 * n + 1) = len G /\ name' (2 * S n) = S (len G)) ->
  pairs (extend (extend D (up_ty (W.globe name n))) (up_ty (W.globe name (S n)))) (grown n G name') (sub_extend (sub_extend k (value name' n 1)) (value name' (S n) 0)).
Proof.
  intros p dX da vals top top'. assert (X : subst_ty (up_ty (W.globe name n)) k = low_ty name' n) by (apply globe_value; intros; apply vals; left; lia).
  assert (a : subst_tm (var (name (2 * n))) k = value name' n 0) by (cbn [subst_tm]; rewrite <- (Nat.add_0_r (2 * n)); apply vals; right; lia).
  rewrite up_globe, top. unfold grown, Raise.level_ty. destruct (m <=? S n) eqn:le.
  - apply Nat.leb_le in le. rewrite (value_low name' n 1), (value_zero name' (S n)), low_tm_step by lia. rewrite value_zero in a. rewrite <- X, <- a. apply pair_cell; auto. rewrite ?last_subst. apply up_last.
  - apply Nat.leb_gt in le. destruct (top' le) as [t1 t2]. rewrite (value_var name' n 1), t1, (value_zero name' (S n)), low_var, t2 by lia. rewrite value_zero, low_var in a by lia.
    rewrite up_globe. unfold Raise.level_ty. rewrite (proj2 (Nat.leb_gt _ _) le), t1, <- (low_globe name' n), <- X, <- a by lia. apply pair_arrow; auto. apply up_arrows. rewrite W.dim_globe. lia.
Qed.
Lemma disk_pairs n : { k & (pairs (up_ctx (W.disk n)) (up_ctx (W.disk (Nat.min n M))) k * (sub_len k = (2 * n + 1)%nat) * (forall j e, within j n e -> sub_lookup k (2 * j + e)%nat = value id j e))%type }.
Proof.
  induction n as [|n [k [[p L] vals]]].
  - exists (ids 1). split; [split; [exact (pair_point rule T)|reflexivity]|]. intros j e [[]|[-> ->]]; [lia|]. rewrite value_zero, low_var by lia. reflexivity.
  - destruct (raised_dangling rule m T rows name_refl _ _ _ (C.disk_dangling (K := E) n)) as [[_ dX] da].
    pose proof (pair_disk _ _ _ n id id p dX da vals) as next. rewrite !up_len, !C.disk_len in next. specialize (next eq_refl ltac:(intros; rewrite Nat.min_l by lia; lia)).
    eexists. split; [split|].
    + replace (up_ctx (W.disk (Nat.min (S n) M))) with (grown n (up_ctx (W.disk (Nat.min n M))) id); [exact next|]. unfold grown. destruct (Nat.leb_spec m (S n)).
      * now rewrite !Nat.min_r by lia.
      * now rewrite !Nat.min_l by lia.
    + cbn [sub_len]. lia.
    + intros j e w. assert (cases : within j n e \/ j = n /\ e = 1 \/ j = S n /\ e = 0) by (unfold within in *; lia). destruct cases as [old|[[-> ->]|[-> ->]]].
      * rewrite !sub_before by (cbn [sub_len]; unfold within in old; lia). now apply vals.
      * rewrite sub_before by (cbn [sub_len]; lia). apply sub_last. exact L.
      * apply sub_last. cbn [sub_len]. lia.
Qed.
Lemma glued_pairs k p q : k < p -> k < q -> { s & (pairs (up_ctx (W.glued k p q)) (up_ctx (left_ctx k p q)) s * values k p q s)%type }.
Proof.
  intros lt lt'. assert (all : forall n, { s & (pairs (up_ctx (W.glued_from k p n)) (up_ctx (if k <? M then W.glued_from k (Nat.min p M) (Nat.min (k + n) M - k) else W.disk M)) s * values k p (k + n) s)%type }).
  { induction n as [|n [s [pr [L first second]]]].
    - destruct (disk_pairs p) as [s [[pr L] vals]]. exists s. split.
      + rewrite Nat.add_0_r. destruct (k <? M) eqn:g; [apply Nat.ltb_lt in g|apply Nat.ltb_ge in g]; [rewrite (Nat.min_l k M), Nat.sub_diag by lia; exact pr|]. now rewrite Nat.min_r in pr by lia.
      + constructor; [lia|exact vals|]. intros j e w. rewrite Nat.add_0_r in w. destruct w as [[l two]|[-> ->]].
        * rewrite C.name_low, vals by (try left; lia). apply low_same. intros i small. symmetry. apply name2_low. lia.
        * rewrite Nat.add_0_r, C.name_mid, vals by (left; lia). apply value_mid.
    - destruct (raised_dangling rule m T rows name_refl _ _ _ (C.glued_dangling (K := E) k p n lt)) as [[_ dX] da].
      pose proof (pair_disk _ _ s (k + n) (right k p) (name2 k p) pr dX da second) as next. rewrite !up_len, C.glued_len in next.
      specialize (next ltac:(unfold W.right_variable; destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)), (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia)).
      assert (tops : S (k + n) < m -> name2 k p (2 * (k + n) + 1) = Old.len (if k <? M then W.glued_from (K := E) k (Nat.min p M) (Nat.min (k + n) M - k) else W.disk M) /\
        name2 k p (2 * S (k + n)) = S (Old.len (if k <? M then W.glued_from (K := E) k (Nat.min p M) (Nat.min (k + n) M - k) else W.disk M))).
      { intros small. unfold name2. rewrite (proj2 (Nat.ltb_lt k M)) by lia. rewrite C.glued_len, !C.name_high by lia. lia. }
      specialize (next tops). eexists. split.
      + rewrite Nat.add_succ_r. replace (up_ctx (if k <? M then W.glued_from k (Nat.min p M) (Nat.min (S (k + n)) M - k) else W.disk M)) with
          (grown (k + n) (up_ctx (if k <? M then W.glued_from k (Nat.min p M) (Nat.min (k + n) M - k) else W.disk M)) (name2 k p)); [exact next|].
        unfold grown. destruct (Nat.leb_spec m (S (k + n))).
        * now rewrite (Nat.min_r (k + n)), (Nat.min_r (S (k + n))) by lia.
        * unfold name2. rewrite (proj2 (Nat.ltb_lt k M)) by lia. rewrite (Nat.min_l (k + n)), (Nat.min_l (S (k + n))) by lia. replace (S (k + n) - k) with (S (k + n - k)) by lia. cbn [W.glued_from Raise.up_ctx].
          now replace (k + (k + n - k)) with (k + n) by lia.
      + constructor; [cbn [sub_len]; lia| |].
        * intros j e w. rewrite !sub_before by (cbn [sub_len]; unfold within in w; lia). now apply first.
        * intros j e w. assert (cases : within j (k + n) e \/ j = k + n /\ e = 1 \/ j = S (k + n) /\ e = 0) by (unfold within in *; lia). destruct cases as [old|[[-> ->]|[-> ->]]].
          -- assert (right k p (2 * j + e) < sub_len s) by (rewrite L; unfold within in old; unfold W.right_variable; destruct (Nat.ltb_spec (2 * j + e) (2 * k)), (Nat.eqb_spec (2 * j + e) (2 * k)); lia).
             rewrite !sub_before by (cbn [sub_len]; lia). now apply second.
          -- assert (right k p (2 * (k + n) + 1) = sub_len s) by (rewrite L; unfold W.right_variable; destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)), (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia).
             rewrite sub_before by (cbn [sub_len]; lia). now apply sub_last.
          -- apply sub_last. cbn [sub_len]. rewrite C.name_high by lia. lia. }
  destruct (all (q - k)) as [s [pr vals]]. replace (k + (q - k)) with q in * by lia. exists s. split; [exact pr|exact vals].
Qed.
End Typed.

(* ** The values determine κ, and the faces of a composite are sent to the same terms *)
Lemma values_same k p q s s' : k < p -> k < q -> values k p q s -> values k p q s' -> s = s'.
Proof.
  intros lt lt' [L f g] [L' f' g']. apply sub_ext; [congruence|]. intros i small. rewrite L in small.
  assert (small' : i < Old.len (W.glued (K := E) k p q)) by (unfold W.glued; rewrite C.glued_len; lia).
  destruct (CS.variable_cases k p q i lt ltac:(lia) small') as (n & e & [[w ->]|[w ->]]).
  - now rewrite f, f' by exact w.
  - now rewrite g, g' by exact w.
Qed.
Lemma values_ids k p q : k < p -> k < q -> Nat.max p q <= M -> values k p q (ids (2 * p + 1 + 2 * (q - k))).
Proof.
  intros lt lt' le. constructor; [apply ids_len| |]; intros j e w; rewrite ids_lookup.
  - unfold value. destruct (Nat.leb_spec m (S j)); [|reflexivity]. rewrite low_var by (unfold within in w; lia). f_equal. unfold within in w. lia.
  - unfold name2. rewrite (proj2 (Nat.ltb_lt k M)), Nat.min_l by lia. unfold value. destruct (Nat.leb_spec m (S j)); [|reflexivity]. rewrite low_var by (unfold within in w; lia). do 2 f_equal. unfold within in w. lia.
Qed.
Lemma values_face k p q side s : k < W.first_face p q -> k < W.second_face p q -> side < 2 -> p = S k \/ q = S k -> m <= Nat.max p q ->
  values k p q s -> values k (W.first_face p q) (W.second_face p q) (compose (up_sub (W.face_sub k p q side)) s).
Proof.
  intros lt lt' two thin big [L f g]. pose proof (CS.face_cases k p q lt lt' thin) as cases. set (p' := W.first_face p q) in *. set (q' := W.second_face p q) in *.
  assert (len_ : Old.sub_len _ (W.face_sub (K := E) k p q side) = 2 * p' + 1 + 2 * (q' - k)) by (apply W.face_sub_len; lia).
  assert (at_ : forall i, i < 2 * p' + 1 + 2 * (q' - k) -> sub_lookup (compose (up_sub (W.face_sub k p q side)) s) i = sub_lookup s (CS.face_name k p q side i)).
  { intros i small. rewrite compose_at by (rewrite up_sub_len; lia). rewrite up_sub_lookup, CS.face_values by (assumption || lia). reflexivity. }
  assert (same : name2 k p' = name2 k p) by (unfold name2; destruct (Nat.ltb_spec k M); [f_equal; lia|reflexivity]).
  constructor; [now rewrite compose_len, up_sub_len|..]; intros j e w.
  - rewrite at_ by (unfold within in w; lia). destruct (Nat.eq_dec j p') as [->|ne]; [|rewrite CS.face_first by (auto; unfold within in w; lia); apply f; unfold within in *; lia].
    assert (e = 0) as -> by (unfold within in w; lia). destruct cases as [c|c].
    + rewrite CS.face_first by (auto; lia). apply f. right. lia.
    + pose proof (CS.face_spec k p q side (2 * p' + 0) lt lt') as n. cbn zeta in n. fold p' q' in n. replace (CS.face_name k p q side (2 * p' + 0)) with (2 * p' + side) by lia.
      rewrite f by (left; lia). now rewrite !value_low by lia.
  - assert (small : right k p' (2 * j + e) < 2 * p' + 1 + 2 * (q' - k)) by (apply W.right_variable_below; unfold within in w; lia).
    rewrite at_ by exact small. rewrite same. destruct (Nat.eq_dec j q') as [->|ne]; [|rewrite CS.face_second by (auto; unfold within in w; lia); apply g; unfold within in *; lia].
    assert (e = 0) as -> by (unfold within in w; lia). destruct cases as [c|c].
    + pose proof (CS.face_spec k p q side (right k p' (2 * q' + 0)) lt lt') as n. cbn zeta in n. fold p' q' in n. assert (n' : CS.face_name k p q side (right k p' (2 * q' + 0)) = right k p (2 * q' + side)).
      { pose proof (C.name_high k p' (2 * q' + 0) ltac:(lia)). pose proof (C.name_high k p (2 * q' + side) ltac:(lia)). lia. }
      rewrite n'.
      rewrite g by (left; lia). now rewrite !value_low by lia.
    + rewrite CS.face_second by (auto; lia). apply g. right. lia.
Qed.
Lemma left_face k p q : k < W.first_face p q -> k < W.second_face p q -> p = S k \/ q = S k -> m <= Nat.max p q ->
  left_ctx k (W.first_face p q) (W.second_face p q) = left_ctx k p q.
Proof.
  intros lt lt' thin big. pose proof (CS.face_cases k p q lt lt' thin) as cases. unfold left_ctx. destruct (Nat.ltb_spec k M); [f_equal; lia|reflexivity].
Qed.

(* ** Reading: below level m nothing is raised, and shapes are read as they were *)
Lemma up_in : (forall (A : Old.Ty E) n, CaTTExp.Subst.scoped_ty n A -> ty_in n (up_ty A) = true).
Proof.
  assert (both : (forall (t : Old.Tm E) n, CaTTExp.Subst.scoped_tm n t -> tm_in n (up_tm t) = true) /\ (forall (s : Old.Sub E) n, CaTTExp.Subst.scoped_sub n s -> sub_in n (up_sub s) = true)).
  { pose proof (Old.syntax_data_ind E (fun _ => True) (fun t => forall n, CaTTExp.Subst.scoped_tm n t -> tm_in n (up_tm t) = true) (fun _ => True) (fun s => forall n, CaTTExp.Subst.scoped_sub n s -> sub_in n (up_sub s) = true) (fun _ => True)) as all.
    split; apply all; cbn; intros; try exact I; try match goal with k : E |- _ => destruct k end; auto.
    all: try (now apply Nat.ltb_lt); try (rewrite andb_true_iff; intuition auto; fail).
    all: unfold coh_at; destruct (m <=? _); [apply coherence_in; auto|cbn; auto]. }
  destruct both as [tm sb]. induction A as [|B IH t u]; intros n; cbn; [reflexivity|]. intros (a & b & c). unfold Raise.level_ty. destruct (m <=? _); cbn; rewrite IH, !tm by assumption; reflexivity.
Qed.
Lemma lift_globe name n : n <= M -> up_ty (W.globe name n) = lift_ty (W.globe name n).
Proof. induction n as [|n IH]; intros le; [reflexivity|]. rewrite up_globe, IH by lia. unfold Raise.level_ty. now rewrite (proj2 (Nat.leb_gt _ _)) by lia. Qed.
Lemma lift_disk n : n <= M -> up_ctx (W.disk n) = lift_ctx (W.disk n).
Proof. induction n as [|n IH]; intros le; [reflexivity|]. cbn [W.disk Raise.up_ctx lift_ctx]. now rewrite IH, !lift_globe by lia. Qed.
Lemma lift_glued k p q : k < p -> k < q -> p <= M -> q <= M -> up_ctx (W.glued k p q) = lift_ctx (W.glued k p q).
Proof.
  intros lt lt' le le'. unfold W.glued. assert (all : forall n, k + n <= M -> up_ctx (W.glued_from k p n) = lift_ctx (W.glued_from k p n)); [|apply all; lia].
  induction n as [|n IH]; intros small; [now apply lift_disk|]. cbn [W.glued_from Raise.up_ctx lift_ctx]. now rewrite IH, !lift_globe by lia.
Qed.
Lemma lift_list ts s : Forall (fun t => exists i, t = Old.var (K := E) i) ts -> up_sub s = lift_sub s -> up_sub (W.of_list ts s) = lift_sub (W.of_list ts s).
Proof. intros all. revert s. induction all as [|t ts [i ->] all IH]; intros s e; [exact e|]. apply IH. cbn. now rewrite e. Qed.
Lemma lift_face k p q side : up_sub (W.face_sub k p q side) = lift_sub (W.face_sub k p q side).
Proof.
  unfold W.face_sub, W.glue_sub, W.disk_names. cbv zeta. apply lift_list; [|reflexivity]. apply Forall_app. split; [|apply W.Forall_skipn]; apply Forall_forall; intros t h; apply in_map_iff in h as (i & <- & _); eauto.
Qed.
Lemma lift_composite fuel k p q : k < p -> k < q -> p + q <= fuel -> Nat.max p q <= M -> up_ty (W.composite_type fuel k p q) = lift_ty (W.composite_type fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' enough le; [reflexivity|].
  destruct (W.composite_type_step (K := E) fuel k p q lt lt') as [(-> & -> & ->)|(low1 & low2 & ->)].
  - unfold W.stacked_type. cbn [Raise.up_ty lift_ty Raise.up_tm lift_tm]. rewrite W.dim_globe, lift_globe by lia. unfold Raise.level_ty. now rewrite (proj2 (Nat.leb_gt _ _)) by lia.
  - pose proof (W.first_face_below p q). pose proof (W.second_face_below p q).
    assert (drop : W.first_face p q + W.second_face p q <= fuel /\ Nat.max (W.first_face p q) (W.second_face p q) < Nat.max p q) by (unfold W.first_face, W.second_face in *; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
    unfold W.faces_type. cbv zeta. pose proof (W.dim_composite (K := E) fuel k _ _ low1 low2 ltac:(lia)) as d. pose proof (IH _ _ low1 low2 ltac:(lia) ltac:(lia)) as same.
    set (A := W.composite_type fuel k (W.first_face p q) (W.second_face p q)) in *. cbn [lift_ty lift_tm]. rewrite up_arr, !up_coh, W.dim_subst, d, (proj1 (up_subst rule m)), (proj1 lift_subst), !same, !lift_face, lift_glued by lia.
    unfold coh_at, Raise.level_ty. now rewrite !(proj2 (Nat.leb_gt _ _)) by lia.
Qed.
Lemma read_lift : (forall A, read_ty (lift_ty (K := K) A) = A) /\ (forall t, read_tm (lift_tm (K := K) t) = t) /\ (forall G, read_ctx (lift_ctx (K := K) G) = G) /\ (forall s, read_sub (lift_sub (K := K) s) = s).
Proof.
  pose proof (Old.syntax_data_ind E (fun A => read_ty (lift_ty (K := K) A) = A) (fun t => read_tm (lift_tm (K := K) t) = t)
    (fun G => read_ctx (lift_ctx (K := K) G) = G) (fun s => read_sub (lift_sub (K := K) s) = s) (fun _ => True)) as all.
  repeat split; apply all; cbn; intros; try exact I; try match goal with k : E |- _ => destruct k end; congruence.
Qed.
Lemma left_lift k p q : k < p -> k < q -> up_ctx (left_ctx k p q) = lift_ctx (left_ctx k p q).
Proof. intros lt lt'. unfold left_ctx. destruct (Nat.ltb_spec k M); [apply lift_glued; lia|now apply lift_disk]. Qed.
Lemma left_pasting k p q : k < p -> k < q -> Pasting.pasting (left_ctx k p q).
Proof. intros lt lt'. unfold left_ctx. destruct (k <? M) eqn:c; [apply C.glued_pasting; apply Nat.ltb_lt in c; lia|apply C.disk_pasting]. Qed.
Lemma left_accept k p q A : k < p -> k < q -> side (up_ctx (left_ctx k p q)) A = true -> globular_accept (up_ctx (left_ctx k p q)) A = true.
Proof.
  intros lt lt' s. unfold globular_accept. rewrite s, andb_true_r. rewrite (left_lift k p q lt lt'), lift_pure_ctx. cbn [andb].
  unfold is_pasting. rewrite (proj1 (proj2 (proj2 plain_lift))). exact (PastingCheck.check_pasting_complete Side.no_name _ (left_pasting k p q lt lt')).
Qed.

(* ** The side condition after contraction *)
Lemma arrows_globe n : n <= M -> arrows n = up_ty (W.globe id n).
Proof.
  induction n as [|n IH]; intros le; [reflexivity|]. rewrite up_globe, <- IH by lia. unfold Raise.level_ty. rewrite (proj2 (Nat.leb_gt _ _)) by lia. cbn [arrows]. f_equal; f_equal; cbn beta; lia.
Qed.
Lemma tower_disk n : n <= M -> tower_ctx (K := K) n 0 = up_ctx (W.disk n).
Proof.
  unfold tower_ctx, disk. induction n as [|n IH]; intros le; [reflexivity|]. pose proof (generic_of (K := K) n 0) as g. pose proof (generic_of (K := K) (S n) 0) as g'. cbn [shape] in *.
  rewrite g' in *. unfold poles. cbn [sphere_at arrows]. rewrite (proj1 (sphere_arrows n)). cbn [fst]. rewrite g in IH. cbn [W.disk Raise.up_ctx]. rewrite <- IH, <- !arrows_globe by lia. reflexivity.
Qed.
Lemma low_tower i : low_ty id (M + i) = type_at refl_ M i /\ low_tm id (M + i) = cell_at refl_ M i.
Proof.
  induction i as [|i [a b]].
  - rewrite Nat.add_0_r, low_globe, low_var by lia. split; [symmetry; now apply arrows_globe|]. unfold cell_at. cbn [tower snd]. f_equal. lia.
  - rewrite Nat.add_succ_r. split.
    + rewrite low_ty_step, value_zero, value_low, a, b, type_step by lia. unfold Raise.level_ty. now rewrite (proj2 (Nat.leb_le _ _)) by lia.
    + now rewrite low_tm_step, a, b, cell_step by lia.
Qed.
Lemma read_disk n : W.disk (K := E) n = DesArity.disk n.
Proof.
  assert (ty : forall n, W.globe (K := E) id n = DesArity.disk_ty n) by (clear; induction n as [|n IH]; [reflexivity|]; cbn [W.globe DesArity.disk_ty]; rewrite IH; do 2 f_equal; lia).
  induction n as [|n IH]; [reflexivity|]. cbn [W.disk DesArity.disk]. now rewrite IH, !ty.
Qed.
Definition joined (G : Old.Ctx E) (A : Ty K) := forall X, GraySupport.gray_coherence G (read_ty A) X X = true.
Theorem composite_accepted fuel k p q s : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> m <= Nat.max p q -> values k p q s ->
  exists C a b, subst_ty (up_ty (W.composite_type fuel k p q)) s = eqv C a b /\ side (up_ctx (left_ctx k p q)) (eqv C a b) = true /\ joined (left_ctx k p q) (eqv C a b).
Proof.
  revert p q s. induction fuel as [|fuel IH]; intros p q s lt lt' thin enough big vals; [lia|].
  destruct (W.composite_type_step (K := E) fuel k p q lt lt') as [(-> & -> & ->)|(low1 & low2 & ->)].
  - (* two disks of dimension k + 1 *)
    assert (le : M <= k) by lia. unfold left_ctx. rewrite (proj2 (Nat.ltb_ge k M) le). exists (low_ty id k), (low_tm id k), (low_tm id k).
    destruct (low_tower (k - M)) as [a b]. replace (M + (k - M)) with k in a, b by lia. rewrite a, b, <- type_step. split; [|split].
    + rewrite type_step, <- a, <- b. unfold W.stacked_type. cbn [Raise.up_ty Raise.up_tm]. rewrite W.dim_globe, level_subst. destruct vals as [_ f g].
      rewrite (globe_value id id k s) by (intros; apply f; unfold within; lia). cbn [subst_tm]. rewrite <- (Nat.add_0_r (2 * k)) at 1. rewrite f, g by (unfold within; lia).
      unfold Raise.level_ty. rewrite (proj2 (Nat.leb_le _ _)) by lia. rewrite !value_low by lia. unfold name2. now rewrite (proj2 (Nat.ltb_ge k M) le).
    + rewrite <- tower_disk by lia. apply refl_side.
    + intros X. rewrite read_disk. apply join; [lia|reflexivity|discriminate].
  - pose proof (CS.face_cases k p q low1 low2 thin) as cases. pose proof (values_face k p q 0 s low1 low2 ltac:(lia) thin big vals) as v0. pose proof (values_face k p q 1 s low1 low2 ltac:(lia) thin big vals) as v1.
    pose proof (left_face k p q low1 low2 thin big) as same. pose proof (values_same k _ _ _ _ low1 low2 v1 v0) as eq.
    set (p' := W.first_face p q) in *. set (q' := W.second_face p q) in *. set (r := compose (up_sub (W.face_sub k p q 0)) s) in *.
    pose proof (W.dim_composite (K := E) fuel k p' q' low1 low2 ltac:(lia)) as d. unfold W.faces_type. cbv zeta. fold p' q'.
    pose proof (W.composite_scoped (K := E) fuel k p' q' low1 low2) as scoped.
    set (A := W.composite_type fuel k p' q') in *. set (h := coh_at rule m (Old.dim _ A) (up_ctx (W.glued k p' q')) (up_ty A) r).
    assert (type : subst_ty (up_ty (Old.arr (Old.subst_ty A (W.face_sub k p q 0)) (Old.coh (W.glued k p' q') A (W.face_sub k p q 0)) (Old.coh (W.glued k p' q') A (W.face_sub k p q 1)))) s = eqv (subst_ty (up_ty A) r) h h).
    { rewrite up_arr, !up_coh, level_subst, W.dim_subst, d, (proj1 (up_subst rule m)), !coh_at_subst, eq. fold r. rewrite (proj1 assoc) by (apply up_in; rewrite up_sub_len, W.face_sub_len by lia; exact scoped).
      fold r. unfold h, Raise.level_ty. rewrite (proj2 (Nat.leb_le m (S _))) by lia. now rewrite d. }
    exists (subst_ty (up_ty A) r), h, h. split; [exact type|]. rewrite <- same.
    assert (lifted : up_ctx (left_ctx k p' q') = lift_ctx (left_ctx k p' q')) by now apply left_lift.
    enough (go : (exists C a b, read_ty (subst_ty (up_ty A) r) = Old.arr C a b) /\ (exists C a b, subst_ty (up_ty A) r = arr C a b \/ subst_ty (up_ty A) r = eqv C a b) /\ GraySupport.gray_coherence (left_ctx k p' q') (read_ty (subst_ty (up_ty A) r)) (read_tm h) (read_tm h) = true).
    { destruct go as ((C & a & b & e) & (C' & a' & b' & e') & gray). split.
      - assert (sided : side (up_ctx (left_ctx k p' q')) (eqv (subst_ty (up_ty A) r) h h) = GraySupport.gray_coherence (read_ctx (up_ctx (left_ctx k p' q'))) (read_ty (subst_ty (up_ty A) r)) (read_tm h) (read_tm h)) by (unfold side; cbn [last_gaps]; rewrite last_subst, up_last; cbn [andb]; unfold side_cells; destruct e' as [-> | ->]; reflexivity).
        rewrite sided, lifted, (proj1 (proj2 (proj2 read_lift))). exact gray.
      - intros X. cbn [read_ty]. rewrite e in gray |- *. now apply join_above. }
    destruct (Nat.le_gt_cases m (Nat.max p' q')) as [high|low_].
    + destruct (IH p' q' r low1 low2 ltac:(lia) ltac:(lia) high v0) as (C & a & b & e & _ & j). fold A in e. rewrite e. split; [now exists (read_ty C), (read_tm a), (read_tm b)|]. split; [exists C, a, b; now right|]. apply j.
    + assert (top : Nat.max p' q' = M) by lia. pose proof (values_same k p' q' _ _ low1 low2 v0 (values_ids k p' q' low1 low2 ltac:(lia))) as is_id.
      assert (lA : up_ty A = lift_ty A) by (apply lift_composite; lia). assert (G : left_ctx k p' q' = W.glued k p' q') by (unfold left_ctx; rewrite (proj2 (Nat.ltb_lt k M)) by lia; now rewrite !Nat.min_l by lia).
      unfold h. rewrite is_id, (proj1 (subst_ids _)), lA, (proj1 read_lift), G. unfold coh_at. rewrite (proj2 (Nat.leb_gt _ _)) by lia. rewrite lift_glued by lia. cbn [read_tm]. rewrite (proj1 (proj2 (proj2 read_lift))), (proj1 read_lift).
      destruct A as [|B t u] eqn:shapeA; [cbn in d; lia|]. split; [now exists B, t, u|]. split; [exists (lift_ty B), (lift_tm t), (lift_tm u); now left|].
      apply (CompositeFull.composite_full fuel k p' q'); auto; try lia.
      * rewrite read_len, ids_len. symmetry. apply C.glued_len.
      * intros i _. apply read_ids_lookup.
Qed.
End Values.
