From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst Surface.Words.
Import ListNotations.

(* The composites of Words.v are well typed in every dimension.

   The judgement is a parameter, given by the rules that the proof uses, so that the
   result applies to the pure theory and to the kernel. The side condition on the
   generic composites is a hypothesis here. *)

Lemma name_low k p i : i < 2 * k -> right_variable k p i = i.
Proof. intros lt. unfold right_variable. now rewrite (proj2 (Nat.ltb_lt _ _) lt). Qed.
Lemma name_mid k p : right_variable k p (2 * k) = 2 * k + 1.
Proof. unfold right_variable. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. Qed.
Lemma name_high k p i : 2 * k < i -> right_variable k p i = 2 * p + (i - 2 * k).
Proof.
  intros lt. unfold right_variable. destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); [lia|reflexivity].
Qed.

(* ** The two glued disks are a pasting context *)
Section Pasting.
Context {K : Type}.
Local Abbreviation Ty := (Ty K). Local Abbreviation Tm := (Tm K).
Local Abbreviation Sub := (Sub K). Local Abbreviation Ctx := (Ctx K).
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation globe := (@globe K).
Local Abbreviation disk := (@disk K).

Lemma globe_ext f g n : (forall i, i < 2 * n -> f i = g i) -> globe f n = globe g n.
Proof.
  induction n as [|n IH]; intros same; [reflexivity|]. cbn [Words.globe].
  rewrite IH by (intros; apply same; lia). now rewrite !same by lia.
Qed.
Lemma globe_low k p j : j <= k -> globe (right_variable k p) j = globe id j.
Proof.
  intros le. apply globe_ext. intros i small. unfold right_variable.
  destruct (Nat.ltb_spec i (2 * k)); [reflexivity|lia].
Qed.
Lemma disk_len n : len (disk n) = 2 * n + 1.
Proof. induction n as [|n IH]; cbn [Words.disk len]; [reflexivity|]. rewrite IH. lia. Qed.
Lemma glued_len k p n : len (glued_from (K := K) k p n) = 2 * p + 1 + 2 * n.
Proof. induction n as [|n IH]; cbn [glued_from len]; [rewrite disk_len; lia|]. rewrite IH. lia. Qed.

Lemma disk_dangling n : dangling (disk n) (2 * n) (globe id n).
Proof.
  induction n as [|n IH]; [exact pss|].
  pose proof (pse _ _ _ IH) as d. rewrite disk_len in d.
  cbn [Words.disk Words.globe]. replace (2 * S n) with (S (2 * n + 1)) by lia. exact d.
Qed.
Lemma dangling_down G name n j x : dangling G x (globe name n) -> j < n ->
  dangling G (name (2 * j + 1)) (globe name j).
Proof.
  revert x. induction n as [|n IH]; intros x d lt; [lia|]. cbn [Words.globe] in d. apply psd in d.
  destruct (Nat.eq_dec j n) as [->|]; [exact d|]. eapply IH; [exact d|lia].
Qed.
Lemma glued_dangling k p n : k < p ->
  dangling (glued_from (K := K) k p n) (right_variable k p (2 * (k + n))) (globe (right_variable k p) (k + n)).
Proof.
  intros lt. induction n as [|n IH].
  - rewrite Nat.add_0_r, globe_low by lia. cbn [glued_from]. rewrite name_mid.
    exact (dangling_down _ id p k _ (disk_dangling p) lt).
  - pose proof (pse _ _ _ IH) as d. rewrite glued_len in d. rewrite Nat.add_succ_r. cbn [glued_from Words.globe].
    replace (right_variable k p (2 * S (k + n))) with (S (2 * p + 1 + 2 * n))
      by (rewrite name_high; lia).
    replace (right_variable k p (2 * (k + n) + 1)) with (2 * p + 1 + 2 * n)
      by (rewrite name_high; lia).
    exact d.
Qed.
Lemma dangling_globe G name n x : dangling G x (globe name n) -> pasting G.
Proof.
  intros d. destruct n as [|n]; [exact (ps _ _ d)|].
  exact (ps _ _ (dangling_down G name (S n) 0 x d ltac:(lia))).
Qed.
Lemma disk_pasting n : pasting (disk n).
Proof. exact (dangling_globe _ _ _ _ (disk_dangling n)). Qed.
Lemma glued_pasting k p q : k < p -> pasting (glued (K := K) k p q).
Proof. intros lt. exact (dangling_globe _ _ _ _ (glued_dangling k p (q - k) lt)). Qed.

(* ** The types of the variables *)
Lemma lookup_top (G : Ctx) A : lookup (extend G A) (len G) = Some A.
Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma lookup_old (G : Ctx) A i B : lookup G i = Some B -> lookup (extend G A) i = Some B.
Proof. intros here. pose proof (lookup_bound G i B here). cbn. destruct (Nat.eqb_spec i (len G)); [lia|exact here]. Qed.

Lemma disk_lookup n j e : j < n -> e < 2 -> lookup (disk n) (2 * j + e) = Some (globe id j).
Proof.
  induction n as [|n IH]; intros small two; [lia|]. cbn [Words.disk]. apply lookup_old.
  destruct (Nat.eq_dec j n) as [->|]; [|apply lookup_old, IH; lia].
  destruct e as [|[|e]]; [| |lia].
  - apply lookup_old. rewrite Nat.add_0_r. destruct n as [|n]; [reflexivity|]. cbn [Words.disk].
    replace (2 * S n) with (len (extend (disk n) (globe id n))) by (cbn [len]; rewrite disk_len; lia). apply lookup_top.
  - replace (2 * n + 1) with (len (disk n)) by apply disk_len. apply lookup_top.
Qed.
Lemma disk_lookup_top n : lookup (disk n) (2 * n) = Some (globe id n).
Proof.
  destruct n as [|n]; [reflexivity|]. cbn [Words.disk].
  replace (2 * S n) with (len (extend (disk n) (globe id n))) by (cbn [len]; rewrite disk_len; lia). apply lookup_top.
Qed.
Lemma glued_first k p n i B : lookup (disk p) i = Some B -> lookup (glued_from k p n) i = Some B.
Proof. intros here. induction n as [|n IH]; [exact here|]. cbn [glued_from]. now apply lookup_old, lookup_old. Qed.
Lemma glued_second k p n j e : k < p -> j < k + n /\ e < 2 \/ j = k + n /\ e = 0 ->
  lookup (glued_from k p n) (right_variable k p (2 * j + e)) = Some (globe (right_variable k p) j).
Proof.
  intros lt where_. induction n as [|n IH].
  - rewrite globe_low by lia. cbn [glued_from]. unfold right_variable.
    destruct (Nat.ltb_spec (2 * j + e) (2 * k)); [apply disk_lookup; lia|].
    destruct (Nat.eqb_spec (2 * j + e) (2 * k)); [|lia]. replace j with k by lia. apply disk_lookup; lia.
  - assert (old : j < k + n /\ e < 2 \/ j = k + n /\ e = 0 \/ j = k + n /\ e = 1 \/ j = S (k + n) /\ e = 0) by lia.
    cbn [glued_from]. destruct old as [old|[old|[[-> ->]|[-> ->]]]].
    + apply lookup_old, lookup_old, IH. now left.
    + apply lookup_old, lookup_old, IH. now right.
    + apply lookup_old. replace (right_variable k p (2 * (k + n) + 1)) with (len (glued_from (K := K) k p n)); [apply lookup_top|].
      rewrite glued_len. unfold right_variable. destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)); [lia|].
      destruct (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia.
    + replace (right_variable k p (2 * S (k + n) + 0))
        with (len (extend (glued_from (K := K) k p n) (globe (right_variable k p) (k + n)))); [apply lookup_top|].
      cbn [len]. rewrite glued_len. unfold right_variable. destruct (Nat.ltb_spec (2 * S (k + n) + 0) (2 * k)); [lia|].
      destruct (Nat.eqb_spec (2 * S (k + n) + 0) (2 * k)); lia.
Qed.

(* ** Values of the substitutions given by lists *)
Lemma of_list_app ts us (s : Sub) : of_list (ts ++ us) s = of_list us (of_list ts s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. apply IH. Qed.
Lemma of_list_old ts (s : Sub) i : i < sub_len K s -> sub_lookup K (of_list ts s) i = sub_lookup K s i.
Proof.
  revert s. induction ts as [|t ts IH]; intros s small; [reflexivity|]. cbn [of_list].
  rewrite IH by (cbn; lia). cbn. destruct (Nat.eqb_spec i (sub_len K s)); [lia|reflexivity].
Qed.
Lemma of_list_new ts (s : Sub) i z : i < length ts -> sub_lookup K (of_list ts s) (sub_len K s + i) = nth i ts z.
Proof.
  revert s i. induction ts as [|t ts IH]; intros s i small; [cbn in small; lia|]. cbn [of_list].
  destruct i as [|i].
  - rewrite of_list_old by (cbn; lia). cbn. now rewrite Nat.add_0_r, Nat.eqb_refl.
  - replace (sub_len K s + S i) with (sub_len K (sub_extend s t) + i) by (cbn; lia). apply IH. cbn in small. lia.
Qed.
Lemma of_list_at ts i z : i < length ts -> sub_lookup K (of_list ts sub_empty) i = nth i ts z.
Proof. intros small. exact (of_list_new ts sub_empty i z small). Qed.

Lemma globe_subst name A s z : (forall i, i < 2 * dim K A -> sub_lookup K s (name i) = nth i (boundary A) z) ->
  subst_ty (globe name (dim K A)) s = A.
Proof.
  induction A as [|B IH t u]; intros vals; [reflexivity|]. cbn [dim Words.globe subst_ty subst_tm] in *.
  pose proof (boundary_length B) as size. cbn [boundary] in vals. rewrite IH.
  - rewrite !vals by lia. rewrite !app_nth2 by lia. rewrite !size.
    replace (2 * dim K B - 2 * dim K B) with 0 by lia. replace (2 * dim K B + 1 - 2 * dim K B) with 1 by lia. reflexivity.
  - intros i small. rewrite vals by lia. apply app_nth1. lia.
Qed.
Lemma tower_nth_top (c : @cell K) z : nth (2 * cdim c) (tower c) z = snd c.
Proof. unfold tower. rewrite app_nth2; rewrite boundary_length; unfold cdim; [|lia]. now rewrite Nat.sub_diag. Qed.
Lemma tower_nth (c : @cell K) i z : i < 2 * cdim c -> nth i (tower c) z = nth i (boundary (fst c)) z.
Proof. intros small. unfold tower. apply app_nth1. rewrite boundary_length. exact small. Qed.
Lemma boundary_globe name n : boundary (globe name n) = map (fun i => var (name i)) (seq 0 (2 * n)).
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [Words.globe boundary]. rewrite IH.
  replace (2 * S n) with (2 * n + 2) by lia. rewrite seq_app, map_app. cbn [seq map]. now rewrite Nat.add_0_l, Nat.add_1_r.
Qed.
End Pasting.

(* ** Typing *)
Section Typing.
Context {K : Type}.
Local Abbreviation Ty := (Ty K). Local Abbreviation Tm := (Tm K).
Local Abbreviation Sub := (Sub K). Local Abbreviation Ctx := (Ctx K).
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation cell := (@cell K).
Context (side : Ctx -> Ty -> Tm -> Tm -> bool).
Context (is_ctx : Ctx -> Type) (is_ty : Ctx -> Ty -> Type) (is_tm : Ctx -> Tm -> Ty -> Type) (is_sub : Ctx -> Sub -> Ctx -> Type).
Hypothesis ctx_pasting : forall G, pasting G -> is_ctx G.
Hypothesis ty_arr : forall G A t u, is_tm G t A -> is_tm G u A -> is_ty G (arr A t u).
Hypothesis tm_var : forall G i A, is_ctx G -> lookup G i = Some A -> is_tm G (var i) A.
Hypothesis tm_coh : forall G D A t u s, pasting D -> is_ty D (arr A t u) -> side D A t u = true -> is_sub G s D ->
  is_tm G (coh D (arr A t u) s) (subst_ty (arr A t u) s).
Hypothesis sub_nil : forall G, is_ctx G -> is_sub G sub_empty empty.
Hypothesis sub_snoc : forall G s D t A, is_sub G s D -> is_tm G t (subst_ty A s) -> is_sub G (sub_extend s t) (extend D A).

(* A cell that is typed together with its whole boundary *)
Fixpoint typed_boundary G (A : Ty) : Type :=
  match A with star => unit | arr B t u => typed_boundary G B * is_tm G t B * is_tm G u B end.
Definition typed_cell G (c : cell) : Type := typed_boundary G (fst c) * is_tm G (snd c) (fst c).

Lemma disk_sub G c : is_ctx G -> typed_cell G c -> is_sub G (of_list (tower c) sub_empty) (disk (cdim c)).
Proof.
  intros ctx. destruct c as [A x]. unfold tower, cdim. cbn [fst snd]. revert x.
  induction A as [|B IH t u]; intros x [low top]; cbn [fst snd] in *.
  - cbn. apply sub_snoc; [now apply sub_nil|exact top].
  - destruct low as [[low tt] tu]. specialize (IH t (low, tt)).
    cbn [boundary dim Words.disk]. replace ((boundary B ++ [t; u]) ++ [x]) with ((boundary B ++ [t]) ++ [u; x]) by now rewrite <- !app_assoc.
    rewrite of_list_app. cbn [of_list]. set (s := of_list (boundary B ++ [t]) sub_empty) in *.
    assert (size : length (boundary B ++ [t]) = 2 * dim K B + 1) by (rewrite length_app, boundary_length; reflexivity).
    assert (vals : forall i, i < 2 * dim K B + 1 -> sub_lookup K s i = nth i (boundary B ++ [t]) t)
      by (intros i small; apply of_list_at; lia).
    assert (base : subst_ty (globe id (dim K B)) s = B).
    { apply globe_subst with (z := t). intros i small. rewrite vals by lia. apply app_nth1. rewrite boundary_length. lia. }
    assert (slen : sub_len K s = 2 * dim K B + 1) by (unfold s; rewrite of_list_len, size; cbn; lia).
    apply sub_snoc; [apply sub_snoc; [exact IH|now rewrite base]|].
    replace (subst_ty (globe id (S (dim K B))) (sub_extend s u)) with (arr B t u); [exact top|].
    cbn [globe subst_ty subst_tm sub_lookup]. rewrite subst_ty_extend by (rewrite slen; apply globe_scoped; intros; lia).
    rewrite base, slen, Nat.eqb_refl. destruct (Nat.eqb_spec (2 * dim K B) (2 * dim K B + 1)); [lia|].
    rewrite vals by lia. rewrite app_nth2; rewrite boundary_length; [|lia]. now rewrite Nat.sub_diag.
Qed.

(* c and d meet along dimension k: the k-target of c is the k-source of d, with
   everything below *)
Definition meet k (c d : cell) := forall i z, i <= 2 * k -> nth i (tower d) z = nth (right_variable k (cdim c) i) (tower c) z.

Lemma glue_typed G k c d : is_ctx G -> k < cdim c -> k <= cdim d -> typed_cell G c -> typed_cell G d -> meet k c d ->
  is_sub G (glue_sub k (tower c) (tower d)) (glued k (cdim c) (cdim d)) *
  (forall i z, i <= 2 * cdim d -> sub_lookup K (glue_sub k (tower c) (tower d)) (right_variable k (cdim c) i) = nth i (tower d) z).
Proof.
  intros ctx lt le tc td fits. unfold glued. remember (cdim d - k) as n eqn:size. revert d size le td fits.
  induction n as [|n IH]; intros d size le td fits.
  - assert (dd : cdim d = k) by lia. unfold glue_sub. rewrite skipn_all2 by (rewrite tower_length; lia). rewrite app_nil_r. split.
    + now apply disk_sub.
    + intros i z small. rewrite (fits i z) by lia. apply of_list_at. rewrite tower_length. unfold right_variable.
      destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); lia.
  - destruct d as [[|B t u] y]; [unfold cdim in size; cbn [fst dim] in size; lia|]. destruct td as [[[low tt] tu] ty]. cbn [fst snd] in *.
    assert (dB : cdim (B, t) = k + n) by (change (cdim (arr B t u, y)) with (S (cdim (B, t))) in *; lia).
    assert (split_tower : tower (arr B t u, y) = tower (B, t) ++ [u; y]).
    { unfold tower. cbn [fst snd boundary]. now rewrite <- !app_assoc. }
    assert (tlen : length (tower (B, t)) = 2 * (k + n) + 1) by now rewrite tower_length, dB.
    destruct (IH (B, t) ltac:(lia) ltac:(lia) (low, tt)) as [sub vals].
    { intros i z small. rewrite <- fits by exact small. rewrite split_tower. symmetry. apply app_nth1. lia. }
    assert (eq : glue_sub k (tower c) (tower (arr B t u, y)) = sub_extend (sub_extend (glue_sub k (tower c) (tower (B, t))) u) y).
    { unfold glue_sub. rewrite split_tower, skipn_app. replace (2 * k + 1 - length (tower (B, t))) with 0 by lia.
      cbn [skipn]. now rewrite app_assoc, of_list_app. }
    rewrite eq. set (s := glue_sub k (tower c) (tower (B, t))) in *. set (name := right_variable k (cdim c)) in *.
    assert (slen : sub_len K s = 2 * cdim c + 1 + 2 * n) by (unfold s; rewrite glue_sub_len, !tower_length, dB; lia).
    assert (below : forall i, i <= 2 * (k + n) -> name i < sub_len K s).
    { intros i small. rewrite slen. unfold name, right_variable.
      destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); lia. }
    assert (name_u : name (2 * (k + n) + 1) = sub_len K s).
    { rewrite slen. unfold name, right_variable. destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)); [lia|].
      destruct (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia. }
    assert (name_y : name (2 * (k + n) + 2) = S (sub_len K s)).
    { rewrite slen. unfold name, right_variable. destruct (Nat.ltb_spec (2 * (k + n) + 2) (2 * k)); [lia|].
      destruct (Nat.eqb_spec (2 * (k + n) + 2) (2 * k)); lia. }
    rewrite dB in vals. unfold cdim in dB. cbn [fst] in dB.
    assert (base : subst_ty (globe name (k + n)) s = B).
    { rewrite <- dB. apply globe_subst with (z := t). rewrite dB. intros i small. rewrite (vals i t) by lia.
      apply tower_nth. unfold cdim. cbn [fst]. lia. }
    split.
    + cbn [glued_from]. apply sub_snoc; [apply sub_snoc; [exact sub|]|].
      * fold name. now rewrite base.
      * fold name. replace (subst_ty (globe name (S (k + n))) (sub_extend s u)) with (arr B t u); [exact ty|].
        cbn [globe subst_ty subst_tm sub_lookup]. rewrite subst_ty_extend by (apply globe_scoped; intros; apply below; lia).
        rewrite base, name_u, Nat.eqb_refl. pose proof (below (2 * (k + n)) ltac:(lia)).
        destruct (Nat.eqb_spec (name (2 * (k + n))) (sub_len K s)); [lia|]. rewrite (vals _ t) by lia. rewrite <- dB.
        now rewrite (tower_nth_top (B, t)).
    + intros i z small. rewrite split_tower. unfold cdim in small. cbn [fst dim] in small. rewrite dB in small.
      assert (cases : i <= 2 * (k + n) \/ i = 2 * (k + n) + 1 \/ i = 2 * (k + n) + 2) by lia.
      cbn [sub_lookup sub_len]. destruct cases as [old|[->| ->]].
      * pose proof (below i old). destruct (Nat.eqb_spec (name i) (S (sub_len K s))); [lia|].
        destruct (Nat.eqb_spec (name i) (sub_len K s)); [lia|]. rewrite (vals i z) by lia. symmetry. apply app_nth1. lia.
      * rewrite name_u. destruct (Nat.eqb_spec (sub_len K s) (S (sub_len K s))); [lia|]. rewrite Nat.eqb_refl.
        rewrite app_nth2 by lia. rewrite tlen, Nat.sub_diag. reflexivity.
      * rewrite name_y, Nat.eqb_refl. rewrite app_nth2 by lia. rewrite tlen.
        now replace (2 * (k + n) + 2 - (2 * (k + n) + 1)) with 1 by lia.
Qed.

(* ** The faces of the generic composite *)
Definition first_cell p q s : cell :=
  (globe id (first_face p q), var (if Nat.ltb p q then 2 * p else 2 * first_face p q + s)).
Definition second_cell k p q s : cell :=
  (globe (right_variable k p) (second_face p q),
   var (right_variable k p (if Nat.ltb q p then 2 * q else 2 * second_face p q + s))).
Lemma tower_globe name n t : tower (globe name n, var t : Tm) = map (fun i => var (name i)) (seq 0 (2 * n)) ++ [var t].
Proof. unfold tower. cbn [fst snd]. now rewrite boundary_globe. Qed.
Lemma first_dim p q s : cdim (first_cell p q s) = first_face p q.
Proof. apply dim_globe. Qed.
Lemma second_dim k p q s : cdim (second_cell k p q s) = second_face p q.
Proof. apply dim_globe. Qed.
Lemma face_sub_cells k p q s : face_sub k p q s = glue_sub k (tower (first_cell p q s)) (tower (second_cell k p q s)).
Proof.
  unfold face_sub, first_cell, second_cell. rewrite !tower_globe. unfold disk_names. now rewrite !map_app.
Qed.
Lemma globe_nth name n (t : Tm) i z : i < 2 * n -> nth i (tower (globe name n, t)) z = var (name i).
Proof.
  intros small. rewrite tower_nth by (unfold cdim; cbn [fst]; now rewrite dim_globe). cbn [fst]. rewrite boundary_globe.
  rewrite nth_indep with (d' := var (name 0)) by (now rewrite length_map, length_seq).
  rewrite (map_nth (fun i => var (name i))). now rewrite seq_nth.
Qed.
Lemma globe_nth_top name n (t : Tm) z : nth (2 * n) (tower (globe name n, t)) z = t.
Proof. pose proof (tower_nth_top (globe name n, t) z) as top. unfold cdim in top. cbn [fst snd] in top. now rewrite dim_globe in top. Qed.

Lemma globe_typed G name n : is_ctx G ->
  (forall j e, j < n -> e < 2 -> lookup G (name (2 * j + e)) = Some (globe name j)) -> typed_boundary G (globe name n).
Proof.
  intros ctx. induction n as [|n IH]; intros found; [exact tt|]. cbn [Words.globe typed_boundary]. repeat split.
  - apply IH. intros j e small two. apply found; lia.
  - apply tm_var; [exact ctx|]. rewrite <- (Nat.add_0_r (2 * n)). apply found; lia.
  - apply tm_var; [exact ctx|]. apply found; lia.
Qed.
Lemma first_typed k p q s : k < p -> s < 2 -> typed_cell (glued k p q) (first_cell p q s).
Proof.
  intros lt two. pose proof (ctx_pasting _ (glued_pasting (K := K) k p q lt)) as ctx.
  pose proof (first_face_below p q) as below. split; unfold first_cell, second_cell; cbn [fst snd].
  - apply globe_typed; [exact ctx|]. intros j e small two'. apply glued_first, disk_lookup; lia.
  - apply tm_var; [exact ctx|]. apply glued_first. unfold first_face. destruct (Nat.ltb p q).
    + apply disk_lookup_top.
    + apply disk_lookup; lia.
Qed.
Lemma second_typed k p q s : k < p -> k < q -> s < 2 -> typed_cell (glued k p q) (second_cell k p q s).
Proof.
  intros lt lt' two. pose proof (ctx_pasting _ (glued_pasting (K := K) k p q lt)) as ctx.
  pose proof (second_face_below p q) as below. split; unfold first_cell, second_cell; cbn [fst snd].
  - apply globe_typed; [exact ctx|]. intros j e small two'. unfold glued. apply glued_second; lia.
  - apply tm_var; [exact ctx|]. unfold glued, second_face. destruct (Nat.ltb q p).
    + rewrite <- (Nat.add_0_r (2 * q)). apply glued_second; lia.
    + apply glued_second; lia.
Qed.
Lemma generic_meet k p q s : k < first_face p q -> k < second_face p q -> meet k (first_cell p q s) (second_cell k p q s).
Proof.
  intros lt lt' i z le. rewrite first_dim. unfold first_cell, second_cell. rewrite globe_nth by lia.
  destruct (Nat.eq_dec i (2 * k)) as [->|].
  - rewrite !name_mid. now rewrite globe_nth by lia.
  - rewrite !name_low by lia. now rewrite globe_nth by lia.
Qed.
Lemma face_sub_typed k p q s : k < first_face p q -> k < second_face p q -> s < 2 ->
  is_sub (glued k p q) (face_sub k p q s) (glued k (first_face p q) (second_face p q)) *
  (forall i, i < 2 * first_face p q -> sub_lookup K (face_sub k p q s) i = var i) *
  (forall i, i < 2 * second_face p q -> sub_lookup K (face_sub k p q s) (right_variable k (first_face p q) i) = var (right_variable k p i)) *
  (p < q -> sub_lookup K (face_sub k p q s) (2 * p) = var (2 * p)) *
  (q < p -> sub_lookup K (face_sub k p q s) (right_variable k (first_face p q) (2 * q)) = var (right_variable k p (2 * q))).
Proof.
  intros lt lt' two. pose proof (first_face_below p q). pose proof (second_face_below p q).
  pose proof (ctx_pasting _ (glued_pasting (K := K) k p q ltac:(lia))) as ctx.
  destruct (glue_typed (glued k p q) k (first_cell p q s) (second_cell k p q s)) as [sub vals]; auto;
    try (rewrite ?first_dim, ?second_dim; lia);
    [apply first_typed; lia|apply second_typed; lia|now apply generic_meet|].
  rewrite <- face_sub_cells, ?first_dim, ?second_dim in *.
  assert (one : forall i z, i <= 2 * first_face p q -> sub_lookup K (face_sub k p q s) i = nth i (tower (first_cell p q s)) z).
  { intros i z small. rewrite face_sub_cells. unfold glue_sub.
    rewrite of_list_at with (z := z) by (rewrite length_app, tower_length, first_dim; lia).
    apply app_nth1. rewrite tower_length, first_dim. lia. }
  repeat split; [exact sub|..].
  - intros i small. rewrite (one i (var 0)) by lia. now apply globe_nth.
  - intros i small. rewrite (vals i (var 0)) by lia. now apply globe_nth.
  - intros less. assert (eq : first_face p q = p) by (unfold first_face; now rewrite (proj2 (Nat.ltb_lt _ _) less)).
    rewrite (one _ (var 0)) by lia. unfold first_cell. rewrite eq, (proj2 (Nat.ltb_lt _ _) less). apply globe_nth_top.
  - intros less. assert (eq : second_face p q = q) by (unfold second_face; now rewrite (proj2 (Nat.ltb_lt _ _) less)).
    rewrite (vals _ (var 0)) by lia. unfold second_cell. rewrite eq, (proj2 (Nat.ltb_lt _ _) less). apply globe_nth_top.
Qed.

(* The two faces of a generic composite have the same type *)
Lemma face_sub_side k p q s s' : k < first_face p q -> k < second_face p q -> s < 2 -> s' < 2 ->
  p = S k \/ q = S k ->
  let p' := first_face p q in let q' := second_face p q in
  k < first_face p' q' -> k < second_face p' q' -> forall r, r < 2 ->
  compose K (face_sub k p' q' r) (face_sub k p q s) = compose K (face_sub k p' q' r) (face_sub k p q s').
Proof.
  intros lt lt' two two' thin p' q' low low' r small_r.
  destruct (face_sub_typed k p q s lt lt' two) as [[[[_ f] g] ft] gt].
  destruct (face_sub_typed k p q s' lt lt' two') as [[[[_ f'] g'] ft'] gt'].
  assert (dims : p' <> q' /\ (p' < q' -> p < q /\ p' = p) /\ (q' < p' -> q < p /\ q' = q)).
  { unfold p', q', first_face, second_face in *. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); try lia;
      revert low low'; repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb_spec a b) end; lia. }
  destruct dims as (ne & small_first & small_second).
  rewrite !face_sub_cells with (p := p') (q := q'), !glue_sub_subst. fold p' q' in f, g, f', g', gt, gt'.
  pose proof (first_face_below p' q'). pose proof (second_face_below p' q').
  assert (top : first_face p' q' = p' /\ p' < q' \/ first_face p' q' < p').
  { unfold first_face in *. destruct (Nat.ltb_spec p' q'); lia. }
  assert (top' : second_face p' q' = q' /\ q' < p' \/ second_face p' q' < q').
  { unfold second_face in *. destruct (Nat.ltb_spec q' p'); lia. }
  unfold first_cell, second_cell. rewrite !tower_globe, !map_app, !map_map. cbn [map subst_tm]. f_equal; f_equal.
  - apply map_ext_in. intros i here. apply in_seq in here. now rewrite f, f' by lia.
  - f_equal. destruct top as [[eq less]|less].
    + rewrite (proj2 (Nat.ltb_lt _ _) less). destruct (small_first less) as [pq ->]. now rewrite ft, ft'.
    + destruct (Nat.ltb_spec p' q') as [bad|]; [unfold first_face in less; rewrite (proj2 (Nat.ltb_lt _ _) bad) in less; lia|].
      now rewrite f, f' by lia.
  - apply map_ext_in. intros i here. apply in_seq in here. now rewrite g, g' by lia.
  - f_equal. destruct top' as [[eq less]|less].
    + rewrite (proj2 (Nat.ltb_lt _ _) less). destruct (small_second less) as [pq ->]. now rewrite gt, gt'.
    + destruct (Nat.ltb_spec q' p') as [bad|]; [unfold second_face in less; rewrite (proj2 (Nat.ltb_lt _ _) bad) in less; lia|].
      now rewrite g, g' by lia.
Qed.
Lemma faces_parallel fuel k p q : k < first_face p q -> k < second_face p q -> p = S k \/ q = S k ->
  subst_ty (composite_type (K := K) fuel k (first_face p q) (second_face p q)) (face_sub (K := K) k p q 0) =
  subst_ty (composite_type (K := K) fuel k (first_face p q) (second_face p q)) (face_sub (K := K) k p q 1).
Proof.
  intros lt lt' thin. destruct fuel as [|fuel]; [reflexivity|].
  destruct (composite_type_step (K := K) fuel k _ _ lt lt') as [(ep & eq & ->)|(low & low' & ->)].
  - destruct (face_sub_typed k p q 0 lt lt' ltac:(lia)) as [[[[_ f] g] _] _].
    destruct (face_sub_typed k p q 1 lt lt' ltac:(lia)) as [[[[_ f'] g'] _] _].
    unfold stacked_type. cbn [subst_ty subst_tm]. rewrite f, f', g, g' by lia. f_equal.
    assert (agree : forall n, n <= k -> subst_ty (globe (K := K) id n) (face_sub k p q 0) = subst_ty (globe (K := K) id n) (face_sub k p q 1)).
    { induction n as [|n IH]; intros small; [reflexivity|]. cbn [Words.globe subst_ty subst_tm].
      rewrite IH by lia. now rewrite !f, !f' by lia. }
    now apply agree.
  - unfold faces_type. cbn [subst_ty subst_tm].
    pose proof (fun s two r => face_sub_side k p q s 1 lt lt' two ltac:(lia) thin low low' r) as same.
    rewrite (same 0 ltac:(lia) 0 ltac:(lia)), (same 0 ltac:(lia) 1 ltac:(lia)). f_equal.
    set (p' := first_face p q) in *. set (q' := second_face p q) in *.
    assert (scoped : scoped_ty (sub_len K (face_sub (K := K) k p' q' 0)) (composite_type (K := K) fuel k (first_face p' q') (second_face p' q'))).
    { rewrite face_sub_len by lia. now apply composite_scoped. }
    rewrite !subst_ty_assoc by exact scoped. f_equal. now apply same; lia.
Qed.

(* ** The generic composites are typed *)
(* the type is typed when the smaller composites pass the side condition *)
Lemma generic_typed_below fuel k p q : (forall fuel' p q A t u, fuel' < fuel -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel' -> composite_type fuel' k p q = arr A t u -> side (glued k p q) A t u = true) -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  is_ty (glued k p q) (composite_type fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q below_ lt lt' thin enough; [lia|].
  assert (IH' := IH). clear IH. assert (IH := fun p q => IH' p q (fun fuel' p q A t u less => below_ fuel' p q A t u (Nat.lt_lt_succ_r _ _ less))). clear IH'.
  pose proof (ctx_pasting _ (glued_pasting (K := K) k p q lt)) as ctx.
  destruct (Nat.eq_dec p (S k)) as [ep|np]; [destruct (Nat.eq_dec q (S k)) as [eq|nq]|].
  1: { subst p q. cbn [composite_type]. rewrite !Nat.eqb_refl. cbn [andb]. apply ty_arr.
    - apply tm_var; [exact ctx|]. rewrite <- (Nat.add_0_r (2 * k)). apply glued_first, disk_lookup; lia.
    - apply tm_var; [exact ctx|]. rewrite <- (globe_low (K := K) k (S k) k) by lia. unfold glued. apply glued_second; lia. }
  all: assert (step : k < first_face p q /\ k < second_face p q /\ composite_type (K := K) (S fuel) k p q = faces_type fuel k p q)
      by (destruct (composite_type_step (K := K) fuel k p q lt lt') as [step|step]; [exfalso; lia|exact step]);
    destruct step as (low & low' & ->); unfold faces_type;
    set (A := composite_type fuel k (first_face p q) (second_face p q));
    pose proof (first_face_below p q) as below; pose proof (second_face_below p q) as below';
    assert (thin' : first_face p q = S k \/ second_face p q = S k) by lia;
    assert (drop : first_face p q + second_face p q <= fuel)
      by (unfold first_face, second_face; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia);
    pose proof (IH _ _ low low' thin' drop) as tyA; fold A in tyA;
    assert (dA : dim K A = Nat.max (first_face p q) (second_face p q)) by (now apply dim_composite);
    assert (faced : forall s, s < 2 -> is_tm (glued k p q) (coh (glued k (first_face p q) (second_face p q)) A (face_sub k p q s))
      (subst_ty A (face_sub k p q s)))
      by (intros s two; pose proof (fun B t u => below_ fuel _ _ B t u (Nat.lt_succ_diag_r fuel) low low' thin' drop) as sided; fold A in sided;
          pose proof (face_sub_typed k p q s low low' two) as [[[[sub _] _] _] _];
          destruct A as [|B t u]; [cbn in dA; lia|]; apply tm_coh; auto; apply glued_pasting; lia);
    apply ty_arr; [apply faced; lia|]; unfold A at 2; rewrite faces_parallel by assumption; apply faced; lia.
Qed.

Hypothesis composite_side : forall fuel k p q A t u, k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  composite_type fuel k p q = arr A t u -> side (glued k p q) A t u = true.

Lemma generic_typed fuel k p q : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  is_ty (glued k p q) (composite_type fuel k p q).
Proof. apply generic_typed_below. intros. now apply (composite_side fuel' k p0 q0). Qed.

(* The composite of two typed cells that meet *)
Theorem comp_typed G k c d : is_ctx G -> composable k c d -> typed_cell G c -> typed_cell G d -> meet k c d ->
  is_tm G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  intros ctx (lt & lt' & thin) tc td fits. unfold comp. cbn [fst snd].
  destruct (glue_typed G k c d ctx lt ltac:(lia) tc td fits) as [sub _].
  pose proof (generic_typed _ k _ _ lt lt' thin (le_n _)) as ty.
  pose proof (fun B t u => composite_side _ k _ _ B t u lt lt' thin (le_n _)) as sided.
  pose proof (dim_composite (K := K) _ k _ _ lt lt' (le_n _)) as dA. unfold glued_type.
  destruct (composite_type _ k (cdim c) (cdim d)) as [|A t u]; [cbn in dA; lia|].
  apply tm_coh; auto. now apply glued_pasting.
Qed.
End Typing.
