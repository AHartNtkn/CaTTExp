(* The composites of SortedWords.v are typed in every dimension.

   [composite_typed]: the generic composite of each sort is a term over its glued disks, in every
   table that has the coherence rule. [join_typed]: so the composite of two typed cells that meet is typed,
   for arrows, for cells of type ≡, and for whiskers of cells of type ≡ by arrows. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Pasting PastingCheck GraySupport Surface.Words Surface.Composites Surface.CompositeSide.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Dag Core.Contract Core.ContractDeep Core.ContractOrder Core.Variables Core.ContractSteps Core.ContractInverse Core.PairContexts Core.Raise Core.Words Core.SortedWords Core.SortedComposites.
Import ListNotations.
Local Abbreviation E := Empty_set.
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation right := W.right_variable.

(* ** The shapes of SortedWords.v are raised shapes *)
Section Shapes.
Context {K : Type} (rule : coh_name -> K) (m : nat).
Lemma raised_globe name n : globe m name n = up_ty rule m (W.globe name n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe W.globe Raise.up_ty Raise.up_tm]. now rewrite IH, W.dim_globe. Qed.
Lemma raised_disk n : disk m n = up_ctx rule m (W.disk n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [disk W.disk Raise.up_ctx]. now rewrite IH, !raised_globe. Qed.
Lemma raised_glued k p q : glued m k p q = up_ctx rule m (W.glued k p q).
Proof. unfold glued, W.glued. induction (q - k) as [|n IH]; [apply raised_disk|]. cbn [glued_from W.glued_from Raise.up_ctx]. now rewrite IH, !raised_globe. Qed.
Lemma of_list_arguments (ts : list (Tm K)) s : of_list ts s = fold_left sub_extend ts s.
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. apply IH. Qed.
Lemma raised_list l s : up_sub rule m (W.of_list (map (fun i => Old.var i) l) s) = fold_left sub_extend (map var l) (up_sub rule m s).
Proof. revert s. induction l as [|i l IH]; intros s; [reflexivity|]. exact (IH (Old.sub_extend s (Old.var i))). Qed.
Lemma raised_face k p q side : SortedWords.face_sub (K := K) k p q side = up_sub rule m (W.face_sub k p q side).
Proof.
  unfold SortedWords.face_sub, W.face_sub, W.glue_sub, W.disk_names. cbv zeta.
  assert (split : forall a b l (f : nat -> nat) n, map (fun i => Old.var (K := E) i) (a ++ [b]) ++ skipn n (map (fun i => Old.var (f i)) l) = map (fun i => Old.var i) (a ++ [b] ++ skipn n (map f l))).
  { intros a b l f n. rewrite app_assoc, (map_app _ (a ++ [b])). f_equal. now rewrite <- skipn_map, map_map. }
  rewrite split, raised_list. reflexivity.
Qed.
Lemma raised_composite fuel k p q : k < p -> k < q -> p + q <= fuel -> composite_type rule m fuel k p q = up_ty rule m (W.composite_type fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' enough; [reflexivity|]. cbn [composite_type].
  destruct (W.composite_type_step (K := E) fuel k p q lt lt') as [(-> & -> & ->)|(low1 & low2 & ->)].
  - rewrite Nat.eqb_refl. cbn [andb]. unfold W.stacked_type. cbn [Raise.up_ty Raise.up_tm]. now rewrite W.dim_globe, raised_globe.
  - assert (no : (p =? S k) && (q =? S k) = false) by (apply andb_false_iff; rewrite !Nat.eqb_neq; unfold W.first_face, W.second_face in *; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia). rewrite no.
    assert (drop : W.first_face p q + W.second_face p q <= fuel /\ S (Nat.max (W.first_face p q) (W.second_face p q)) = Nat.max p q) by (unfold W.first_face, W.second_face in *; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
    cbv zeta. rewrite IH by lia. unfold W.faces_type. cbv zeta. pose proof (W.dim_composite (K := E) fuel k _ _ low1 low2 ltac:(lia)) as d.
    set (A := W.composite_type fuel k _ _) in *. rewrite up_arr, !up_coh, W.dim_subst, d, (proj1 (up_subst rule m)), <- !raised_face, <- raised_glued. unfold cell_ty, level_ty, head, coh_at. now rewrite (proj2 drop).
Qed.
Lemma raised_type k p q : k < p -> k < q -> glued_type rule m k p q = up_ty rule m (W.glued_type k p q).
Proof. intros lt lt'. now apply raised_composite. Qed.
End Shapes.

Section Typed.
Context {K : Type} (rule : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis T_pasting : forall D, pasting K T D = is_pasting D.
Hypothesis T_coherence : forall D A t u, coherence_case K T D A t u = gray_coherence D A t u.
Hypothesis T_operation : forall D A t u, operation_case K T D A t u = gray_operation D A t u.
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).

(* ** The generic composites *)
Lemma composite_accepts M fuel k p q A t u : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> W.composite_type fuel k p q = Old.arr A t u ->
  accepts rule (S M) (W.glued k p q) (Old.arr A t u) = true.
Proof.
  intros lt lt' thin enough eq. pose proof (W.dim_composite (K := E) fuel k p q lt lt' enough) as d. rewrite <- eq. unfold accepts. rewrite d. destruct (Nat.leb_spec (S M) (Nat.max p q)) as [big|small].
  - destruct (glued_pairs rule M T rows name_refl k p q lt lt') as [s [pr vals]]. destruct (contraction_pairs rule T rows plain name_refl _ _ _ pr) as [l [c _]]. rewrite c.
    destruct (composite_accepted rule M fuel k p q s lt lt' thin enough big vals) as (C & a & b & e & sided & _). rewrite e. now apply left_accept.
  - rewrite (lift_composite rule M fuel k p q), (lift_glued rule M) by lia. rewrite lift_pure_ctx, (proj1 (proj1 lift_pure _)). unfold is_pasting. rewrite (proj1 (proj2 (proj2 plain_lift))).
    rewrite (PastingCheck.check_pasting_complete Side.no_name _ (C.glued_pasting k p q lt)). cbn [andb]. rewrite eq. cbn [lift_ty]. unfold gray_coherence, gray_operation.
    rewrite (proj1 (proj2 (proj2 plain_lift))), (proj1 plain_lift), !(proj1 (proj2 plain_lift)). exact (CS.composite_side fuel k p q A t u lt lt' thin enough eq).
Qed.
Theorem type_typed m k p q : 0 < m -> k < p -> k < q -> p = S k \/ q = S k -> ok_ctx (glued m k p q) * ok_ty (glued m k p q) (glued_type rule m k p q).
Proof.
  intros pos lt lt' thin. destruct m as [|M]; [lia|]. rewrite (raised_glued rule), raised_type by assumption. split; [apply (raised_ctx rule (S M) T rows name_refl), C.glued_pasting, lt|].
  apply (C.generic_typed (K := E) (fun D A t u => accepts rule (S M) D (Old.arr A t u)) (fun G => ok_ctx (up_ctx rule (S M) G)) (fun G A => ok_ty (up_ctx rule (S M) G) (up_ty rule (S M) A)) (Raise.is_tm rule (S M) T) (Raise.is_sub rule (S M) T)); auto.
  - intros G pG. now apply (raised_ctx rule (S M) T rows name_refl).
  - intros G A t u. now apply Raise.is_arr.
  - intros G i A wG here. assert (d : ok_tm (up_ctx rule (S M) G) (var i) (up_ty rule (S M) A)) by (constructor; now rewrite up_lookup, here).
    split; [exact (typed_type K T _ _ _ wG d)|exact d].
  - intros G D A t u s pD dA sided ds. apply (Raise.is_coh rule (S M) T rows plain name_refl T_pasting T_coherence T_operation); auto.
  - intros G wG. constructor.
  - intros G s D t A ds [_ dt]. rewrite (proj1 (up_subst rule (S M))) in dt. now constructor.
  - intros fuel k' p' q' A t u. apply composite_accepts.
Qed.
(* The generic composite of sort m, at any arguments *)
Theorem composite_typed m k p q G s : 0 < m -> k < p -> k < q -> p = S k \/ q = S k -> ok_sub G s (glued m k p q) ->
  ok_tm G (composite rule m k p q s) (subst_ty (glued_type rule m k p q) s).
Proof.
  intros pos lt lt' thin ds. destruct (type_typed m k p q pos lt lt' thin) as [_ dA]. destruct m as [|M]; [lia|]. unfold composite, head. rewrite (raised_glued rule), raised_type in * by assumption.
  pose proof (W.dim_composite (K := E) (p + q) k p q lt lt' (le_n _)) as d. fold (W.glued_type (K := E) k p q) in d. rewrite <- d.
  apply (raised_coh rule (S M) T rows plain name_refl T_pasting T_coherence T_operation); auto; [now apply C.glued_pasting|].
  unfold W.glued_type in *. destruct (W.composite_type (p + q) k p q) as [|B t u] eqn:e; [cbn in d; lia|]. now apply (composite_accepts M (p + q)).
Qed.

(* ** Two typed cells that meet *)
(* The levels of A below m are →, and the others are ≡ *)
Fixpoint sorted m (A : Ty K) : bool := match A with
  | star => true | arr B _ _ => (S (dim B) <? m) && sorted m B | eqv B _ _ => (m <=? S (dim B)) && sorted m B
  | arrg _ _ _ (S _) => false end.
Lemma sorted_level m (B : Ty K) t u A : A = arr B t u \/ A = eqv B t u -> sorted m A = true -> A = cell_ty m (S (dim B)) B t u /\ sorted m B = true.
Proof.
  intros [-> | ->]; cbn [sorted]; intros h; apply andb_true_iff in h as [a b]; (split; [|exact b]); unfold cell_ty.
  - apply Nat.ltb_lt in a. now rewrite (proj2 (Nat.leb_gt _ _) a).
  - now rewrite a.
Qed.
Lemma sorted_more n A : all_arrows A = true -> dim A < n -> sorted n A = true.
Proof. clear. induction A as [|B IH t u [|g]|]; cbn [sorted all_arrows dim]; try discriminate; auto. intros all lt. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. apply IH; [exact all|lia]. Qed.
(* A typed cell has a sort *)
Lemma sorted_sort G A : ok_ty G A -> last_gaps A = true -> sorted (sort A) A = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [sort sorted last_gaps Nat.eqb andb]; auto; try discriminate; intros d l.
  - rewrite (proj2 (Nat.ltb_lt _ _)) by lia. inversion d; subst. apply (sorted_more); [eapply (arrows_below T); eassumption|lia].
  - inversion d; subst. destruct (has_arrows B) eqn:h.
    + rewrite Nat.leb_refl. apply (sorted_more); [eapply (arrows_below T); eassumption|lia].
    + rewrite IH by assumption. rewrite andb_true_r. apply Nat.leb_le. clear - h l. enough (sort B <= dim B \/ sort B = 1) by lia.
      induction B as [|C IH t u [|g]|C IH t u]; cbn in *; try discriminate; auto. destruct (has_arrows C) eqn:e; [lia|]. destruct (IH l eq_refl); lia.
Qed.

Lemma of_list_app (ts us : list (Tm K)) s : of_list (ts ++ us) s = of_list us (of_list ts s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. apply IH. Qed.
Lemma of_list_len (ts : list (Tm K)) s : sub_len (of_list ts s) = length ts + sub_len s.
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. cbn [of_list length]. rewrite IH. cbn. lia. Qed.
Lemma of_list_at (ts : list (Tm K)) i z : i < length ts -> sub_lookup (of_list ts sub_empty) i = nth i ts z.
Proof.
  induction ts as [|t ts IH] using rev_ind; intros small; [cbn in small; lia|]. rewrite of_list_app. cbn [of_list]. rewrite length_app in small. cbn in small. destruct (Nat.eq_dec i (length ts)) as [->|ne].
  - rewrite sub_last by (rewrite of_list_len; cbn; lia). rewrite app_nth2, Nat.sub_diag by lia. reflexivity.
  - rewrite sub_before, IH by (rewrite ?of_list_len; cbn; lia). now rewrite app_nth1 by lia.
Qed.
Lemma cell_ty_subst m j (A : Ty K) t u s : subst_ty (cell_ty m j A t u) s = cell_ty m j (subst_ty A s) (subst_tm t s) (subst_tm u s).
Proof. unfold cell_ty. now destruct (m <=? j). Qed.
Lemma globe_at m name (A : Ty K) s z : sorted m A = true -> (forall i, i < 2 * dim A -> sub_lookup s (name i) = nth i (boundary A) z) -> subst_ty (globe m name (dim A)) s = A.
Proof.
  clear. induction A as [|B IH t u [|g]|B IH t u]; try discriminate; [reflexivity|..]; intros h vals; cbn [dim boundary] in *; pose proof (boundary_len B) as size.
  all: match goal with |- _ = ?A => destruct (sorted_level m B t u A) as [e hB]; [auto|exact h|]  end; cbn [globe]; rewrite cell_ty_subst.
  all: rewrite IH by (auto; intros i small; rewrite vals by lia; apply app_nth1; lia); cbn [subst_tm]; rewrite !vals by lia; rewrite !app_nth2 by lia; rewrite !size.
  all: replace (2 * dim B - 2 * dim B) with 0 by lia; replace (2 * dim B + 1 - 2 * dim B) with 1 by lia.
  all: symmetry; exact e.
Qed.
Lemma globe_in m name n N : (forall i, i < 2 * n -> name i < N) -> ty_in N (globe (K := K) m name n) = true.
Proof.
  clear. induction n as [|n IH]; intros below; [reflexivity|]. cbn [globe]. unfold cell_ty. assert (h : ty_in N (globe (K := K) m name n) && (tm_in N (var (K := K) (name (2 * n))) && tm_in N (var (K := K) (name (2 * n + 1)))) = true).
  { rewrite IH by (intros; apply below; lia). cbn [tm_in andb]. rewrite andb_true_iff, !Nat.ltb_lt. split; apply below; lia. }
  destruct (m <=? S n); exact h.
Qed.
Lemma below_ok G A B t u : A = arr B t u \/ A = eqv B t u -> ok_ty G A -> ok_ty G B * ok_tm G t B * ok_tm G u B.
Proof.
  intros shape d. destruct A as [|B' t' u'|B' t' u']; try (exfalso; destruct shape; discriminate).
  all: assert (e : B' = B /\ t' = t /\ u' = u) by (destruct shape as [e|e]; try discriminate; now injection e as -> -> ->); destruct e as [-> [-> ->]]; inversion d; subst; auto.
Qed.
(* One more cell at the end of a disk with the names [name] *)
Lemma snoc_cells m G D s name B t u y A : A = arr B t u \/ A = eqv B t u -> sorted m A = true -> ok_sub G s D -> ok_ty G A -> ok_tm G y A ->
  (forall i, i <= 2 * dim B -> name i < sub_len s /\ sub_lookup s (name i) = nth i (tower (B, t)) t) -> name (2 * dim B + 1) = sub_len s ->
  ok_sub G (sub_extend (sub_extend s u) y) (extend (extend D (globe m name (dim B))) (globe m name (S (dim B)))).
Proof.
  intros shape srt ds dA dy vals top. destruct (sorted_level m B t u A shape srt) as [e sB].
  destruct (below_ok G A B t u shape dA) as [_ du]. pose proof (boundary_len B) as size.
  assert (base : subst_ty (globe m name (dim B)) s = B).
  { apply (globe_at m name B s t sB). intros i small. rewrite (proj2 (vals i ltac:(lia))). unfold tower. cbn [fst snd]. apply app_nth1. lia. }
  constructor; [constructor; [exact ds|now rewrite base]|]. replace (subst_ty (globe m name (S (dim B))) (sub_extend s u)) with A; [exact dy|].
  rewrite e. cbn [globe]. rewrite cell_ty_subst, (proj1 unused), base by (apply globe_in; intros; apply vals; lia). f_equal.
  - cbn [subst_tm]. rewrite sub_before by (apply vals; lia). rewrite (proj2 (vals _ (le_n _))). unfold tower. cbn [fst snd]. rewrite app_nth2 by lia. now rewrite size, Nat.sub_diag.
  - cbn [subst_tm]. now rewrite sub_last by exact (eq_sym top).
Qed.
Lemma sorted_last m (A : Ty K) : sorted m A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn [sorted last_gaps Nat.eqb andb]; auto; try discriminate; intros h; apply andb_true_iff in h as [_ h]; auto. Qed.
Lemma sorted_cases m (A : Ty K) : sorted m A = true -> A = star \/ exists B t u, (A = arr B t u \/ A = eqv B t u) /\ sorted m B = true.
Proof. destruct A as [|B t u [|g]|B t u]; cbn [sorted]; try discriminate; intros h; [now left|..]; right; exists B, t, u; (split; [auto|]); now apply andb_true_iff in h as [_ h]. Qed.
Lemma tower_more A B (t u y : Tm K) : A = arr B t u \/ A = eqv B t u -> tower (A, y) = tower (B, t) ++ [u; y] /\ cdim (A, y) = S (cdim (B, t)).
Proof. intros [-> | ->]; unfold tower; cbn [fst snd boundary]; (split; [now rewrite <- !app_assoc|reflexivity]). Qed.
Lemma tower_gap A B (t u y : Tm K) g : A = arrg B t u g -> tower (A, y) = tower (B, t) ++ [u; y] /\ cdim (A, y) = S (cdim (B, t)).
Proof. intros ->; unfold tower; cbn [fst snd boundary]; (split; [now rewrite <- !app_assoc|reflexivity]). Qed.
Lemma disk_sub m G A x : sorted m A = true -> ok_ctx G -> ok_ty G A -> ok_tm G x A -> ok_sub G (of_list (tower (A, x)) sub_empty) (disk m (dim A)).
Proof.
  intros srt wG. revert x. remember (dim A) as n eqn:size. revert A srt size. induction n as [|n IH]; intros A srt size x dA dx.
  - assert (A = star) as -> by (destruct (sorted_cases m A srt) as [e|(B & t & u & [-> | ->] & _)]; [exact e|discriminate..]). cbn. repeat constructor. exact dx.
  - destruct A as [|B t u [|g]|B t u]; try discriminate; injection size as size; try (cbn [sorted] in srt; discriminate).
    all: match type of dA with ok_ty _ ?A => destruct (tower_more A B t u x) as [e _]; [auto|]; destruct (below_ok G A B t u) as [[dB dt] _]; [auto|exact dA|] end.
    all: rewrite e, of_list_app; cbn [of_list]; assert (sB : sorted m B = true) by (cbn [sorted] in srt; now apply andb_true_iff in srt as [_ srt]).
    all: pose proof (tower_len (B, t)) as len_; unfold cdim in len_; cbn [fst] in len_; cbn [disk]; rewrite size.
    all: match type of dA with ok_ty _ ?A => apply (snoc_cells m G _ _ id B t u x A) end; [auto|exact srt|rewrite <- size; now apply IH|exact dA|exact dx|..].
    all: try (rewrite of_list_len; cbn [sub_len]; cbn beta; lia); intros i small; (split; [rewrite of_list_len; cbn [sub_len]; cbn beta; lia|apply of_list_at; lia]).
Qed.
Lemma glue_typed m G k (c d : @cell K) : sorted m (fst c) = true -> sorted m (fst d) = true -> ok_ctx G -> k < cdim c -> k <= cdim d ->
  ok_ty G (fst c) -> ok_tm G (snd c) (fst c) -> ok_ty G (fst d) -> ok_tm G (snd d) (fst d) -> meet k c d ->
  ok_sub G (glue_sub k (tower c) (tower d)) (glued m k (cdim c) (cdim d)) *
  (forall i z, i <= 2 * cdim d -> sub_lookup (glue_sub k (tower c) (tower d)) (right k (cdim c) i) = nth i (tower d) z).
Proof.
  intros sc sd wG lt le tc dc. unfold glued. remember (cdim d - k) as n eqn:size. revert d size sd le. induction n as [|n IH]; intros d size sd le td dd fits.
  - assert (e : cdim d = k) by lia. unfold glue_sub. rewrite skipn_all2 by (rewrite tower_len; lia). rewrite app_nil_r. split.
    + destruct c as [A x]. now apply disk_sub.
    + intros i z small. rewrite (fits i z) by lia. apply of_list_at. rewrite tower_len. unfold W.right_variable. destruct (Nat.ltb_spec i (2 * k)); [lia|]. destruct (Nat.eqb_spec i (2 * k)); lia.
  - destruct d as [A y]. cbn [fst snd] in *. assert (found : { B & { t & { u | A = arr B t u \/ A = eqv B t u } } }).
    { destruct A as [|B t u [|g]|B t u]; [unfold cdim in size; cbn in size; lia| |cbn [sorted] in sd; discriminate|]; exists B, t, u; auto. }
    destruct found as (B & t & u & shape). destruct (tower_more A B t u y shape) as [split_ more]. destruct (below_ok G A B t u shape td) as [[tB dt] _]. destruct (sorted_level m B t u A shape sd) as [_ sB].
    assert (dB : cdim (B, t) = k + n) by lia. assert (tlen : length (tower (B, t)) = 2 * (k + n) + 1) by now rewrite tower_len, dB.
    destruct (IH (B, t) ltac:(lia) sB ltac:(lia) tB dt) as [sub vals].
    { intros i z small. rewrite <- fits by exact small. rewrite split_. symmetry. apply app_nth1. lia. }
    assert (eq : glue_sub k (tower c) (tower (A, y)) = sub_extend (sub_extend (glue_sub k (tower c) (tower (B, t))) u) y).
    { unfold glue_sub. rewrite split_, skipn_app. replace (2 * k + 1 - length (tower (B, t))) with 0 by lia. cbn [skipn]. now rewrite app_assoc, of_list_app. }
    rewrite eq. set (s := glue_sub k (tower c) (tower (B, t))) in *. set (name := right k (cdim c)) in *.
    assert (slen : sub_len s = 2 * cdim c + 1 + 2 * n) by (unfold s, glue_sub; rewrite of_list_len, length_app, length_skipn, !tower_len, dB; cbn; lia).
    assert (below : forall i, i <= 2 * (k + n) -> name i < sub_len s) by (intros i small; rewrite slen; unfold name, W.right_variable; destruct (Nat.ltb_spec i (2 * k)); [lia|]; destruct (Nat.eqb_spec i (2 * k)); lia).
    assert (name_u : name (2 * (k + n) + 1) = sub_len s) by (rewrite slen; unfold name, W.right_variable; destruct (Nat.ltb_spec (2 * (k + n) + 1) (2 * k)); [lia|]; destruct (Nat.eqb_spec (2 * (k + n) + 1) (2 * k)); lia).
    assert (name_y : name (2 * (k + n) + 2) = S (sub_len s)) by (rewrite slen; unfold name; rewrite C.name_high; lia).
    rewrite dB in vals. unfold cdim in dB. cbn [fst] in dB. split.
    + cbn [glued_from]. fold name. rewrite <- dB. apply (snoc_cells m G _ s name B t u y A); auto; rewrite dB; [|exact name_u]. intros i small. split; [now apply below|now apply vals].
    + intros i z small. rewrite more in small. unfold cdim in small. cbn [fst] in small. rewrite dB in small. rewrite split_.
      assert (cases : i <= 2 * (k + n) \/ i = 2 * (k + n) + 1 \/ i = 2 * (k + n) + 2) by lia. destruct cases as [old|[-> | ->]].
      * pose proof (below i old). rewrite !sub_before by (cbn [sub_len]; lia). rewrite (vals i z) by lia. symmetry. apply app_nth1. lia.
      * rewrite sub_before by (cbn [sub_len]; lia). rewrite sub_last by exact (eq_sym name_u). rewrite app_nth2 by lia. rewrite tlen, Nat.sub_diag. reflexivity.
      * rewrite sub_last by exact (eq_sym name_y). rewrite app_nth2 by lia. rewrite tlen. now replace (2 * (k + n) + 2 - (2 * (k + n) + 1)) with 1 by lia.
Qed.
(* The sort of a composite is the sort of its longer factor. The shorter one has the levels of the disk that it is put in. *)
Definition join_sort (c d : @cell K) := if cdim c <? cdim d then sort (fst d) else sort (fst c).
Theorem join_typed G k (c d : @cell K) : ok_ctx G -> SortedWords.composable k c d -> sorted (join_sort c d) (fst c) = true -> sorted (join_sort c d) (fst d) = true ->
  ok_ty G (fst c) -> ok_tm G (snd c) (fst c) -> ok_ty G (fst d) -> ok_tm G (snd d) (fst d) -> meet k c d -> ok_tm G (snd (join rule k c d)) (fst (join rule k c d)).
Proof.
  intros wG (lt & lt' & thin) sc sd tc dc td dd fits. unfold join. cbv zeta. cbn [fst snd]. fold (join_sort c d).
  assert (pos : 0 < join_sort c d) by (assert (all : forall A : Ty K, 0 < sort A) by (clear; induction A as [| |B IH t u]; cbn; try lia; destruct (has_arrows B); lia); unfold join_sort; destruct (_ <? _); apply all).
  apply composite_typed; auto. apply glue_typed; auto. lia.
Qed.
End Typed.
