(* An unbiased composite over a linear pasting context has the value of its word (S135).

   Let D be linear, w its word of binary composites ([tree_word]), and t the generic term of the
   coherence rule over D at a type A, where A is also a type of w. In every environment that fits D
   the value of w is the composite of the entries at the top cells ([eval_has]). By definition
   this is the value of t as well, unless the two ends of A agree in the generic environment
   ([linear_value]).

   They never agree ([ends_differ]). Weigh a value by the sum of the positions of its generic atoms
   of one dimension d ([weigh]). For cells of the generic environment the source has a smaller
   weight than the target in dimension n - 1, because the ends of every entry are variables, the source before
   the target. Composites of the linear kind keep this ([clear_join]): along dimension n - 1 the common
   face lies between, and a whisker adds the same weight to both ends. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractDeep Core.ContractOrder Core.Words Core.SortedWords Core.SurfaceClauses.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceSound Core.SurfaceComposites Core.SurfaceWords.
Import ListNotations.
Local Abbreviation goods := (Forall good).
Local Abbreviation value := (@NF.value atom).
Local Abbreviation vcell := (@Values.cell atom).
Local Abbreviation vdim := (@Values.cdim atom).

(* ** Weights *)
Definition weight d (x : atom) : nat := match x with generic i n => if n =? d then i else 0 | filler _ => 0 end.
Fixpoint weigh_seq d (s : @NF.seq atom) : nat := match s with NF.nil => 0 | NF.cons b s => weigh_block d b + weigh_seq d s end
with weigh_block d (b : @NF.block atom) : nat := match b with
  | NF.At u x v => weigh_seq d u + weight d x + weigh_seq d v | NF.Whisker _ l N r => weigh_seq d l + weigh_seq d N + weigh_seq d r end.
Fixpoint weigh d (v : value) : nat := match v with NF.Pt x => weight d x | NF.Word _ s => weigh_seq d s | NF.Unit v => weigh d v end.
Lemma weigh_app d s t : weigh_seq d (NF.app s t) = weigh_seq d s + weigh_seq d t.
Proof. induction s as [|b s IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma weigh_before d u : weigh_seq d u = 0 -> (forall s, weigh_seq d (NF.before u s) = weigh_seq d s) /\ (forall b, weigh_block d (NF.before_block u b) = weigh_block d b).
Proof. intros z. apply NF.seq_block_ind; cbn; intros; rewrite ?weigh_app; lia. Qed.
Lemma weigh_after d u : weigh_seq d u = 0 -> (forall s, weigh_seq d (NF.after u s) = weigh_seq d s) /\ (forall b, weigh_block d (NF.after_block u b) = weigh_block d b).
Proof. intros z. apply NF.seq_block_ind; cbn; intros; rewrite ?weigh_app; lia. Qed.
Lemma weigh_left d j a s : weigh_seq d (NF.left_whisker j a s) = weigh_seq d a + weigh_seq d s.
Proof. unfold NF.left_whisker. destruct s as [|[u x v|i l N r] [|b s]]; try destruct (Nat.eqb j i); cbn; rewrite ?weigh_app; lia. Qed.
Lemma weigh_right d j a s : weigh_seq d (NF.right_whisker j a s) = weigh_seq d a + weigh_seq d s.
Proof. unfold NF.right_whisker. destruct s as [|[u x v|i l N r] [|b s]]; try destruct (Nat.eqb j i); cbn; rewrite ?weigh_app; lia. Qed.
Definition unitless (v : value) : Prop := forall u, v <> NF.Unit u.
Lemma weigh_cmp d v w : unitless v -> unitless w -> 1 <= NF.vdim v -> 1 <= NF.vdim w ->
  (NF.vdim v = 1 -> NF.vdim w <> 1 -> weigh d v = 0) -> (NF.vdim w = 1 -> NF.vdim v <> 1 -> weigh d w = 0) ->
  unitless (NF.cmp v w) /\ weigh d (NF.cmp v w) = weigh d v + weigh d w.
Proof.
  intros nv nw pv pw. destruct v as [x|p s|v]; [cbn in pv; lia| |now destruct (nv v)]. destruct w as [y|q t|w]; [cbn in pw; lia| |now destruct (nw w)].
  cbn [NF.vdim weigh NF.cmp NF.cmp_word]. intros zv zw. unfold NF.join. destruct (Nat.eqb_spec p q) as [<-|ne]; [split; [easy|apply weigh_app]|].
  destruct (Nat.ltb_spec p q); (split; [easy|]); cbn [weigh]; unfold NF.join_left, NF.join_right.
  - destruct (Nat.eqb_spec p 1) as [->|]; [|apply weigh_left]. rewrite (proj1 (weigh_before d s (zv eq_refl ltac:(lia)))), (zv eq_refl) by lia. reflexivity.
  - destruct (Nat.eqb_spec q 1) as [->|]; [|rewrite weigh_right; lia]. rewrite (proj1 (weigh_after d t (zw eq_refl ltac:(lia)))), (zw eq_refl) by lia. lia.
Qed.
Lemma weigh_leaf d x : weigh d (leaf x) = weight d x.
Proof. unfold leaf, NF.leaf. destruct (adim x); cbn; lia. Qed.

(* ** Cells whose source has a smaller weight than their target *)
Record clear (c : vcell) : Prop := {
  clear_unit : forall l j, unitless (at_ c l j);
  clear_low : forall l j d, j < d -> weigh d (at_ c l j) = 0;
  clear_ends : forall j, S j = vdim c -> weigh j (at_ c false j) < weigh j (at_ c true j) }.
Lemma at_dim (c : vcell) l j : good c -> NF.vdim (at_ c l j) = Nat.min j (vdim c).
Proof.
  intros [d _]. destruct (Nat.le_gt_cases j (vdim c)) as [le|gt]; [rewrite d by exact le; lia|].
  rewrite (at_top c l j), <- (at_top c l (vdim c)), d by lia. lia.
Qed.
Lemma clear_join k c d : composable k c d -> meet k c d -> good c -> good d -> clear c -> clear d -> clear (join k c d).
Proof.
  intros on me gc gd [uc lc ec] [ud ld ed]. pose proof on as (kc & kd & thin).
  (* above k, the faces are composites, and the weight of a composite is the sum *)
  assert (high : forall l j e, k < j -> j <= e -> unitless (NF.cmp (at_ c l j) (at_ d l j)) /\ weigh e (NF.cmp (at_ c l j) (at_ d l j)) = weigh e (at_ c l j) + weigh e (at_ d l j)).
  { intros l j e lt le. pose proof (at_dim c l j gc) as vc. pose proof (at_dim d l j gd) as vd.
    assert (short : forall (x : vcell) m, (forall l j d, j < d -> weigh d (at_ x l j) = 0) -> vdim x = m -> m < e -> weigh e (at_ x l j) = 0).
    { intros x m low <- small. destruct (Nat.le_gt_cases j (vdim x)); [destruct (Nat.eq_dec j e) as [->|]; [lia|apply low; lia]|]. rewrite (at_top x l j), <- (at_top x l (vdim x)) by lia. now apply low. }
    apply weigh_cmp; auto; try lia; intros one other.
    - destruct (Nat.eq_dec j 1) as [->|]; [lia|]. apply (short c (vdim c)); auto; lia.
    - destruct (Nat.eq_dec j 1) as [->|]; [lia|]. apply (short d (vdim d)); auto; lia. }
  split.
  - intros l j. rewrite at_join by exact on. destruct (Nat.ltb_spec j k); [auto|]. destruct (Nat.eqb_spec j k); [destruct l; auto|]. now apply (high l j j); [lia|].
  - intros l j e lt. rewrite at_join by exact on. destruct (Nat.ltb_spec j k); [auto|]. destruct (Nat.eqb_spec j k) as [->|]; [destruct l; auto|]. rewrite (proj2 (high l j e ltac:(lia) ltac:(lia))), lc, ld; auto.
  - intros j. unfold join at 1. rewrite build_dim. intros top. rewrite !at_join by exact on. destruct (Nat.ltb_spec j k); [lia|]. destruct (Nat.eqb_spec j k) as [->|ne].
    + pose proof (ec k ltac:(lia)) as a. pose proof (ed k ltac:(lia)) as b. rewrite (proj2 me) in a. lia.
    + rewrite !(proj2 (high _ j j ltac:(lia) ltac:(lia))). destruct (Nat.eq_dec (vdim c) (S j)) as [e|ne'].
      * pose proof (ec j ltac:(lia)). rewrite !(at_top d) by lia. lia.
      * pose proof (ed j ltac:(lia)). rewrite !(at_top c) by lia. lia.
Qed.

Section Linear.
Context {K : Type} (rule : coh_name -> K) (rule_name : K -> option bool) (T : table K).
Hypothesis plain_is : rule_name (rule plain_name) = Some true.
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name).
Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation ctx_home := (ctx_home rule_name).
Local Abbreviation has := (has rule_name). Local Abbreviation full := (full rule_name). Local Abbreviation wordy := (wordy rule_name).
Local Abbreviation tree_word := (tree_word K rule).

(* ** The word of a linear context *)
Lemma nth_dims (D : Ctx K) i : nth i (dims D) 0 = dim (match lookup D i with Some A => A | None => star end).
Proof.
  assert (size : forall D : Ctx K, length (dims D) = len D) by (induction D0; cbn; rewrite ?length_app; cbn; lia).
  induction D as [|D IH A]; [now destruct i|]. cbn [dims lookup]. destruct (Nat.eqb_spec i (len D)) as [->|ne].
  - now rewrite app_nth2, size, Nat.sub_diag by (rewrite size; lia).
  - destruct (Nat.lt_ge_cases i (len D)) as [lt|ge]; [now rewrite app_nth1 by now rewrite size|]. rewrite <- IH, (nth_overflow (dims D)), nth_overflow; rewrite ?length_app, ?size; cbn; lia.
Qed.
Lemma tree_dim D t : thin (dims D) t = true -> Words.cdim (tree_word D t) = height (dims D) t.
Proof.
  induction t as [i|k a IHa b IHb]; cbn [thin height tree_word]; [intros _; symmetry; apply nth_dims|]. rewrite !andb_true_iff, orb_true_iff, !Nat.ltb_lt, !Nat.eqb_eq. intros ((ta & tb) & la & lb & one).
  rewrite (sorted_join_dim rule), IHa, IHb by (rewrite ?IHa, ?IHb; auto; unfold SortedWords.composable; rewrite ?IHa, ?IHb; auto). reflexivity.
Qed.
Lemma tree_on D k a b : thin (dims D) (Join k a b) = true -> SortedWords.composable k (tree_word D a) (tree_word D b) /\ thin (dims D) a = true /\ thin (dims D) b = true.
Proof.
  cbn [thin]. rewrite !andb_true_iff, orb_true_iff, !Nat.ltb_lt, !Nat.eqb_eq. intros ((ta & tb) & la & lb & one). split; [|auto]. unfold SortedWords.composable. now rewrite !tree_dim.
Qed.
Lemma tree_wordy D t : thin (dims D) t = true -> wordy (snd (tree_word D t)).
Proof.
  induction t as [i|k a IHa b IHb]; [intros _; exact I|]. intros th. destruct (tree_on D k a b th) as (on & ta & tb). cbn [tree_word]. apply (joins_wordy rule rule_name T plain_is rows plain name_refl _ _ _ on). auto.
Qed.
(* The value of the word is the composite of the entries at the top cells, so their composite is defined *)
Lemma eval_has D t r z : goods r -> thin (dims D) t = true -> has r (tree_word D t) z -> eval t r = Some z.
Proof.
  intros g. revert z. induction t as [i|k a IHa b IHb]; intros z th h.
  - destruct h as ((c & e & fc) & v & _). cbn [eval tree_word snd] in *. destruct (var_value rule_name _ _ _ _ e fc) as [v' _]. rewrite v' in v. rewrite e. f_equal. destruct c, z. cbn in *. congruence.
  - destruct (tree_on D k a b th) as (on & ta & tb). cbn [tree_word] in h. destruct (joins rule rule_name T plain_is rows plain name_refl _ _ _ _ _ g on h) as (x & y & hx & hy & me & ->).
    cbn [eval]. rewrite (IHa x ta hx), (IHb y tb hy), (proj2 (composableb_iff k x y) (on_values rule_name _ _ _ _ _ _ hx hy on)), (proj2 (meetb_iff k x y) me). reflexivity.
Qed.

(* ** The ends of a linear composite differ generically *)
Lemma clear_type D A : rising_ty A = true -> ty_home A (generic_env D) -> forall v, unitless v -> (forall d, dim A < d -> weigh d v = 0) -> clear (ty_value A (generic_env D), v).
Proof.
  induction A as [|B IH t u g|B IH t u]; intros ri h v nv low.
  { split; [intros l j; now rewrite at_top by (cbn; lia)|intros l j d lt; rewrite at_top by (cbn; lia); apply low; cbn; lia|cbn; lia]. }
  all: cbn [rising_ty] in ri; destruct t as [s| |]; try discriminate; destruct u as [t| |]; try discriminate; apply andb_true_iff in ri as [ri lt]; apply Nat.ltb_lt in lt.
  all: destruct h as (hB & (c & ec & fc) & (d & ed & fd)); rewrite ?value_arr, ?value_eqv; rewrite (proj1 (var_value rule_name _ _ _ _ ec fc)), (proj1 (var_value rule_name _ _ _ _ ed fd)).
  all: apply (generic_entry rule_name) in ec, ed; unfold Values.cdim in ec, ed; rewrite fc in ec; rewrite fd in ed; rewrite ec, ed; clear c ec fc d ed fd.
  all: set (p := ty_value B (generic_env D)) in *; assert (size : length p = dim B) by apply value_dim.
  all: assert (cl : clear (p, leaf (generic s (length p)))) by (apply IH; auto; [intros x; apply leaf_no_unit|intros d gt; rewrite weigh_leaf; cbn; destruct (Nat.eqb_spec (length p) d); [lia|reflexivity]]).
  all: assert (faces : forall l j, at_ (p ++ [(leaf (generic s (length p)), leaf (generic t (length p)))], v) l j =
    if j <? length p then at_ (p, leaf (generic s (length p))) l j else if j =? length p then leaf (generic (if l then t else s) (length p)) else v).
  1, 3: intros l j; destruct (Nat.ltb_spec j (length p)) as [sm|bg];
    [unfold at_; cbn [fst snd]; rewrite nth_error_app1 by exact sm; destruct (nth_error p j) eqn:e; [reflexivity|]; apply nth_error_None in e; lia|];
    destruct (Nat.eqb_spec j (length p)) as [->|]; [unfold at_; cbn [fst snd]; rewrite nth_error_app2, Nat.sub_diag by lia; now destruct l|];
    rewrite at_top; [reflexivity|unfold Values.cdim; cbn; rewrite length_app; cbn; lia].
  all: split; [intros l j; rewrite faces; destruct (Nat.ltb_spec j (length p)); [apply cl|]; destruct (Nat.eqb_spec j (length p)); [intros x; apply leaf_no_unit|exact nv]
    |intros l j d gt; rewrite faces; destruct (Nat.ltb_spec j (length p)); [now apply cl|]; destruct (Nat.eqb_spec j (length p)); [rewrite weigh_leaf; cbn; destruct (Nat.eqb_spec (length p) d); [lia|reflexivity]|apply low; cbn; lia]
    |unfold Values.cdim; cbn [fst]; rewrite length_app; cbn [length]; intros j ej; assert (j = length p) as -> by lia; rewrite !faces, Nat.ltb_irrefl, Nat.eqb_refl, !weigh_leaf; cbn; now rewrite Nat.eqb_refl].
Qed.
Lemma clear_entry D i c : rising D = true -> ctx_home D -> entry (generic_env D) i = Some c -> clear c.
Proof.
  induction D as [|D IH A]; [discriminate|]. cbn [rising SurfaceValue.ctx_home]. rewrite andb_true_iff. intros [rD rA] [hD hA]. cbn [SurfaceValue.generic_env entry]. destruct (Nat.eqb i (length (generic_env D))); [|now apply IH].
  intros [= <-]. apply clear_type; [exact rA|apply hA, generic_fits|intros x; apply leaf_no_unit|]. intros d gt. rewrite weigh_leaf. cbn [weight]. rewrite (value_dim rule_name). destruct (Nat.eqb_spec (dim A) d); [lia|reflexivity].
Qed.
Lemma clear_eval D t c : rising D = true -> ctx_home D -> eval t (generic_env D) = Some c -> clear c.
Proof.
  intros ri h. pose proof (fits_good rule_name _ _ (generic_fits rule_name D)) as g. revert c. induction t as [i|k a IHa b IHb]; intros c; cbn [eval]; [now apply clear_entry|].
  destruct (eval a _) as [x|] eqn:ea; [|discriminate]. destruct (eval b _) as [y|] eqn:eb; [|discriminate]. destruct (composableb k x y) eqn:on; [|discriminate]. destruct (meetb k x y) eqn:me; [|discriminate]. cbn [andb]. intros [= <-].
  apply clear_join; auto; [now apply composableb_iff|now apply meetb_iff|exact (eval_good _ _ _ g ea)|exact (eval_good _ _ _ g eb)].
Qed.
Lemma ends_differ (c : vcell) : clear c -> agree (fst c) = false.
Proof.
  intros [_ _ e]. unfold agree. destruct (ends (fst c)) as [[v w]|] eqn:h; [|reflexivity]. unfold same_value. destruct (eq_value v w) as [<-|]; [exfalso|reflexivity]. destruct c as [p x]. cbn [fst] in *.
  destruct p as [|y p] using rev_ind; [discriminate|]. specialize (e (length p)). unfold Values.cdim in e. cbn [fst] in e. rewrite length_app in e. cbn in e. specialize (e ltac:(lia)).
  rewrite !(ends_at _ _ x h) in e by (rewrite length_app; cbn; lia). cbn in e. lia.
Qed.

(* ** The composite and its word have one value *)
Theorem linear_value D A t s : linear D = true -> ctx_home D -> head rule_name t = Some (true, D, A, s) -> let w := tree_word D (tree_of (dims D)) in
  (forall r, fits D r -> full r w /\ tm_home (snd w) r (ty_value A r)) -> (forall r, fits D r -> SurfaceValue.bind rule_name D (SurfaceValue.sub_value rule_name s r) = r) ->
  forall r, fits D r -> tm_value t r (ty_value A r) = tm_value (snd w) r (ty_value A r).
Proof.
  intros lin hD h w homes self r f. unfold linear in lin. apply andb_true_iff in lin as [ri th].
  assert (all : forall r, fits D r -> composite (dims D) r = Some (ty_value A r, tm_value (snd w) r (ty_value A r))).
  { intros r' f'. pose proof (fits_good rule_name _ _ f') as g. destruct (homes r' f') as [fu hA]. pose proof (eval_has D _ r' _ g th (full_has rule_name r' w g fu)) as e. unfold composite. rewrite e. unfold value_of.
    now rewrite (wordy_one rule_name _ _ _ _ (tree_wordy D _ th) hA (proj2 fu)). }
  rewrite (value_head rule_name _ _ _ _ _ _ _ h), (self r f). unfold head_value. rewrite fit_pair. unfold coherence_value.
  pose proof (all _ (generic_fits rule_name D)) as eg. apply (clear_eval D _ _ ri hD), ends_differ in eg. cbn [fst] in eg. rewrite eg, (all r f). apply fit_pair.
Qed.
End Linear.
Print Assumptions linear_value.
