(* The type of a morphism at an entry reads only the entries before it.

   [comp_ty_prefix]: comp_ty q E e A σ τ h is the same type over the first m entries of E, m ≥ e, and for other points σ′, τ′
   and maps h′ that agree with σ, τ, h below e (σ and τ also at e; the maps at the carriers, the
   cells at the other entries). The same for its parts. In Core/GrpdNatural.v (section
   Prefix) the entries that are left out are not carriers; here they are any entries.
   This and [comp_ty_subst] (Core/StructuresSubst.v) are the two equations of types that the induction over the entries of a
   signature needs (Core/MorphismTyped.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.StructuresNatural Core.BrepNatural.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.StructuresSubst.
Import ListNotations.
Module N := Core.StructuresNatural.

Section Prefix.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Hypothesis same_sound : forall k l, same k l = true -> k = l.
Lemma take_take m n (E : Ctx K) : m <= n -> Brep.take m (Brep.take n E) = Brep.take m E.
Proof.
  intros l. induction E as [|E IH A]; [reflexivity|]. cbn [Brep.take]. destruct (Nat.leb_spec (len (extend E A)) n) as [h|h]; [reflexivity|].
  rewrite IH. destruct (Nat.leb_spec (len (extend E A)) m); [lia|reflexivity].
Qed.
Lemma fold_same (f g : nat -> Tm K) l s0 : (forall j, In j l -> f j = g j) ->
  fold_left (fun s j => sub_extend s (f j)) l s0 = fold_left (fun s j => sub_extend s (g j)) l s0.
Proof. revert s0. induction l as [|j l IH]; intros s0 h; [reflexivity|]. cbn [fold_left]. rewrite (h j (or_introl eq_refl)). apply IH. intros; apply h; now right. Qed.

(* The operation at a list source reads the maps at the places only *)
Lemma lpre_low ps sa sb_ (hs hs' : nat -> Tm K) Z g : (forall i, i < length ps -> hs i = hs' i) -> lpre mm ps sa sb_ hs Z g = lpre mm ps sa sb_ hs' Z g.
Proof.
  intros h. unfold lpre. f_equal. assert (low : forall i, In i (seq 0 (length ps)) -> hs i = hs' i) by (intros i l; apply in_seq in l; apply h; lia).
  revert low. generalize (sb_, g). induction (seq 0 (length ps)) as [|i l IH]; intros [cur f] low; [reflexivity|].
  cbn [fold_left]. rewrite (low i (or_introl eq_refl)). apply IH. intros j lj. apply low. now right.
Qed.
Lemma linst_low ps (sa sb_ : list (Tm K)) hs hs' Z : (forall i, i < length ps -> hs i = hs' i) -> linst ps sa sb_ hs Z = linst ps sa sb_ hs' Z.
Proof. intros h. unfold linst. f_equal. f_equal. f_equal. apply map_ext_in. intros i l. apply in_seq in l. now rewrite h by lia. Qed.

Section Below.
Context (q m e : nat) (E : Ctx K).
Hypothesis em : e <= m. Hypothesis qe : q <= e. Hypothesis eE : e <= len E.
Local Notation E' := (Brep.take m E).
Section Acts.
Context (src src' tgt tgt' : Sub K) (hm hm' hc hc' : nat -> Tm K).
Hypothesis as_ : forall i, i < e -> sub_lookup src i = sub_lookup src' i.
Hypothesis at_ : forall i, i < e -> sub_lookup tgt i = sub_lookup tgt' i.
(* the maps are read at the carriers, the cells at the other entries *)
Hypothesis am : forall k, q <= k < e -> lookup E k = Some star -> hm k = hm' k.
Hypothesis ac : forall k, q <= k < e -> lookup E k <> Some star -> hc k = hc' k.
Lemma src_same t : tm_in e t = true -> subst_tm t src = subst_tm t src'. Proof. exact (proj2 (agree_in e src src' as_) t). Qed.
Lemma tgt_same t : tm_in e t = true -> subst_tm t tgt = subst_tm t tgt'. Proof. exact (proj2 (agree_in e tgt tgt' at_) t). Qed.
Lemma prefix_args_same j p p' : j <= e -> p = p' -> prefix_args q E j src tgt hm hc p = prefix_args q E' j src' tgt' hm' hc' p'.
Proof.
  intros je <-. unfold prefix_args. f_equal.
  rewrite (fold_same (fun k => subst_tm (var k) src) (fun k => subst_tm (var k) src')) by (intros k i; apply in_seq in i; apply as_; lia).
  rewrite (fold_same (fun k => subst_tm (var k) tgt) (fun k => subst_tm (var k) tgt')) by (intros k i; apply in_seq in i; apply at_; lia).
  apply fold_same. intros k i. apply in_seq in i. rewrite N.lookup_take by lia.
  destruct (lookup E k) as [[| |]|] eqn:l; first [apply am; [lia|exact l]|apply ac; [lia|rewrite l; discriminate]].
Qed.
Lemma shat_same t : tm_in e t = true -> shat st same mm q E src tgt hm hc t = shat st same mm q E' src' tgt' hm' hc' t.
Proof.
  intros it. unfold shat. rewrite N.classify_take by exact (tm_more _ _ _ em it). destruct (classify st same mm q E t) as [[k| |]|] eqn:c; try reflexivity.
  - destruct (N.classify_sort _ _ _ _ _ _ _ c) as [-> so]. rewrite am; [reflexivity|exact (sort_in q e E k so it)|].
    unfold sort_at in so. destruct (lookup E k) as [[| |]|]; rewrite ?andb_false_r in so; first [reflexivity|discriminate].
  - pose proof (top_in q e t it qe) as je. unfold open_index. rewrite take_take by lia. f_equal. f_equal. apply prefix_args_same; [exact je|]. now rewrite src_same.
Qed.
Lemma lmaps_same ts i : forallb (tm_in e) ts = true -> i < length ts -> lmaps st same mm q E src tgt hm hc ts i = lmaps st same mm q E' src' tgt' hm' hc' ts i.
Proof. intros it l. unfold lmaps. rewrite shat_same; [reflexivity|]. rewrite forallb_forall in it. now apply it, nth_In. Qed.
Lemma each_same (r r' : Sub K) ts : (forall t, tm_in e t = true -> subst_tm t r = subst_tm t r') -> forallb (tm_in e) ts = true -> map (fun t => subst_tm t r) ts = map (fun t => subst_tm t r') ts.
Proof. intros h i. apply map_ext_in. intros t it. apply h. rewrite forallb_forall in i. now apply i. Qed.
Lemma levels_same ds : levels_in e ds -> at_tgt tgt ds = at_tgt tgt' ds.
Proof. intros h. unfold at_tgt. apply map_ext_in. intros [[d u] w] i. unfold levels_in in h. rewrite Forall_forall in h. destruct (h _ i) as [iu iw]. cbn [fst snd] in iu, iw. now rewrite !tgt_same. Qed.
Lemma whisk_same A c : ty_in e A = true -> whisk st cell same mm q E src tgt hm hc A c = whisk st cell same mm q E' src' tgt' hm' hc' A c.
Proof.
  intros iA. unfold whisk. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. rewrite <- (shat_same Sr iS), <- !src_same, <- !tgt_same, N.classify_take, N.list_parts_take by first [assumption|now apply (tm_more e)].
    destruct (classify st same mm q E Sr); [reflexivity|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|reflexivity]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|reflexivity]. destruct (args_in same mm same_sound _ _ _ la iS) as [its _].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    rewrite (each_same src src' ts src_same its), (each_same tgt tgt' ts tgt_same its). apply lpre_low. intros i l. apply lmaps_same; [exact its|lia].
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). rewrite <- (shat_same Sr iS), <- !src_same, <- !tgt_same, <- levels_same, N.classify_take, N.list_parts_take by first [assumption|now apply (tm_more e)].
    destruct (classify st same mm q E Sr); [reflexivity|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|reflexivity]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|reflexivity]. destruct (args_in same mm same_sound _ _ _ la iS) as [its _].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    rewrite (each_same src src' ts src_same its), (each_same tgt tgt' ts tgt_same its). unfold lwhisk, lwhiskP.
    rewrite (linst_low ps _ _ _ (lmaps st same mm q E' src' tgt' hm' hc' ts)); [reflexivity|]. intros i l. apply lmaps_same; [exact its|lia].
Qed.
Lemma ctype_same A : ty_in e A = true -> ctype st cell same mm q E src tgt hm hc A = ctype st cell same mm q E' src' tgt' hm' hc' A.
Proof.
  intros iA. unfold ctype. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. now rewrite src_same, tgt_same.
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). cbv zeta. rewrite <- (shat_same Sr iS), <- !src_same, <- !tgt_same, <- levels_same, N.classify_take, N.list_parts_take by first [assumption|now apply (tm_more e)].
    destruct (classify st same mm q E Sr); [reflexivity|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|reflexivity]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|reflexivity]. destruct (args_in same mm same_sound _ _ _ la iS) as [its _].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    rewrite (each_same src src' ts src_same its), (each_same tgt tgt' ts tgt_same its). unfold ltype, ltypeP.
    rewrite (linst_low ps _ _ _ (lmaps st same mm q E' src' tgt' hm' hc' ts)); [reflexivity|]. intros i l. apply lmaps_same; [exact its|lia].
Qed.
End Acts.
Lemma nat_head_same A : nat_head st cell same mm q E e A = nat_head st cell same mm q E' e A.
Proof. unfold nat_head. now rewrite take_take. Qed.
End Below.
(* 1_σ at k does not depend on the entries after k *)
Lemma one_f_same q m (E : Ctx K) : ctx_in E = true -> forall f f' k, k < f -> k < f' -> q <= k < m -> k < len E ->
  one_f st cell same mm f q E k = one_f st cell same mm f' q (Brep.take m E) k.
Proof.
  intros sc. induction f as [|f IH]; intros f' k kf kf' km kE; [lia|]. destruct f' as [|f']; [lia|]. cbn [one_f]. rewrite N.lookup_take by lia.
  destruct (lookup E k) as [A|] eqn:l; [|reflexivity]. pose proof (lookup_in _ _ _ sc l) as iA.
  assert (w : whisk st cell same mm q E (ids k) (ids k) (fun m => one (var m)) (one_f st cell same mm f q E) A (var k) =
    whisk st cell same mm q (Brep.take m E) (ids k) (ids k) (fun m => one (var m)) (one_f st cell same mm f' q (Brep.take m E)) A (var k)).
  { apply (whisk_same q m k E); try lia; try reflexivity; [|exact iA]. intros j lj _. apply IH; lia. }
  rewrite (nat_head_same q m k E) by lia. destruct A; [reflexivity|now rewrite w..].
Qed.
Lemma one_at_same q m (E : Ctx K) k : ctx_in E = true -> q <= k < m -> k < len E -> one_at st cell same mm q E k = one_at st cell same mm q (Brep.take m E) k.
Proof. intros sc km kE. unfold one_at. apply one_f_same; auto. Qed.
Theorem comp_ty_prefix q m e (E : Ctx K) A src src' tgt tgt' hm hm' hc hc' : ctx_in E = true -> q <= e -> e <= m -> e < len E -> ty_in e A = true ->
  (forall i, i <= e -> sub_lookup src i = sub_lookup src' i) -> (forall i, i <= e -> sub_lookup tgt i = sub_lookup tgt' i) ->
  (forall k, q <= k < e -> lookup E k = Some star -> hm k = hm' k) -> (forall k, q <= k < e -> lookup E k <> Some star -> hc k = hc' k) ->
  comp_ty st cell same mm q E e A src tgt hm hc = comp_ty st cell same mm q (Brep.take m E) e A src' tgt' hm' hc'.
Proof.
  intros sc qe em eE iA as_ at_ am ac.
  assert (as' : forall i, i < e -> sub_lookup src i = sub_lookup src' i) by (intros; apply as_; lia).
  assert (at' : forall i, i < e -> sub_lookup tgt i = sub_lookup tgt' i) by (intros; apply at_; lia).
  unfold comp_ty. cbv zeta. rewrite (ctype_same q m e E em qe ltac:(lia) src src' tgt tgt' hm hm' hc hc' as' at' am ac A iA). f_equal.
  - rewrite (nat_head_same q m e E em). f_equal. apply (prefix_args_same q m e E); auto; try lia.
    cbn [subst_tm]. rewrite (as_ e (le_n _)). apply (whisk_same q m e E); auto; try lia.
    + intros k lk _. cbn [subst_tm]. now rewrite as' by lia.
    + intros k lk _. rewrite <- (one_at_same q m E k) by (auto; lia). apply (proj2 (agree_in e _ _ as')). apply (tm_more (S k)); [lia|]. apply one_at_scope; [exact same_sound|exact sc|lia].
  - cbn [subst_tm]. rewrite (at_ e (le_n _)). now apply (whisk_same q m e E); auto; lia.
Qed.
End Prefix.
Print Assumptions comp_ty_prefix.
