(* The context of (nat), Γ, σ, τ, h, is well formed, and (σ, 1_σ) is a point of it, for every signature.

   E is a well formed context with q parameters whose entries (nat) can act on ([any_signature]): carriers, operations and
   cells of any dimension, with formers applied to entries as sources and targets. By induction on the number j of entries:
     [good j]      the context of the generic morphism over the first j entries, Core/Structures.v's [ncx q E j], is well
                   formed, and 1_σ (1 at a carrier, the cell of (nat-β) at another entry) is a morphism from σ to σ;
     [comps_typed] a morphism (σ, τ, h), given entry by entry ([mor]), is a point of that context;
     [nat_typed], [beta_typed]   so the terms p⟨h⟩ and p⟨1_σ⟩ ≡ p over the first j entries are well typed, at every type C;
     [direct_acts] so S(h) at a source S, and S(h) ; c, are well typed at the next entry, when its source is one object;
     [comp_typed]  so the type of its component h_e is a type;
     [good_all], [nat_facts]     and so j can grow, up to all of E.
   The types on the two sides of each step agree by [comp_ty_subst] (Core/StructuresSubst.v: substitution) and
   [comp_ty_prefix] (Core/StructuresPrefix.v: entries that are left out). S(h) ; c is typed by Core/WhiskerTyped.v.

   What is assumed. [all_act]: at each entry that is not a carrier, S(h) ; c is well typed when the induction holds up to that
   entry. It is proved when the source of every entry is one object ([direct_all]). At a source that is a list ⟪T₁ … Tₙ⟫ it is
   not proved here, and everything else in this file holds for such entries once it is.
   T is any table with the coherence rule, its side conditions, and the rows (nat) and (nat-β) of Core/Structures.v, such as the
   kernel's (Core/RowsTyped.v). Signatures that show data (Core/StructuresGrpd.v) follow from the case without data, in Core/RowsTypedData.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax GraySupport PastingCheck.
From CaTTExp Require Core.StructuresNatural Core.BrepNatural Core.Desc.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.ContractInduction Core.Contract Core.ContractDeep Core.Brep Core.Telescope Core.Multimap Core.StructureNames Core.Structures Core.StructuresSubst Core.StructuresPrefix Core.WhiskerTyped.
Import ListNotations.
Module N := Core.StructuresNatural.
Module TS := CaTTExp.Core.Subst.

Section Typed.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (mm : Multimap.mm_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation same := (same_name K T).
Hypothesis nat_rule : forall k E C r, k = s_nat \/ k = s_nat_beta -> forall q,
  st_rows st cell same mm (mk_st k true q 0) (d_ctx E [] (d_ty C d_nil)) = Some r -> term_rows K T (st (mk_st k true q 0)) (d_ctx E [] (d_ty C d_nil)) = Some r.
Let sound := same_name_sound K T.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).

(* 1. A typed term is typed over the entries up to the last one that it mentions *)
Fixpoint low_ty n G A (d : ok_ty G A) {struct d} : ty_in n A = true -> ok_ty (Brep.take n G) A
with low_tm n G t A (d : ok_tm G t A) {struct d} : tm_in n t = true -> ok_tm (Brep.take n G) t A
with low_sub n G s D (d : ok_sub G s D) {struct d} : sub_in n s = true -> ok_sub (Brep.take n G) s D.
Proof.
  - destruct d; cbn [ty_in]; intros i.
    + constructor.
    + apply andb_true_iff in i as [i i']. apply andb_true_iff in i' as [i' i'']. constructor; auto.
    + apply andb_true_iff in i as [i i']. apply andb_true_iff in i' as [i' i'']. constructor; auto.
    + apply andb_true_iff in i as [i i']. apply andb_true_iff in i' as [i' i'']. constructor; auto.
  - destruct d; cbn [tm_in]; intros h.
    + constructor. rewrite N.lookup_take by now apply Nat.ltb_lt. assumption.
    + constructor; auto.
    + econstructor; eauto.
  - destruct d; cbn [sub_in]; intros i; [constructor|]. apply andb_true_iff in i as [i i']. constructor; auto.
Qed.
Lemma grows_fold {B : Type} (f : B -> Ty K) l : forall E F : Ctx K, grows E F -> grows E (fold_left (fun G k => extend G (f k)) l F).
Proof. induction l as [|A l IH]; intros E F g; [exact g|]. cbn [fold_left]. apply IH. intros i C h. apply lookup_wk. now apply g. Qed.
Lemma grows_inst (P : Ctx K) q s E : grows P (instantiate P q s E).
Proof. induction E as [|E IH A]; cbn [instantiate]; [intros ? ? f; exact f|]. destruct (Nat.leb (len (extend E A)) q); [intros ? ? f; exact f|]. intros i B f. apply lookup_wk. now apply IH. Qed.
Lemma look_new (f : nat -> Tm K) s a m i : i < m -> sub_lookup (fold_left (fun s k => sub_extend s (f k)) (seq a m) s) (sub_len s + i) = f (a + i).
Proof.
  revert i. induction m as [|m IH]; intros i l; [lia|]. rewrite seq_S, fold_left_app. cbn [fold_left sub_lookup]. rewrite N.fold_sub_len, length_seq.
  destruct (Nat.eqb_spec (sub_len s + i) (sub_len s + m)); [f_equal; lia|apply IH; lia].
Qed.
Lemma look_old (f : nat -> Tm K) l : forall s i, i < sub_len s -> sub_lookup (fold_left (fun s k => sub_extend s (f k)) l s) i = sub_lookup s i.
Proof. induction l as [|a l IH]; intros s i h; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn [sub_len]; lia). now apply snoc_old. Qed.
Lemma ctx_new (f : nat -> Ty K) G a m i : i < m -> lookup (fold_left (fun G k => extend G (f k)) (seq a m) G) (len G + i) = Some (f (a + i)).
Proof.
  revert i. induction m as [|m IH]; intros i l; [lia|]. rewrite seq_S, fold_left_app. cbn [fold_left lookup]. rewrite N.fold_ctx_len, length_seq.
  destruct (Nat.eqb_spec (len G + i) (len G + m)); [do 2 f_equal; lia|apply IH; lia].
Qed.
(* a point of E followed by a point of the later entries of F over it *)
Lemma onto G s P q F : q <= len F -> ok_ctx F -> ok_sub G s P -> q <= len P -> forall t, ok_sub G t F -> (forall i, i < q -> sub_lookup t i = sub_lookup s i) ->
  ok_sub G (fold_left (fun a k => sub_extend a (sub_lookup t k)) (seq q (len F - q)) s) (instantiate P q (ids q) F).
Proof.
  intros qF wF ds qP. induction wF as [|F A wF IH dA]; intros t dt low.
  - cbn [len] in qF |- *. cbn. exact ds.
  - destruct (Nat.eq_dec q (S (len F))) as [->|ne]; [rewrite instantiate_nothing by reflexivity; cbn [len]; rewrite Nat.sub_diag; exact ds|]. cbn [len] in qF |- *.
    inversion dt as [|? t' ? x ? dt' dx]; subst. pose proof (sub_length _ _ _ _ dt') as lt'.
    rewrite instantiate_snoc by lia. replace (S (len F) - q) with (S (len F - q)) by lia. rewrite seq_S, fold_left_app. cbn [fold_left].
    replace (q + (len F - q)) with (len F) by lia.
    rewrite (fold_same _ (fun k => sub_lookup t' k)) by (intros k i; apply in_seq in i; apply snoc_old; lia).
    assert (low' : forall i, i < q -> sub_lookup t' i = sub_lookup s i) by (intros i l; rewrite <- low by exact l; symmetry; apply snoc_old; lia).
    specialize (IH ltac:(lia) t' dt' low'). constructor; [exact IH|]. rewrite snoc_last by lia.
    set (s' := fold_left _ _ _) in *. replace (subst_ty (subst_ty A (model P q (ids q) F)) s') with (subst_ty A t'); [exact dx|].
    pose proof (sub_length _ _ _ _ ds) as ls. pose proof (sub_length _ _ _ _ IH) as ls'. rewrite instantiate_len in ls'.
    assert (lm : sub_len (model P q (ids q) F) = len F) by (unfold model; rewrite extend_sub_len, ids_len; lia).
    assert (ag : forall i, i < len F -> sub_lookup (compose (model P q (ids q) F) s') i = sub_lookup t' i).
    { intros i l. rewrite lookup_compose by lia. unfold model. destruct (Nat.ltb_spec i q) as [iq|iq].
      - rewrite N.extend_sub_lookup_low by (rewrite ids_len; lia). rewrite ids_lookup. cbn [subst_tm]. rewrite low' by exact iq. unfold s'. apply look_old. lia.
      - rewrite N.extend_sub_lookup_high by (rewrite ids_len; lia). cbn [subst_tm]. rewrite ids_len, <- ls. unfold s'. rewrite look_new by lia. f_equal. lia. }
    rewrite (proj1 assoc) by (rewrite lm; exact (TS.ty_scope _ _ _ _ dA)). symmetry. exact (proj1 (agree_in (len F) _ _ ag) A (TS.ty_scope _ _ _ _ dA)).
Qed.
Lemma one_ok G a : ok_tm G a star -> ok_tm G (one a) (arr star a a).
Proof.
  intros da. change (ok_tm G (coh (extend empty star) (arr star (v 0) (v 0)) (sub_extend sub_empty a)) (subst_ty (arr star (v 0) (v 0)) (sub_extend sub_empty a))).
  destruct sides as (s1 & s2 & s3).
  assert (w : ok_ctx (extend empty star)) by (constructor; constructor).
  constructor; [rewrite s1; reflexivity|reflexivity|reflexivity|rewrite s2, s3; reflexivity|exact w|constructor; try constructor; reflexivity|constructor; [constructor|exact da]].
Qed.

(* 2. A morphism of the first e entries of E: points σ, τ of the first n ≥ e entries over the same parameters, a map h_k at
   each carrier k < e and a cell h_k at each other entry *)
Section Signature.
Context (q : nat) (E : Ctx K).
Hypothesis wE : ok_ctx E. Hypothesis sg : any_signature st same mm q E = true.
Local Notation Ty_ := (comp_ty st cell same mm q E). Local Notation ctype_ := (ctype st cell same mm q E). Local Notation whisk_ := (whisk st cell same mm q E).
Local Notation E_ j := (Brep.take j E).
Record mor G n e (src tgt : Sub K) (hm hc : nat -> Tm K) : Type := {
  m_q : q <= e; m_n : e <= n; m_E : n <= len E;
  m_src : ok_sub G src (E_ n); m_tgt : ok_sub G tgt (E_ n);
  m_fs : forall i, i < q -> sub_lookup src i = v i; m_ft : forall i, i < q -> sub_lookup tgt i = v i;
  m_hm : forall k, q <= k < e -> lookup E k = Some star -> ok_tm G (hm k) (arr star (sub_lookup src k) (sub_lookup tgt k));
  m_hc : forall k A, q <= k < e -> lookup E k = Some A -> A <> star -> ok_tm G (hc k) (Ty_ k A src tgt hm hc) }.
Definition idm (src : Sub K) (k : nat) : Tm K := one (subst_tm (v k) src).
Definition idc (src : Sub K) (k : nat) : Tm K := subst_tm (one_at st cell same mm q E k) src.
Lemma mor_less G n e e' src tgt hm hc : mor G n e src tgt hm hc -> q <= e' <= e -> mor G n e' src tgt hm hc.
Proof. intros [] l. constructor; auto; try lia; intros; [apply m_hm0|apply m_hc0]; auto; lia. Qed.
Lemma sE : ctx_in E = true. Proof. exact (ctx_scope _ _ _ wE). Qed.
Lemma lenE j : j <= len E -> len (E_ j) = j. Proof. intros l. rewrite N.take_len_min. lia. Qed.
Lemma wEj j : ok_ctx (E_ j). Proof. apply Core.Desc.take_ok, wE. Qed.
Lemma entry_ty e A : lookup E e = Some A -> ok_ty (E_ e) A.
Proof. intros l. pose proof (wEj (S e)) as w. rewrite (Core.Desc.take_next _ _ _ l) in w. now inversion w. Qed.
Lemma entry_in e A : lookup E e = Some A -> ty_in e A = true. Proof. apply lookup_in, sE. Qed.
Lemma more_entries j n : j <= n -> n <= len E -> ok_sub (E_ n) (ids j) (E_ j).
Proof.
  intros l lE. rewrite <- (lenE j) at 1 by lia. apply ids_into; [|apply wEj]. intros i A h. pose proof (lookup_below _ _ _ h) as b. rewrite lenE in b by lia.
  rewrite N.lookup_take in h |- * by lia. exact h.
Qed.
(* the first j entries of a point *)
Lemma first_sub G n s j : ok_sub G s (E_ n) -> j <= n -> n <= len E -> ok_sub G (compose (ids j) s) (E_ j).
Proof. intros d l lE. apply (sub_subst K T (E_ n)); [exact d|apply ctx_scope with (T := T), wEj|now apply more_entries|apply ctx_scope with (T := T), wEj]. Qed.
Lemma first_look (s : Sub K) j i : i < j -> sub_lookup (compose (ids j) s) i = sub_lookup s i.
Proof. intros l. rewrite lookup_compose by now rewrite ids_len. now rewrite ids_lookup. Qed.
Lemma at_ty G n s j A : ok_sub G s (E_ n) -> j <= n -> n <= len E -> ok_ty (E_ j) A -> ok_ty G (subst_ty A s).
Proof.
  intros d l lE dA. pose proof (ty_subst K T _ _ _ (first_sub _ _ _ _ d l lE) (ctx_scope K T _ (wEj j)) _ dA) as h.
  pose proof (TS.ty_scope _ _ _ _ dA) as i. rewrite lenE in i by lia. now rewrite (proj1 (agree_in j _ _ (first_look s j)) A i) in h.
Qed.
Lemma at_tm G n s j t A : ok_sub G s (E_ n) -> j <= n -> n <= len E -> ok_ty (E_ j) A -> ok_tm (E_ j) t A -> ok_tm G (subst_tm t s) (subst_ty A s).
Proof.
  intros d l lE dA dt. pose proof (tm_subst K T _ _ _ (first_sub _ _ _ _ d l lE) (ctx_scope K T _ (wEj j)) _ _ dt) as h.
  pose proof (TS.ty_scope _ _ _ _ dA) as i. pose proof (TS.tm_scope _ _ _ _ _ dt) as i'. rewrite lenE in i, i' by lia.
  now rewrite (proj1 (agree_in j _ _ (first_look s j)) A i), (proj2 (agree_in j _ _ (first_look s j)) t i') in h.
Qed.
Lemma at_entry G n s k A : ok_sub G s (E_ n) -> k < n -> n <= len E -> lookup E k = Some A -> ok_tm G (sub_lookup s k) (subst_ty A s).
Proof. intros d l lE h. apply (var_subst K T (E_ n)); [exact d|apply ctx_scope with (T := T), wEj|now rewrite N.lookup_take]. Qed.

(* The point of the context of (nat) at j *)
Definition comps j (src tgt : Sub K) (hm hc : nat -> Tm K) : Sub K :=
  let comp_at k := match lookup E k with Some star => hm k | _ => hc k end in
  fold_left (fun s k => sub_extend s (comp_at k)) (seq q (j - q))
      (fold_left (fun s k => sub_extend s (subst_tm (var k) tgt)) (seq q (j - q))
         (fold_left (fun s k => sub_extend s (subst_tm (var k) src)) (seq q (j - q)) (ids q))).
Section Look.
Context (j : nat) (qj : q <= j) (src tgt : Sub K) (hm hc : nat -> Tm K).
Hypothesis fs : forall i, i < q -> sub_lookup src i = v i. Hypothesis ft : forall i, i < q -> sub_lookup tgt i = v i.
Lemma comps_len : sub_len (comps j src tgt hm hc) = j + (j - q) + (j - q).
Proof. unfold comps. cbv zeta. rewrite !N.fold_sub_len, ids_len, length_seq. lia. Qed.
Lemma comps_src i : i < j -> sub_lookup (comps j src tgt hm hc) i = sub_lookup src i.
Proof.
  intros l. unfold comps. cbv zeta. rewrite !look_old by (rewrite ?N.fold_sub_len, ids_len, ?length_seq; lia). destruct (Nat.ltb_spec i q) as [iq|iq].
  - rewrite look_old, ids_lookup by (rewrite ids_len; lia). now rewrite fs.
  - replace i with (sub_len (@ids K q) + (i - q)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. cbn [subst_tm]. f_equal. lia.
Qed.
Lemma comps_tgt i : q <= i < j -> sub_lookup (comps j src tgt hm hc) (j + (i - q)) = sub_lookup tgt i.
Proof.
  intros l. unfold comps. cbv zeta. rewrite look_old by (rewrite ?N.fold_sub_len, ids_len, ?length_seq; lia).
  set (s := fold_left _ (seq q (j - q)) (ids q)). assert (ls : sub_len s = j) by (unfold s; rewrite N.fold_sub_len, ids_len, length_seq; lia).
  rewrite <- ls at 2. rewrite look_new by lia. cbn [subst_tm]. f_equal. lia.
Qed.
Lemma comps_h i : q <= i < j -> sub_lookup (comps j src tgt hm hc) (j + (j - q) + (i - q)) = match lookup E i with Some star => hm i | _ => hc i end.
Proof.
  intros l. unfold comps. cbv zeta.
  set (s := fold_left _ (seq q (j - q)) (fold_left _ (seq q (j - q)) (ids q))). assert (ls : sub_len s = j + (j - q)) by (unfold s; rewrite !N.fold_sub_len, ids_len, length_seq; lia).
  rewrite <- ls. rewrite look_new by lia. now replace (q + (i - q)) with i by lia.
Qed.
Lemma tsub_comps i : i < j -> sub_lookup (compose (tsub q j) (comps j src tgt hm hc)) i = sub_lookup tgt i.
Proof.
  intros l. unfold tsub. rewrite lookup_compose by (rewrite extend_sub_len, ids_len; lia). destruct (Nat.ltb_spec i q) as [iq|iq].
  - rewrite N.extend_sub_lookup_low by (rewrite ids_len; lia). rewrite ids_lookup. cbn [subst_tm]. rewrite comps_src by lia. now rewrite fs, ft.
  - rewrite N.extend_sub_lookup_high by (rewrite ids_len; lia). rewrite ids_len. cbn [subst_tm]. apply comps_tgt. lia.
Qed.
Lemma hv_comps i : q <= i < j -> subst_tm (hv q j i) (comps j src tgt hm hc) = match lookup E i with Some star => hm i | _ => hc i end.
Proof. intros l. unfold hv. cbn [subst_tm]. now apply comps_h. Qed.
End Look.
Lemma sub_ext (r s : Sub K) : sub_len r = sub_len s -> (forall i, i < sub_len s -> sub_lookup r i = sub_lookup s i) -> r = s.
Proof.
  revert s. induction r as [|r IH t]; intros [|s u]; cbn [sub_len]; intros l h; try discriminate; [reflexivity|]. injection l as l.
  f_equal; [apply IH; [exact l|]; intros i il; specialize (h i ltac:(lia)); now rewrite !snoc_old in h by lia|].
  specialize (h (sub_len s) ltac:(lia)). now rewrite !snoc_last in h by lia.
Qed.
Lemma sub_grown F F' s D : ok_ctx F -> grows F F' -> ok_sub F s D -> ok_ctx D -> ok_sub F' s D.
Proof.
  intros wF g d wD. pose proof (sub_subst K T _ _ _ (ids_into K T F F' g wF) (ctx_scope K T _ wF) _ _ d (ctx_scope K T _ wD)) as h.
  now rewrite (proj2 (proj2 (subst_ids _))) in h.
Qed.
(* the type of a component over the first j entries, and at points that agree *)
Lemma Ty_same m k A src src' tgt tgt' hm hm' hc hc' : q <= k < m -> m <= len E -> lookup E k = Some A ->
  (forall i, i <= k -> sub_lookup src i = sub_lookup src' i) -> (forall i, i <= k -> sub_lookup tgt i = sub_lookup tgt' i) ->
  (forall i, q <= i < k -> lookup E i = Some star -> hm i = hm' i) -> (forall i, q <= i < k -> lookup E i <> Some star -> hc i = hc' i) ->
  Ty_ k A src tgt hm hc = comp_ty st cell same mm q (E_ m) k A src' tgt' hm' hc'.
Proof. intros km mE l. intros. apply comp_ty_prefix; auto; try lia; [exact sE|exact (entry_in _ _ l)]. Qed.
Lemma Ty_agree k A src src' tgt tgt' hm hm' hc hc' : q <= k -> lookup E k = Some A ->
  (forall i, i <= k -> sub_lookup src i = sub_lookup src' i) -> (forall i, i <= k -> sub_lookup tgt i = sub_lookup tgt' i) ->
  (forall i, q <= i < k -> lookup E i = Some star -> hm i = hm' i) -> (forall i, q <= i < k -> lookup E i <> Some star -> hc i = hc' i) ->
  Ty_ k A src tgt hm hc = Ty_ k A src' tgt' hm' hc'.
Proof.
  intros qk l a b c d. pose proof (lookup_below _ _ _ l). rewrite (Ty_same (len E) k A src src' tgt tgt' hm hm' hc hc') by (auto; lia). now rewrite N.take_all by lia.
Qed.
Definition part_ctx j k : Ctx K := fold_left (fun G i => extend G (mor_ty st cell same mm q (E_ j) j i)) (seq q (k - q)) (instantiate (E_ j) q (ids q) (E_ j)).
Lemma ncx_part j : ncx st cell same mm q E j = part_ctx j j. Proof. reflexivity. Qed.
Lemma base_len j : q <= j <= len E -> len (instantiate (E_ j) q (ids q) (E_ j)) = j + (j - q).
Proof. intros l. rewrite instantiate_len, lenE by lia. lia. Qed.
Lemma part_look j k i : q <= i < k -> k <= j <= len E -> lookup (part_ctx j k) (j + (j - q) + (i - q)) = Some (mor_ty st cell same mm q (E_ j) j i).
Proof. intros l lE. unfold part_ctx. rewrite <- (base_len j) by lia. rewrite ctx_new by lia. do 2 f_equal. lia. Qed.
Lemma base_ok j : q <= j <= len E -> (ok_ctx (instantiate (E_ j) q (ids q) (E_ j)) * ok_sub (instantiate (E_ j) q (ids q) (E_ j)) (tsub q j) (E_ j))%type.
Proof.
  intros l. pose proof (instantiate_ok K T (E_ j) q (ids q) (E_ j) (wEj j) (wEj j)) as h. rewrite lenE in h by lia. unfold model in h. rewrite lenE in h by lia.
  apply h; [lia|]. rewrite take_take by lia. apply more_entries; lia.
Qed.
Lemma part_grows j k : grows (instantiate (E_ j) q (ids q) (E_ j)) (part_ctx j k). Proof. apply grows_fold. intros i A f; exact f. Qed.
Lemma part_grows_E j k : grows (E_ j) (part_ctx j k). Proof. apply grows_fold, grows_inst. Qed.
Lemma part_src j k : j <= len E -> ok_sub (part_ctx j k) (ids j) (E_ j).
Proof. intros l. rewrite <- (lenE j l) at 2. apply ids_into; [apply part_grows_E|apply wEj]. Qed.
Lemma part_tgt j k : q <= j <= len E -> ok_sub (part_ctx j k) (tsub q j) (E_ j).
Proof. intros l. destruct (base_ok j l) as [w d]. eapply sub_grown; [exact w|apply part_grows|exact d|apply wEj]. Qed.
Lemma tsub_look j i : q <= i < j -> sub_lookup (tsub q j) i = v (j + (i - q)).
Proof. intros l. unfold tsub. rewrite N.extend_sub_lookup_high by (rewrite ids_len; lia). now rewrite ids_len. Qed.
Lemma tsub_low j i : i < q -> sub_lookup (tsub q j) i = v i.
Proof. intros l. unfold tsub. rewrite N.extend_sub_lookup_low by (rewrite ids_len; lia). apply ids_lookup. Qed.
(* the generic morphism, as far as its context has been built *)
Lemma generic j k : q <= k <= j -> j <= len E -> mor (part_ctx j k) j k (ids j) (tsub q j) (hv q j) (hv q j).
Proof.
  intros l lE. constructor; try lia.
  - apply part_src; lia. - apply part_tgt; lia. - intros; apply ids_lookup. - intros; now apply tsub_low.
  - intros i il e. constructor. rewrite part_look by lia. unfold mor_ty. rewrite N.lookup_take, e, ids_lookup, tsub_look by lia. reflexivity.
  - intros i A il e ns. constructor. rewrite part_look by lia. unfold mor_ty. rewrite N.lookup_take, e by lia. f_equal.
    rewrite (Ty_same j i A (ids j) (ids j) (tsub q j) (tsub q j) (hv q j) (hv q j) (hv q j) (hv q j)) by (auto; lia). now destruct A.
Qed.
Lemma lookup_some (F : Ctx K) k : k < len F -> lookup F k <> None.
Proof. induction F as [|F IH B]; cbn [len lookup]; intros l; [lia|]. destruct (Nat.eqb_spec k (len F)); [discriminate|apply IH; lia]. Qed.
(* A morphism is a point of the context of (nat) *)
Theorem comps_typed G n e src tgt hm hc : mor G n e src tgt hm hc -> ok_sub G (comps e src tgt hm hc) (ncx st cell same mm q E e).
Proof.
  intros [qe en nE ds dt fs ft dm dc]. rewrite ncx_part.
  assert (d2 : ok_sub G (comps e src tgt hm hc) (part_ctx e e) -> ok_sub G (comps e src tgt hm hc) (part_ctx e e)) by auto. clear d2.
  set (h := fun k => match lookup E k with Some star => hm k | _ => hc k end).
  set (s1 := fold_left (fun s k => sub_extend s (subst_tm (var k) src)) (seq q (e - q)) (ids q)).
  set (s2 := fold_left (fun s k => sub_extend s (subst_tm (var k) tgt)) (seq q (e - q)) s1).
  assert (l1 : sub_len s1 = e) by (unfold s1; rewrite N.fold_sub_len, ids_len, length_seq; lia).
  assert (l2 : sub_len s2 = e + (e - q)) by (unfold s2; rewrite N.fold_sub_len, l1, length_seq; lia).
  assert (e1 : s1 = compose (ids e) src).
  { apply sub_ext; rewrite ?compose_len, ids_len; [exact l1|]. intros i l. rewrite first_look by exact l. rewrite <- (comps_src e qe src tgt hm hc fs i l).
    unfold comps. cbv zeta. fold s1. fold s2. fold h. rewrite look_old by lia. unfold s2. now rewrite look_old by lia. }
  assert (o1 : ok_sub G s1 (E_ e)) by (rewrite e1; now apply (first_sub G n)).
  assert (o2 : ok_sub G s2 (instantiate (E_ e) q (ids q) (E_ e))).
  { unfold s2. rewrite (fold_same _ (fun k => sub_lookup (compose (ids e) tgt) k)) by (intros k i; apply in_seq in i; symmetry; apply first_look; lia).
    pose proof (onto G s1 (E_ e) q (E_ e)) as o. rewrite lenE in o by lia. apply o; auto; try lia; [apply wEj|now apply (first_sub G n)|].
    intros i l. rewrite e1, !first_look by lia. now rewrite fs, ft. }
  assert (o3 : forall m, m <= e - q -> ok_sub G (fold_left (fun s k => sub_extend s (h k)) (seq q m) s2) (part_ctx e (q + m))); [|specialize (o3 (e - q) (le_n _)); now replace (q + (e - q)) with e in o3 by lia].
  induction m as [|m IH]; intros l; [unfold part_ctx; now replace (q + 0 - q) with 0 by lia|]. specialize (IH ltac:(lia)).
  unfold part_ctx in IH |- *. replace (q + S m - q) with (S m) by lia. replace (q + m - q) with m in IH by lia. rewrite !seq_S, !fold_left_app. cbn [fold_left].
  set (p := fold_left _ (seq q m) s2) in *. constructor; [exact IH|].
  assert (lp : sub_len p = e + (e - q) + m) by (unfold p; rewrite N.fold_sub_len, l2, length_seq; lia).
  assert (ep : forall i, i < sub_len p -> sub_lookup p i = sub_lookup (comps e src tgt hm hc) i).
  { intros i il. unfold comps. cbv zeta. fold s1. fold s2. fold h. replace (e - q) with (m + (e - q - m)) at 1 by lia. rewrite seq_app, fold_left_app. fold p. now rewrite look_old. }
  set (k := q + m) in *. destruct (lookup E k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E k ltac:(lia) lk)].
  assert (fp : forall i, i < q -> sub_lookup p i = v i) by (intros i il; rewrite ep, comps_src by (auto; lia); now apply fs).
  assert (sp : forall i, i <= k -> sub_lookup (compose (ids e) p) i = sub_lookup src i) by (intros i il; rewrite first_look, ep, comps_src by (auto; lia); reflexivity).
  assert (tp : forall i, i <= k -> sub_lookup (compose (tsub q e) p) i = sub_lookup tgt i).
  { intros i il. assert (lt : sub_len (@tsub K q e) = e) by (unfold tsub; rewrite extend_sub_len, ids_len; lia).
    rewrite <- (tsub_comps e qe src tgt hm hc fs ft i ltac:(lia)). rewrite !lookup_compose by lia. destruct (Nat.ltb_spec i q); [rewrite tsub_low by lia|rewrite tsub_look by lia]; cbn [subst_tm]; apply ep; lia. }
  assert (hp : forall i, q <= i < k -> subst_tm (hv q e i) p = h i).
  { intros i il. unfold hv. cbn [subst_tm]. rewrite ep by lia. now rewrite comps_h by lia. }
  unfold mor_ty. rewrite N.lookup_take, lk by lia.
  assert (star_ : {A = star} + {A <> star}) by (destruct A; [now left|right; discriminate..]). destruct star_ as [->|ns].
  - unfold h. rewrite lk. cbn [subst_ty subst_tm]. rewrite !ep, comps_src, comps_tgt by (auto; lia). apply dm; [lia|exact lk].
  - assert (hk : h k = hc k) by (unfold h; rewrite lk; now destruct A). rewrite hk.
    match goal with |- ok_tm G _ (subst_ty ?B p) => replace B with (comp_ty st cell same mm q (E_ e) k A (ids e) (tsub q e) (hv q e) (hv q e)) by (now destruct A) end.
    assert (iA := entry_in _ _ lk).
    rewrite (comp_ty_subst st cell same mm sound q k (E_ e) A (ids e) (tsub q e) (hv q e) (hv q e) (ctx_scope K T _ (wEj e)) ltac:(lia) iA ltac:(rewrite ids_len; lia)
      ltac:(unfold tsub; rewrite extend_sub_len, ids_len; lia) p (fun i => subst_tm (hv q e i) p) (fun i => subst_tm (hv q e i) p) fp (fun _ _ => eq_refl) (fun _ _ => eq_refl)).
    rewrite <- (Ty_same e k A src _ tgt _ hm _ hc _ ltac:(lia) ltac:(lia) lk (fun i l => eq_sym (sp i l)) (fun i l => eq_sym (tp i l))); [apply dc; [lia|exact lk|exact ns]|..].
    + intros i il s0. rewrite hp by exact il. unfold h. now rewrite s0.
    + intros i il s0. rewrite hp by exact il. unfold h. destruct (lookup E i) as [[| |]|]; congruence.
Qed.

(* 3. The rows (nat) and (nat-β) over the first j entries. What the induction has at j: the context of the generic morphism,
   and the identity morphism 1_σ *)
Record good j : Type := { g_ctx : ok_ctx (ncx st cell same mm q E j); g_id : mor (E_ j) j j (ids j) (ids j) (idm (ids j)) (idc (ids j)) }.
Definition ones j src : Sub K := comps j src src (idm src) (idc src).
Lemma one_at_in k : q <= k -> tm_in (S k) (one_at st cell same mm q E k) = true. Proof. intros l. apply one_at_scope; [exact sound|exact sE|exact l]. Qed.
Lemma idc_agree k s s' : q <= k -> (forall i, i <= k -> sub_lookup s i = sub_lookup s' i) -> idc s k = idc s' k.
Proof. intros l h. apply (proj2 (agree_in (S k) s s' ltac:(intros; apply h; lia))), one_at_in, l. Qed.
Lemma idc_subst k s r s' : q <= k -> k < sub_len s -> (forall i, i <= k -> sub_lookup (compose s r) i = sub_lookup s' i) -> subst_tm (idc s k) r = idc s' k.
Proof. intros l ls h. unfold idc at 1. rewrite tm_assoc by (apply (tm_more (S k)); [lia|now apply one_at_in]). now apply idc_agree. Qed.
Lemma idm_subst k s r s' : sub_lookup (compose s r) k = sub_lookup s' k -> k < sub_len s -> subst_tm (idm s k) r = idm s' k.
Proof. intros h ls. change (one (subst_tm (sub_lookup s k) r) = one (sub_lookup s' k)). rewrite <- h. now rewrite lookup_compose. Qed.
Lemma mor_ones G n e src tgt hm hc : ok_ctx G -> good e -> mor G n e src tgt hm hc -> mor G n e src src (idm src) (idc src).
Proof.
  intros wG [_ gi] [qe en nE ds dt fs ft dm dc]. pose proof (first_sub G n src e ds en nE) as dr.
  assert (ag : forall i, i < e -> sub_lookup (compose (ids e) (compose (ids e) src)) i = sub_lookup src i) by (intros i l; now rewrite !first_look).
  constructor; auto.
  - intros k l e0. apply one_ok. pose proof (at_entry G n src k star ds ltac:(lia) nE e0) as h. exact h.
  - intros k A l e0 ns. pose proof (m_hc _ _ _ _ _ _ _ gi k A l e0 ns) as h.
    pose proof (tm_subst K T _ _ _ dr (ctx_scope K T _ (wEj e)) _ _ h) as h'. rewrite (idc_subst k (ids e) _ src) in h' by (rewrite ?ids_len; try lia; intros; apply ag; lia).
    rewrite (comp_ty_subst st cell same mm sound q k E A (ids e) (ids e) _ _ sE ltac:(lia) (entry_in _ _ e0) ltac:(rewrite ids_len; lia) ltac:(rewrite ids_len; lia)
      (compose (ids e) src) (idm src) (idc src)) in h'.
    + rewrite (Ty_agree k A src (compose (ids e) (compose (ids e) src)) src (compose (ids e) (compose (ids e) src)) (idm src) (idm src) (idc src) (idc src)) by (auto; try lia; intros; symmetry; apply ag; lia). exact h'.
    + intros i il. rewrite first_look by lia. now apply fs.
    + intros i il. apply idm_subst; [apply ag; lia|rewrite ids_len; lia].
    + intros i il. apply idc_subst; [lia|rewrite ids_len; lia|intros; apply ag; lia].
Qed.
Lemma ones_through G n j src tgt hm hc : mor G n j src tgt hm hc -> compose (ones j (ids j)) (comps j src tgt hm hc) = ones j src.
Proof.
  intros [qe en nE ds dt fs ft dm dc]. unfold ones at 1. apply sub_ext; [unfold ones; rewrite compose_len, !comps_len; auto|]. unfold ones at 1. rewrite comps_len by auto.
  assert (fi : forall i, i < q -> sub_lookup (ids j) i = v i) by (intros; apply ids_lookup).
  assert (ag : forall i, i < j -> sub_lookup (compose (ids j) (comps j src tgt hm hc)) i = sub_lookup src i) by (intros i l; rewrite first_look by exact l; now apply comps_src).
  intros i l. rewrite lookup_compose by (rewrite comps_len by auto; exact l).
  destruct (Nat.ltb_spec i j) as [lj|lj]; [|destruct (Nat.ltb_spec i (j + (j - q))) as [lm|lm]].
  - unfold ones. rewrite !(comps_src j) by auto. rewrite ids_lookup. cbn [subst_tm]. now apply comps_src.
  - replace i with (j + (q + (i - j) - q)) by lia. unfold ones. rewrite !comps_tgt by (auto; lia). rewrite ids_lookup. cbn [subst_tm]. apply comps_src; auto; lia.
  - replace i with (j + (j - q) + (q + (i - (j + (j - q))) - q)) by lia. unfold ones. rewrite !comps_h by (auto; lia).
    destruct (lookup E _) as [[| |]|]; first [apply idm_subst; [apply ag; lia|rewrite ids_len; lia]|apply idc_subst; [lia|rewrite ids_len; lia|intros; apply ag; lia]].
Qed.
Lemma one_sub_ones j : q <= j <= len E -> one_sub st cell same mm q (E_ j) j = ones j (ids j).
Proof.
  intros l. assert (fi : forall i, i < q -> sub_lookup (ids j) i = v i) by (intros; apply ids_lookup).
  apply sub_ext; [unfold ones; rewrite comps_len, N.one_sub_len by (auto; lia); lia|]. unfold ones at 1. rewrite comps_len by lia. intros i il. unfold one_sub.
  set (s := fold_left _ (seq q (j - q)) (ids j)). assert (ls : sub_len s = j + (j - q)) by (unfold s; rewrite N.fold_sub_len, ids_len, length_seq; lia).
  destruct (Nat.ltb_spec i (j + (j - q))) as [lm|lm].
  - rewrite look_old by lia. unfold s. destruct (Nat.ltb_spec i j) as [lj|lj].
    + rewrite look_old by (rewrite ids_len; lia). unfold ones. now rewrite comps_src by (auto; lia).
    + unfold ones. replace i with (j + (q + (i - j) - q)) at 2 by lia. rewrite comps_tgt, ids_lookup by (auto; lia).
      replace i with (sub_len (@ids K j) + (i - j)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. reflexivity.
  - set (k := q + (i - (j + (j - q)))). replace i with (j + (j - q) + (k - q)) at 2 by (unfold k; lia). unfold ones. rewrite comps_h by (unfold k; lia).
    replace i with (sub_len s + (k - q)) by (unfold k; lia). rewrite look_new by (unfold k; lia). replace (q + (k - q)) with k by (unfold k; lia).
    rewrite <- (one_at_same st cell same mm sound q j E k sE) by (unfold k; lia). unfold idc. rewrite (proj1 (proj2 (subst_ids j))).
    destruct (lookup E k) as [[| |]|] eqn:e; try reflexivity. unfold one_at. cbn [one_f]. rewrite e. unfold idm. cbn [subst_tm]. now rewrite ids_lookup.
Qed.
Lemma place_same j s : q <= j <= len E -> j <= sub_len s -> (forall i, i < j -> sub_lookup s i = v i) -> place (E_ j) (Brep.take q (E_ j)) (ids q) s = s.
Proof.
  intros l ls h. unfold place. cbv zeta. rewrite ids_len, lenE, take_take, lenE by lia. replace (q + (j - q)) with j by lia. apply sub_ext.
  - rewrite N.fold_sub_len, ids_len, length_seq. lia.
  - intros i il. destruct (Nat.ltb_spec i j) as [ij|ij]; [rewrite look_old, ids_lookup by (rewrite ids_len; lia); now rewrite h|].
    replace i with (sub_len (@ids K j) + (i - j)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. rewrite extend_ids. replace (q + (j - q)) with j by lia.
    rewrite (proj1 (proj2 (subst_ids j))). f_equal. lia.
Qed.
Lemma take_grown (F P : Ctx K) r l : r <= len P -> F = fold_left extend l P -> Brep.take r F = Brep.take r P.
Proof. intros lr ->. revert P lr. induction l as [|A l IH]; intros P lr; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn [len]; lia). now apply take_snoc. Qed.
Lemma take_inst (P F : Ctx K) r s : r <= len P -> Brep.take r (instantiate P r s F) = Brep.take r P.
Proof.
  intros l. induction F as [|F IH A]; cbn [instantiate]; [reflexivity|]. destruct (Nat.leb (len (extend F A)) r); [reflexivity|]. rewrite take_snoc; [exact IH|]. rewrite instantiate_len. lia.
Qed.
Lemma take_ncx j : q <= j <= len E -> Brep.take q (ncx st cell same mm q E j) = Brep.take q E.
Proof.
  intros l. rewrite ncx_part. unfold part_ctx. set (P := instantiate _ _ _ _).
  assert (h : forall m, Brep.take q (fold_left (fun G i => extend G (mor_ty st cell same mm q (E_ j) j i)) (seq q m) P) = Brep.take q P).
  { induction m as [|m IH]; [reflexivity|]. rewrite seq_S, fold_left_app. cbn [fold_left]. rewrite take_snoc; [exact IH|]. rewrite N.fold_ctx_len. unfold P. rewrite base_len; lia. }
  rewrite h. unfold P. rewrite take_inst by (rewrite lenE; lia). apply take_take. lia.
Qed.
Section Rows.
Context (j : nat) (jE : q <= j <= len E) (C : Ty K).
Hypothesis cv : c_covariant st same mm q q q (E_ j) C = true.
Let ix : Data K := d_ctx (E_ j) [] (d_ty C d_nil).
Let M := ncx st cell same mm q E j.
Let L := ones j (ids j).
Lemma ones_len : sub_len L = len M. Proof. unfold L, M, ones. rewrite comps_len, N.ncx_len by lia. lia. Qed.
Lemma ones_low i : i < j -> sub_lookup L i = v i. Proof. intros l. unfold L, ones. rewrite comps_src by (auto; try lia; intros; apply ids_lookup). apply ids_lookup. Qed.
Lemma M_same : instantiate (E_ q) q (ids q) (ncx st cell same mm q (E_ j) j) = M.
Proof.
  replace (ncx st cell same mm q (E_ j) j) with M by (unfold M, ncx; rewrite take_take by lia; reflexivity).
  rewrite <- (take_ncx j) by lia. apply instantiate_self. unfold M. rewrite N.ncx_len; lia.
Qed.
Lemma L_place : place (E_ j) (E_ q) (ids q) L = L.
Proof. rewrite <- (take_take q j E) by lia. apply place_same; [exact jE|rewrite ones_len; unfold M; rewrite N.ncx_len; lia|exact ones_low]. Qed.
Lemma nat_row : term_rows K T (st (mk_st s_nat true q 0)) ix = Some (mk_row [is_ctx (E_ j)] (extend M (subst_ty C L)) C).
Proof.
  apply nat_rule; [now left|]. unfold st_rows. cbn [s_kind s_first s_q s_i framed]. rewrite !ids_len, !take_take, !lenE by lia.
  rewrite N.any_signature_take by (first [exact sg|exact sE|exact sound|lia]). rewrite cv. cbn [andb Nat.eqb].
  rewrite one_sub_ones by exact jE. fold L. now rewrite L_place, M_same.
Qed.
Lemma beta_row : term_rows K T (st (mk_st s_nat_beta true q 0)) ix =
  Some (mk_row [is_ctx (E_ j)] (extend (E_ j) (subst_ty C L)) (eqv (subst_ty C L) (former (st (mk_st s_nat true q 0)) ix (sub_extend L (v j))) (v j))).
Proof.
  apply nat_rule; [now right|]. unfold st_rows. cbn [s_kind s_first s_q s_i framed]. rewrite !ids_len, !take_take, !lenE by lia.
  rewrite N.any_signature_take by (first [exact sg|exact sE|exact sound|lia]). rewrite cv. cbn [andb Nat.eqb].
  rewrite one_sub_ones by exact jE. fold L. rewrite L_place. replace (q + (j - q)) with j by lia. rewrite <- (take_take q j E) at 1 by lia.
  rewrite instantiate_self by (rewrite lenE; lia). reflexivity.
Qed.
Hypothesis gj : good j. Hypothesis dC : ok_ty M C.
Lemma ones_point : ok_sub (E_ j) L M. Proof. exact (comps_typed _ _ _ _ _ _ _ (g_id _ gj)). Qed.
Lemma M_ctx : ok_ctx M. Proof. exact (g_ctx _ gj). Qed.
Lemma C1_ok : ok_ty (E_ j) (subst_ty C L). Proof. exact (ty_subst K T _ _ _ ones_point (ctx_scope K T _ M_ctx) _ dC). Qed.
Lemma M_grows : grows (E_ j) M. Proof. apply part_grows_E. Qed.
Lemma nat_given : ok_all K T (given (mk_row [is_ctx (E_ j)] (extend M (subst_ty C L)) C)).
Proof.
  assert (w : ok_ctx (extend M (subst_ty C L))) by (constructor; [exact M_ctx|exact (grown_ty T _ _ _ (wEj j) M_grows C1_ok)]).
  constructor; [constructor; [exact w|apply wk_ty; [exact M_ctx|exact dC]]|constructor; [constructor; apply wEj|constructor]].
Qed.
Lemma C_last s t : sub_len s = len M -> subst_ty C (sub_extend s t) = subst_ty C s.
Proof. intros l. apply (proj1 unused). rewrite l. exact (TS.ty_scope _ _ _ _ dC). Qed.
(* p⟨h⟩ : C, at any morphism h *)
Theorem nat_typed G n src tgt hm hc p : mor G n j src tgt hm hc -> ok_tm G p (subst_ty C (ones j src)) ->
  ok_tm G (former (st (mk_st s_nat true q 0)) ix (sub_extend (comps j src tgt hm hc) p)) (subst_ty C (comps j src tgt hm hc)).
Proof.
  intros m dp. pose proof (comps_typed _ _ _ _ _ _ _ m) as d. pose proof (sub_length _ _ _ _ d) as l. rewrite <- (C_last (comps j src tgt hm hc) p l).
  apply (ok_former K T G _ ix (mk_row [is_ctx (E_ j)] (extend M (subst_ty C L)) C)); [exact nat_row|exact nat_given|].
  constructor; [exact d|]. rewrite (proj1 assoc) by (rewrite ones_len; exact (TS.ty_scope _ _ _ _ dC)). unfold L. now rewrite (ones_through G n) by exact m.
Qed.
(* p⟨1_σ⟩ ≡ p *)
Theorem beta_typed G p : ok_sub G (ids j) (E_ j) -> ok_tm G p (subst_ty C L) ->
  ok_tm G (former (st (mk_st s_nat_beta true q 0)) ix (sub_extend (ids j) p)) (eqv (subst_ty C L) (former (st (mk_st s_nat true q 0)) ix (sub_extend L p)) p).
Proof.
  intros dG dp. set (C1 := subst_ty C L) in *. set (F := extend (E_ j) C1). pose proof C1_ok as d1. fold C1 in d1.
  assert (wF : ok_ctx F) by (constructor; [apply wEj|exact d1]). assert (up : ok_sub F (ids j) (E_ j)) by (rewrite <- (lenE j) at 1 by lia; apply wk_sub, wEj).
  assert (i1 : ty_in j C1 = true) by (rewrite <- (lenE j) by lia; exact (TS.ty_scope _ _ _ _ d1)).
  assert (iL : sub_in j L = true) by (rewrite <- (lenE j) by lia; exact (proj1 (TS.sub_scope _ _ _ _ _ ones_point))).
  assert (e : subst_ty (eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend L (v j))) (v j)) (sub_extend (ids j) p) = eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend L p)) p).
  { cbn [subst_ty subst_tm compose]. rewrite (proj1 unused) by (rewrite ids_len; exact i1). rewrite (proj2 (proj2 unused)) by (rewrite ids_len; exact iL).
    rewrite (proj1 (subst_ids j)), (proj2 (proj2 (subst_ids j))), !snoc_last by now rewrite ids_len. reflexivity. }
  rewrite <- e. apply (ok_former K T G _ ix (mk_row [is_ctx (E_ j)] F (eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend L (v j))) (v j)))); [exact beta_row| |].
  - constructor; [|constructor; [constructor; apply wEj|constructor]]. constructor; [exact wF|]. cbn [arity result].
    assert (last_ : ok_tm F (v j) C1) by (rewrite <- (lenE j) at 1 by lia; apply last_ok). apply eqv_ok; [exact wF| |exact last_].
    assert (dL : ok_sub F L M) by (apply (sub_grown (E_ j) F); [apply wEj|intros i A h; now apply lookup_wk|exact ones_point|exact M_ctx]).
    assert (h : ok_tm F (former (st (mk_st s_nat true q 0)) ix (sub_extend L (v j))) (subst_ty C (sub_extend L (v j)))); [|rewrite C_last in h by apply ones_len; exact h].
    apply (ok_former K T F _ ix (mk_row [is_ctx (E_ j)] (extend M C1) C)); [exact nat_row|exact nat_given|]. constructor; [exact dL|].
    replace (subst_ty C1 L) with C1; [exact last_|]. unfold C1 at 2. rewrite (proj1 assoc) by (rewrite ones_len; exact (TS.ty_scope _ _ _ _ dC)).
    unfold C1. f_equal. symmetry. unfold L. exact (ones_through (E_ j) j j (ids j) (ids j) (idm (ids j)) (idc (ids j)) (g_id _ gj)).
  - constructor; [exact dG|]. now rewrite (proj1 (subst_ids j)).
Qed.
End Rows.

(* 4. The action of a morphism: S(h) at a source, and S(h) ; c *)
Definition acts e A : Type := forall G n src tgt hm hc, ok_ctx G -> mor G n e src tgt hm hc ->
  ok_ty G (ctype_ src tgt hm hc A) * (forall c, ok_tm G c (subst_ty A tgt) -> ok_tm G (whisk_ src tgt hm hc A c) (ctype_ src tgt hm hc A)).
Lemma shat_typed G n e src tgt hm hc t p : ok_ctx G -> (forall j, q <= j <= e -> good j) -> mor G n e src tgt hm hc -> ok_tm (E_ e) t star -> classify st same mm q E t = Some p ->
  match shat st same mm q E src tgt hm hc t with Some h => ok_tm G h (arr star (subst_tm t src) (subst_tm t tgt)) | None => subst_tm t src = subst_tm t tgt end.
Proof.
  intros wG gd m dt c. pose proof m as m'. destruct m' as [qe en nE ds dg fs ft dm dc]. pose proof (TS.tm_scope _ _ _ _ _ dt) as it. rewrite lenE in it by lia.
  unfold shat. rewrite c. destruct p as [k| |].
  - destruct (N.classify_sort _ _ _ _ _ _ _ c) as [-> so]. pose proof (sort_in q e E k so it) as ke. cbn [subst_tm]. apply dm; [exact ke|].
    unfold sort_at in so. destruct (lookup E k) as [[| |]|]; rewrite ?andb_false_r in so; congruence.
  - pose proof (N.classify_const_uses _ _ _ _ _ _ c) as u. apply N.not_uses_in in u. apply (proj2 (agree_in q src tgt (fun i l => eq_trans (fs i l) (eq_sym (ft i l))))), u.
  - pose proof (top_in q e t it qe) as je. pose proof (open_top_ge q t) as qj. set (j := open_top q t) in *.
    assert (dj : ok_tm (E_ j) t star).
    { rewrite <- (take_take j e E je). apply low_tm; [exact dt|]. apply (proj1 (proj2 (vars_below (K := K)))). apply Forall_forall. intros k ik. now apply open_top_in. }
    assert (ij : tm_in j t = true) by (pose proof (TS.tm_scope _ _ _ _ _ dj) as h; now rewrite lenE in h by lia).
    assert (lt : sub_len (@tsub K q j) = j) by (unfold tsub; rewrite extend_sub_len, ids_len; lia).
    set (C := arr star t (subst_tm t (tsub q j))).
    assert (at1 : forall s r, (forall i, i < q -> sub_lookup s i = v i) -> (forall i, i < q -> sub_lookup r i = v i) -> forall a b, subst_ty C (comps j s r a b) = arr star (subst_tm t s) (subst_tm t r)).
    { intros s r f1 f2 a b. unfold C. cbn [subst_ty]. f_equal; [apply (proj2 (agree_in j _ _ (fun i l => comps_src j qj s r a b f1 i l))), ij|].
      rewrite tm_assoc by now rewrite lt. apply (proj2 (agree_in j _ _ (fun i l => tsub_comps j qj s r a b f1 f2 i l))), ij. }
    rewrite <- (at1 src tgt fs ft hm hc). unfold open_index. fold j. fold C. apply (nat_typed j ltac:(lia) C) with (n := n).
    + unfold C, j. apply N.open_covariant; [exact sound|exact c|lia].
    + apply gd. lia.
    + unfold C. constructor; [reflexivity|constructor| |].
      * change star with (subst_ty (@star K) (ids j)). rewrite <- (proj1 (proj2 (subst_ids j)) t). apply (tm_subst K T (E_ j)); [apply part_src; lia|apply ctx_scope with (T := T), wEj|exact dj].
      * change star with (subst_ty (@star K) (tsub q j)). apply (tm_subst K T (E_ j)); [apply part_tgt; lia|apply ctx_scope with (T := T), wEj|exact dj].
    + apply (mor_less _ _ e); [exact m|lia].
    + unfold ones. rewrite (at1 src src fs fs). apply one_ok. change star with (subst_ty (@star K) src). apply (at_tm G n src e); auto. constructor.
Qed.
Lemma tow_ends G (x y : Tm K) ds : ok_ty G (tow x y ds) -> (ok_tm G x star * ok_tm G y star)%type.
Proof.
  rewrite <- (rev_involutive ds). induction (rev ds) as [|[[d a] b] l IH]; cbn [rev]; intros h; [inversion h; auto|]. rewrite tow_snoc in h. apply IH. unfold rel in h. destruct d; now inversion h.
Qed.
Lemma tow_subst (ds : list (bool * Tm K * Tm K)) s : forall x y : Tm K, subst_ty (tow x y ds) s = tow (subst_tm x s) (subst_tm y s) (at_tgt s ds).
Proof.
  intros x y. induction ds as [|[[d a] b] ds IH] using rev_ind; [reflexivity|]. unfold at_tgt in *. rewrite map_app. cbn [map]. rewrite !tow_snoc, <- IH. now destruct d.
Qed.
Lemma wtower_none (x y : Tm K) rest : forall ds R, wtower cell x x None y ds rest R (fun c => c) = tow_ R rest.
Proof. induction rest as [|[[d a] b] rest IH]; intros ds R; [reflexivity|]. cbn [wtower tow_]. apply IH. Qed.
Lemma acts_at G Sa Sb hS Tb ds : ok_ctx G -> ok_tm G Sa star -> ok_ty G (tow Sb Tb ds) -> upright (dirs_of ds) = true ->
  match hS with Some h => ok_tm G h (arr star Sa Sb) | None => Sa = Sb end ->
  ok_ty G (wtower cell Sa Sb hS Tb [] ds (arr star Sa Tb) (pre Sa Sb hS Tb)) *
  (forall c, ok_tm G c (tow Sb Tb ds) -> ok_tm G (match hS with Some h => whiskN cell (dirs_of ds) Sa Sb h Tb (ends_of ds) c | None => c end) (wtower cell Sa Sb hS Tb [] ds (arr star Sa Tb) (pre Sa Sb hS Tb))).
Proof.
  intros wG dS dT up. destruct hS as [h|]; intros dh; [exact (whiskN_typed cell T rows name_refl sides Sa Sb h Tb G ds wG dS dh dT up)|]. subst Sb.
  change (pre Sa Sa None Tb) with (fun c : Tm K => c). rewrite wtower_none. split; [exact dT|auto].
Qed.
(* An entry whose source is one object: a carrier, an object over the parameters, or a former applied to entries *)
Definition direct A : Prop := match cshape_of A with Some (c_op Sr _) | Some (c_cells _ Sr _) => classify st same mm q E Sr <> None | _ => True end.
Theorem direct_acts e A : q <= e -> lookup E e = Some A -> direct A -> (forall j, q <= j <= e -> good j) -> acts e A.
Proof.
  intros qe le dr gd G n src tgt hm hc wG m. pose proof (entry_ty _ _ le) as dA. pose proof m as m'. destruct m' as [_ en nE ds dg fs ft dm dc].
  pose proof (at_ty G n tgt e A dg en nE dA) as dT. unfold direct in dr. unfold ctype, whisk. destruct (cshape_of A) as [[|Sr Tg|ls Sr Tg]|] eqn:sh.
  - assert (A = star) as -> by (destruct A as [|B u w|B u w]; [reflexivity|..]; rewrite N.cshape_gen in sh by discriminate; destruct (tower _) as [[[[|? ?] ?] ?]|]; try discriminate; destruct (upright _); discriminate).
    split; [constructor|auto].
  - assert (t : tower A = Some ([], Sr, Tg)).
    { destruct A as [|B u w|B u w]; [discriminate|..]; rewrite N.cshape_gen in sh by discriminate; destruct (tower _) as [[[[|? ?] ?] ?]|]; try discriminate;
        first [now injection sh as <- <-|destruct (upright _); discriminate]. }
    apply tower_tow in t. destruct (classify st same mm q E Sr) as [p|] eqn:c; [|contradiction].
    pose proof dA as dA'. rewrite t in dA'. apply tow_ends in dA' as [dS _]. pose proof (shat_typed G n e src tgt hm hc Sr p wG gd m dS c) as dh.
    pose proof (at_tm G n src e Sr star ds en nE ltac:(constructor) dS) as dS'. rewrite t, tow_subst in dT |- *.
    exact (acts_at G _ _ _ _ [] wG dS' dT eq_refl dh).
  - pose proof (cells_tower _ _ _ _ sh) as t. assert (up : upright (dirs_of ls) = true).
    { destruct A as [|B u w|B u w]; [discriminate|..]; rewrite N.cshape_gen in sh by discriminate; rewrite t in sh; destruct ls; try discriminate; destruct (upright _); [reflexivity|discriminate|reflexivity|discriminate]. }
    apply tower_tow in t. destruct (classify st same mm q E Sr) as [p|] eqn:c; [|contradiction].
    pose proof dA as dA'. rewrite t in dA'. apply tow_ends in dA' as [dS _]. pose proof (shat_typed G n e src tgt hm hc Sr p wG gd m dS c) as dh.
    pose proof (at_tm G n src e Sr star ds en nE ltac:(constructor) dS) as dS'. rewrite t, tow_subst in dT |- *.
    pose proof (acts_at G _ _ _ _ (at_tgt tgt ls) wG dS' dT ltac:(rewrite dirs_at_tgt; exact up) dh) as h. rewrite dirs_at_tgt in h. exact h.
  - exfalso. pose proof (N.entry_covariant_at _ _ _ _ _ _ _ sg qe le) as cv. unfold covariant_entry in cv. rewrite sh in cv. discriminate.
Qed.

(* 5. The type of the component at an entry e : A *)
Local Notation Ce e A := (ctype st cell same mm q (E_ e) (ids e) (tsub q e) (hv q e) (hv q e) A).
Lemma C_at G n e src tgt hm hc A : mor G n e src tgt hm hc -> lookup E e = Some A -> subst_ty (Ce e A) (comps e src tgt hm hc) = ctype_ src tgt hm hc A.
Proof.
  intros m le. pose proof (entry_in _ _ le) as iA. destruct m as [qe en nE ds dg fs ft dm dc]. set (s := comps e src tgt hm hc).
  rewrite (ctype_subst st cell same mm sound q e (E_ e) (ids e) (tsub q e) (hv q e) (hv q e) ltac:(rewrite ids_len; lia) ltac:(unfold tsub; rewrite extend_sub_len, ids_len; lia)
    s (fun k => subst_tm (hv q e k) s) (fun k => subst_tm (hv q e k) s)); [|intros i l; unfold s; rewrite comps_src by (auto; lia); now apply fs|reflexivity|reflexivity|exact qe|exact iA].
  symmetry. apply (ctype_same st cell same mm sound q e e E); auto; try lia.
  - intros i l. rewrite first_look by exact l. unfold s. now rewrite comps_src.
  - intros i l. unfold s. now rewrite tsub_comps.
  - intros k l e0. unfold s. rewrite hv_comps by (auto; lia). now rewrite e0.
  - intros k l ne. unfold s. rewrite hv_comps by (auto; lia). destruct (lookup E k) as [[| |]|]; congruence.
Qed.
Lemma guard e A : q <= e -> lookup E e = Some A -> A <> star -> c_covariant st same mm q q q (E_ e) (Ce e A) = true.
Proof. intros qe le ns. exact (proj2 (proj2 (proj2 (N.head_parts st cell same mm sound q E e A (conj sg (conj sE (conj qe (conj le ns)))))))). Qed.
Lemma C_ok e A : q <= e -> lookup E e = Some A -> good e -> acts e A -> ok_ty (ncx st cell same mm q E e) (Ce e A).
Proof.
  intros qe le g ac. pose proof (lookup_below _ _ _ le) as b. pose proof (fst (ac _ _ _ _ _ _ (g_ctx _ g) (generic e e ltac:(lia) ltac:(lia)))) as h.
  rewrite (ctype_same st cell same mm sound q e e E ltac:(lia) qe ltac:(lia) (ids e) (ids e) (tsub q e) (tsub q e) (hv q e) (hv q e) (hv q e) (hv q e)) in h by (auto; exact (entry_in _ _ le)). exact h.
Qed.
Theorem comp_typed G n e A src tgt hm hc : ok_ctx G -> lookup E e = Some A -> A <> star -> good e -> acts e A -> mor G n e src tgt hm hc -> e < n -> ok_ty G (Ty_ e A src tgt hm hc).
Proof.
  intros wG le ns g ac m en. pose proof (m_q _ _ _ _ _ _ _ m) as qe. pose proof (m_E _ _ _ _ _ _ _ m) as nE. pose proof (mor_ones _ _ _ _ _ _ _ wG g m) as m1.
  unfold comp_ty. cbv zeta. apply eqv_ok; [exact wG| |].
  - rewrite <- (C_at G n e src tgt hm hc A m le). apply (nat_typed e ltac:(lia) (Ce e A) (guard e A qe le ns) g (C_ok e A qe le g ac) G n src tgt hm hc _ m).
    unfold ones. rewrite (C_at G n e src src (idm src) (idc src) A m1 le). apply (snd (ac _ _ _ _ _ _ wG m1)). cbn [subst_tm]. exact (at_entry G n src e A (m_src _ _ _ _ _ _ _ m) en nE le).
  - apply (snd (ac _ _ _ _ _ _ wG m)). cbn [subst_tm]. exact (at_entry G n tgt e A (m_tgt _ _ _ _ _ _ _ m) en nE le).
Qed.

(* 6. The induction *)
Definition all_act : Type := forall e A, q <= e -> lookup E e = Some A -> A <> star -> (forall j, q <= j <= e -> good j) -> acts e A.
Lemma ctx_step j : all_act -> q <= j <= len E -> (forall i, q <= i < j -> good i) -> ok_ctx (ncx st cell same mm q E j).
Proof.
  intros aa jE gd. rewrite ncx_part. assert (h : forall m, m <= j - q -> ok_ctx (part_ctx j (q + m))); [|specialize (h (j - q) (le_n _)); now replace (q + (j - q)) with j in h by lia].
  induction m as [|m IH]; intros l; [unfold part_ctx; replace (q + 0 - q) with 0 by lia; exact (fst (base_ok j jE))|]. specialize (IH ltac:(lia)).
  pose proof (generic j (q + m) ltac:(lia) ltac:(lia)) as gm. set (N := part_ctx j (q + m)) in *.
  replace (part_ctx j (q + S m)) with (extend N (mor_ty st cell same mm q (E_ j) j (q + m)));
    [|unfold N, part_ctx; replace (q + S m - q) with (S m) by lia; replace (q + m - q) with m by lia; now rewrite seq_S, fold_left_app].
  constructor; [exact IH|]. set (k := q + m) in *. unfold mor_ty. rewrite N.lookup_take by lia.
  destruct (lookup E k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E k ltac:(lia) lk)]. assert (star_ : {A = star} + {A <> star}) by (destruct A; [now left|right; discriminate..]). destruct star_ as [->|ns].
  - pose proof (at_entry N j (ids j) k star (m_src _ _ _ _ _ _ _ gm) ltac:(lia) ltac:(lia) lk) as d1. pose proof (at_entry N j (tsub q j) k star (m_tgt _ _ _ _ _ _ _ gm) ltac:(lia) ltac:(lia) lk) as d2.
    rewrite ids_lookup in d1. rewrite tsub_look in d2 by lia. constructor; [reflexivity|constructor|exact d1|exact d2].
  - assert (h : ok_ty N (Ty_ k A (ids j) (tsub q j) (hv q j) (hv q j))) by (apply (comp_typed N j); auto; try lia; [apply gd; lia|apply aa; auto; try lia; intros; apply gd; lia]).
    rewrite (Ty_same j k A (ids j) (ids j) (tsub q j) (tsub q j) (hv q j) (hv q j) (hv q j) (hv q j)) in h by (auto; lia). now destruct A.
Qed.
Lemma ones_agree e s s' : (forall i, i < e -> sub_lookup s i = sub_lookup s' i) -> ones e s = ones e s'.
Proof.
  intros h. unfold ones, comps. cbv zeta.
  rewrite (fold_same (fun k => subst_tm (var k) s) (fun k => subst_tm (var k) s')) by (intros k i; apply in_seq in i; apply h; lia).
  rewrite (fold_same (fun k => subst_tm (var k) s) (fun k => subst_tm (var k) s')) by (intros k i; apply in_seq in i; apply h; lia).
  apply fold_same. intros k i. apply in_seq in i. assert (idm s k = idm s' k) as e1 by (unfold idm; cbn [subst_tm]; now rewrite h by lia). assert (idc s k = idc s' k) as e2 by (apply idc_agree; [lia|intros; apply h; lia]).
  now rewrite e1, e2.
Qed.
Lemma id_up e n : q <= e -> e <= n -> n <= len E -> good e -> mor (E_ n) n e (ids n) (ids n) (idm (ids n)) (idc (ids n)).
Proof.
  intros qe en nE g. constructor; auto; try (now apply more_entries); try (intros; apply ids_lookup).
  - intros k l e0. apply one_ok. exact (at_entry (E_ n) n (ids n) k star (more_entries n n (le_n _) nE) ltac:(lia) nE e0).
  - intros k A l e0 ns. pose proof (m_hc _ _ _ _ _ _ _ (g_id _ g) k A l e0 ns) as h.
    pose proof (tm_subst K T _ _ _ (more_entries e n en nE) (ctx_scope K T _ (wEj e)) _ _ h) as h'. rewrite (proj1 (proj2 (subst_ids e))), (proj1 (subst_ids e)) in h'.
    rewrite (idc_agree k (ids n) (ids e)) by (try lia; intros; now rewrite !ids_lookup).
    rewrite (Ty_agree k A (ids n) (ids e) (ids n) (ids e) (idm (ids n)) (idm (ids e)) (idc (ids n)) (idc (ids e))); auto; try lia; try (intros; now rewrite !ids_lookup).
    + intros i il _. unfold idm. cbn [subst_tm]. now rewrite !ids_lookup.
    + intros i il _. apply idc_agree; [lia|]. intros. now rewrite !ids_lookup.
Qed.
(* 1_σ at the entry e is a component from σ to σ *)
Lemma one_typed e A : q <= e -> lookup E e = Some A -> A <> star -> good e -> acts e A -> let i := ids (S e) in ok_tm (E_ (S e)) (idc i e) (Ty_ e A i i (idm i) (idc i)).
Proof.
  intros qe le ns g ac i. pose proof (lookup_below _ _ _ le) as b. pose proof (id_up e (S e) qe ltac:(lia) ltac:(lia) g) as m. fold i in m.
  set (w := whisk_ i i (idm i) (idc i) A (v e)).
  assert (o : ones e (ids e) = ones e i) by (apply ones_agree; intros; unfold i; now rewrite !ids_lookup).
  assert (dw : ok_tm (E_ (S e)) w (subst_ty (Ce e A) (ones e (ids e)))).
  { rewrite o. unfold ones. rewrite (C_at _ _ _ _ _ _ _ A m le). apply (snd (ac _ _ _ _ _ _ (wEj (S e)) m)).
    pose proof (at_entry (E_ (S e)) (S e) i e A (m_src _ _ _ _ _ _ _ m) ltac:(lia) ltac:(lia) le) as h. unfold i in h at 1. now rewrite ids_lookup in h. }
  pose proof (beta_typed e ltac:(lia) (Ce e A) (guard e A qe le ns) g (C_ok e A qe le g ac) (E_ (S e)) w (more_entries e (S e) ltac:(lia) ltac:(lia)) dw) as h.
  assert (e1 : idc i e = former (st (mk_st s_nat_beta true q 0)) (d_ctx (E_ e) [] (d_ty (Ce e A) d_nil)) (sub_extend (ids e) w)).
  { unfold idc, i. rewrite (proj1 (proj2 (subst_ids (S e)))). unfold one_at. cbn [one_f]. rewrite le.
    replace w with (whisk_ (ids e) (ids e) (fun m => one (v m)) (one_f st cell same mm e q E) A (v e)); [now destruct A|].
    unfold w. rewrite (whisk_same st cell same mm sound q (len E) e E ltac:(lia) qe ltac:(lia) (ids e) i (ids e) i (fun m => one (v m)) (idm i) (one_f st cell same mm e q E) (idc i));
      [now rewrite N.take_all by lia| | | | |exact (entry_in _ _ le)].
    - intros k l. unfold i. now rewrite !ids_lookup.
    - intros k l. unfold i. now rewrite !ids_lookup.
    - intros k l _. unfold idm, i. cbn [subst_tm]. now rewrite ids_lookup.
    - intros k l _. unfold idc, i. rewrite (proj1 (proj2 (subst_ids (S e)))). unfold one_at.
      rewrite (one_f_same st cell same mm sound q (len E) E sE e (S k) k) by lia. now rewrite N.take_all by lia. }
  rewrite e1. replace (Ty_ e A i i (idm i) (idc i)) with (eqv (subst_ty (Ce e A) (ones e (ids e))) (former (st (mk_st s_nat true q 0)) (d_ctx (E_ e) [] (d_ty (Ce e A) d_nil)) (sub_extend (ones e (ids e)) w)) w); [exact h|].
  rewrite o. unfold ones at 1. rewrite (C_at _ _ _ _ _ _ _ A m le). unfold comp_ty. cbv zeta. replace (subst_tm (v e) i) with (v e) by (unfold i; cbn [subst_tm]; now rewrite ids_lookup). reflexivity.
Qed.
Theorem good_all : all_act -> forall j, q <= j <= len E -> good j.
Proof.
  intros aa. assert (h : forall n j, j < n -> q <= j <= len E -> good j); [|intros j l; apply (h (S j) j (le_n _) l)].
  induction n as [|n IH]; intros j jn jE; [lia|]. assert (gd : forall i, q <= i < j -> good i) by (intros; apply IH; lia).
  constructor; [now apply ctx_step|]. destruct (Nat.eq_dec j q) as [->|ne].
  - constructor; first [lia|apply more_entries; lia|intros; apply ids_lookup|intros; exfalso; lia].
  - destruct j as [|e]; [lia|]. pose proof (id_up e (S e) ltac:(lia) ltac:(lia) ltac:(lia) (gd e ltac:(lia))) as [m0 m1 m2 m3 m4 m5 m6 m7 m8]. constructor; auto; try lia.
    + intros k l e0. destruct (Nat.eq_dec k e) as [->|nk]; [|apply m7; [lia|exact e0]]. apply one_ok. exact (at_entry (E_ (S e)) (S e) (ids (S e)) e star m3 ltac:(lia) ltac:(lia) e0).
    + intros k A l e0 ns. destruct (Nat.eq_dec k e) as [->|nk]; [|apply m8; [lia|exact e0|exact ns]]. assert (ge : forall i, q <= i <= e -> good i) by (intros; apply gd; lia).
      assert (qe : q <= e) by lia. exact (one_typed e A qe e0 ns (ge e (conj qe (le_n _))) (aa e A qe e0 ns ge)).
Qed.
(* The two facts for (nat): the context of the generic morphism, and (σ, 1_σ) is a point of it *)
Theorem nat_facts : all_act -> q <= len E ->
  ok_ctx (ncx st cell same mm q E (len E)) * ok_sub E (one_sub st cell same mm q E (len E)) (ncx st cell same mm q E (len E)).
Proof.
  intros aa l. pose proof (good_all aa (len E) ltac:(lia)) as g. split; [exact (g_ctx _ g)|].
  pose proof (comps_typed _ _ _ _ _ _ _ (g_id _ g)) as h. pose proof (one_sub_ones (len E) ltac:(lia)) as o. rewrite N.take_all in h, o by lia. now rewrite o.
Qed.
Definition all_direct : Prop := forall e A, q <= e -> lookup E e = Some A -> direct A.
Theorem direct_all : all_direct -> all_act. Proof. intros d e A qe le _ gd. apply direct_acts; auto. now apply (d e). Qed.
End Signature.
End Typed.
Print Assumptions nat_facts. Print Assumptions direct_all.
