(* wip *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractInduction Core.Variables Core.Brep Core.StructureNames Core.Structures Core.RuleDecidable.
From CaTTExp Require Core.Multimap.
Import ListNotations.

(* All contexts of an index: their length together, and their highest dimension *)
Fixpoint spread {K} (d : Data K) : nat := match d with d_ctx G _ d => len G + spread d | d_ty _ d | d_tm _ d | d_sub _ d => spread d | d_nil => 0 end.
Fixpoint tallest {K} (d : Data K) : nat := match d with d_ctx G _ d => Nat.max (dims G) (tallest d) | d_ty _ d | d_tm _ d | d_sub _ d => tallest d | d_nil => 0 end.
Definition st_bonus (b : st_name) : nat := match s_kind b with s_nat_beta => 1 | _ => 0 end.
Definition st_position (b : st_name) (n : nat) : nat := match s_kind b with
  | s_form => 0 | s_gen => 1 + s_i b | s_lift => 2 + 2 * n | s_lift_cell => 3 + 2 * n + s_i b | s_unit => 4 + 4 * n | _ => 5 + 4 * n end.
Definition st_weight {K} (cap : nat) (b : st_name) (ix : Data K) (first whole : nat) : nat := match s_kind b with
  | s_nat | s_nat_beta => match ix with d_ctx E _ _ => cap + first + 3 * (len E + dims E + 1) | _ => 0 end
  | _ => 2 * cap + whole + 9 * (spread ix + tallest ix + 2) + st_position b (spread ix) end.

Section Heights.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Context (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis plain_low : bonus (cell plain_name) = 0.
Hypothesis via_flat : bonus (cell (via_name false)) = 0.
Hypothesis light : forall c ix a b, weight (cell c) ix a b = 0.
Hypothesis flat : forall n, bonus (mm (Multimap.mm_list n)) = 0.
Hypothesis nearly_flat : forall a b c, bonus (mm (Multimap.mm_psub a b c)) <= 1.
Hypothesis light_mm : forall m ix a b, weight (mm m) ix a b = 0.
Hypothesis st_bon : forall b, bonus (st b) = st_bonus b.
Hypothesis st_wei : forall b ix x y, weight (st b) ix x y = st_weight cap b ix x y.
Local Abbreviation tm := (h_tm bonus cap weight). Local Abbreviation ty := (h_ty bonus cap weight).
Local Abbreviation cx_ := (h_ctx bonus cap weight). Local Abbreviation su := (h_sub bonus cap weight).
Local Abbreviation da := (h_data bonus cap weight).
Local Abbreviation rk := (rank bonus cap weight).
Local Notation below n := (Forall (fun t => tm t <= n)).

Lemma former_h k ix s : tm (former k ix s) = Nat.max (rk k ix) (su s). Proof. reflexivity. Qed.
Lemma coh_h D A s : tm (coh D A s) = Nat.max (cx_ D) (Nat.max (ty A) (su s)). Proof. reflexivity. Qed.
Lemma var_h i : tm (var i) = 0. Proof. reflexivity. Qed.
Lemma arr_h A t u g : ty (arrg A t u g) = Nat.max (ty A) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma eqv_h A t u : ty (eqv A t u) = Nat.max (ty A) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma star_h : ty star = 0. Proof. reflexivity. Qed.
Lemma empty_h : cx_ empty = 0. Proof. reflexivity. Qed.
Lemma ext_h G A : cx_ (extend G A) = Nat.max (cx_ G) (ty A). Proof. reflexivity. Qed.
Lemma subx_h s t : su (sub_extend s t) = Nat.max (su s) (tm t). Proof. reflexivity. Qed.
Lemma sub0_h : su sub_empty = 0. Proof. reflexivity. Qed.
Lemma d_ctx_h G l d : da (d_ctx G l d) = Nat.max (cx_ G) (da d). Proof. reflexivity. Qed.
Lemma d_ty_h A d : da (d_ty A d) = Nat.max (ty A) (da d). Proof. reflexivity. Qed.
Lemma d_sub_h s d : da (d_sub s d) = Nat.max (su s) (da d). Proof. reflexivity. Qed.
Lemma d_tm_h t d : da (d_tm t d) = Nat.max (tm t) (da d). Proof. reflexivity. Qed.
Lemma d_nil_h : da d_nil = 0. Proof. reflexivity. Qed.
Lemma ids_h n : su (ids n) = 0. Proof. apply h_ids. Qed.
Lemma rel_h d B a b : ty (rel d B a b) = Nat.max (ty B) (Nat.max (tm a) (tm b)). Proof. now destruct d. Qed.
Hint Rewrite former_h coh_h var_h arr_h eqv_h star_h empty_h ext_h subx_h sub0_h d_ctx_h d_ty_h d_sub_h d_tm_h d_nil_h ids_h rel_h : hts.
Ltac hts := autorewrite with hts in *.

(* Lists of terms, folds *)
Lemma sub_fold n ts : forall s, su s <= n -> below n ts -> su (fold_left sub_extend ts s) <= n.
Proof. induction ts as [|t ts IH]; intros s l a; [exact l|]. inversion a; subst. apply IH; [|assumption]. hts. lia. Qed.
Lemma sb_low n ts : below n ts -> su (sb ts) <= n.
Proof. intros a. apply sub_fold; [apply Nat.le_0_l|exact a]. Qed.
Lemma sub_steps {X} n (f : X -> Tm K) xs : forall s, su s <= n -> (forall x, In x xs -> tm (f x) <= n) -> su (fold_left (fun s x => sub_extend s (f x)) xs s) <= n.
Proof. induction xs as [|x xs IH]; intros s l a; [exact l|]. cbn [fold_left]. apply IH; [|intros; apply a; now right]. hts. specialize (a x (or_introl eq_refl)). lia. Qed.
Lemma ctx_steps {X} n (f : X -> Ty K) xs : forall G, cx_ G <= n -> (forall x, In x xs -> ty (f x) <= n) -> cx_ (fold_left (fun G x => extend G (f x)) xs G) <= n.
Proof. induction xs as [|x xs IH]; intros s l a; [exact l|]. cbn [fold_left]. apply IH; [|intros; apply a; now right]. hts. specialize (a x (or_introl eq_refl)). lia. Qed.
Lemma dims_steps {X} n (f : X -> Ty K) xs : forall G, dims G <= n -> (forall x, In x xs -> dim (f x) <= n) -> dims (fold_left (fun G x => extend G (f x)) xs G) <= n.
Proof. induction xs as [|x xs IH]; intros s l a; [exact l|]. cbn [fold_left]. apply IH; [|intros; apply a; now right]. cbn [dims]. specialize (a x (or_introl eq_refl)). lia. Qed.
Lemma cx_low n As : Forall (fun A => ty A <= n) As -> cx_ (cx As) <= n.
Proof. intros a. unfold cx. apply (ctx_steps n (fun A => A)); [apply Nat.le_0_l|]. now apply Forall_forall. Qed.
Lemma cx_dims n (As : list (Ty K)) : Forall (fun A => dim A <= n) As -> dims (cx As) <= n.
Proof. intros a. unfold cx. apply (dims_steps n (fun A => A)); [apply Nat.le_0_l|]. now apply Forall_forall. Qed.
Lemma cx_lowgaps (As : list (Ty K)) : Forall (fun A => low_gaps A = true) As -> low_ctx (cx As) = true.
Proof.
  unfold cx. enough (e : forall G, low_ctx G = true -> Forall (fun A => low_gaps A = true) As -> low_ctx (fold_left extend As G) = true) by (now apply e).
  induction As as [|A As IH]; intros G l a; [exact l|]. inversion a; subst. apply IH; [|assumption]. cbn [low_ctx]. now rewrite l.
Qed.
Lemma low_calm_ctx D : low_ctx D = true -> calm_ctx bonus cap weight D.
Proof. intros l x A e. apply low_calm. exact (low_lookup D x A l e). Qed.
Lemma below_vars n l : below n (map (@var K) l).
Proof. apply Forall_map, Forall_forall. intros. apply Nat.le_0_l. Qed.
Lemma below_app n a b : below n a -> below n b -> below n (a ++ b). Proof. intros. now apply Forall_app. Qed.
Lemma below_nth n ts i : below n ts -> tm (nth i ts (var 0)) <= n.
Proof. intros a. destruct (nth_in_or_default i ts (var 0)) as [h | ->]; [|apply Nat.le_0_l]. rewrite Forall_forall in a. exact (a _ h). Qed.
Lemma below_firstn n i ts : below n ts -> below n (firstn i ts).
Proof. intros a. rewrite <- (firstn_skipn i ts) in a. now apply Forall_app in a. Qed.
Lemma below_skipn n i ts : below n ts -> below n (skipn i ts).
Proof. intros a. rewrite <- (firstn_skipn i ts) in a. now apply Forall_app in a. Qed.

(* Substitution, by the values at the variables that occur *)
Lemma subst_in e s n : (forall k, k < e -> tm (sub_lookup s k) <= n) ->
  (forall A, ty_in e A = true -> ty A <= n -> ty (subst_ty A s) <= n) /\ (forall t, tm_in e t = true -> tm t <= n -> tm (subst_tm t s) <= n) /\
  (forall r, sub_in e r = true -> su r <= n -> su (compose r s) <= n).
Proof.
  intros at_. apply syntax_ind; intros; cbn [ty_in tm_in sub_in subst_ty subst_tm compose] in *; rewrite ?andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; hts; try lia.
  all: try (apply at_; now apply Nat.ltb_lt).
  all: repeat match goal with H : ?c = true -> _, h : ?c = true |- _ => specialize (H h) end; lia.
Qed.
Lemma lookup_h s n : su s <= n -> forall k, tm (sub_lookup s k) <= n.
Proof. intros l k. pose proof (h_lookup bonus cap weight s k). lia. Qed.
Lemma subst_ty_low A s n : ty A <= n -> su s <= n -> ty (subst_ty A s) <= n.
Proof. intros a b. pose proof (proj1 (h_subst bonus cap weight) A s). lia. Qed.
Lemma subst_tm_low t s n : tm t <= n -> su s <= n -> tm (subst_tm t s) <= n.
Proof. intros a b. pose proof (proj1 (proj2 (h_subst bonus cap weight)) t s). lia. Qed.

(* Contexts *)
Lemma take_h n E : cx_ (Brep.take n E) <= cx_ E.
Proof. induction E as [|E IH A]; [apply le_n|]. cbn [Brep.take]. destruct (Nat.leb _ _); [apply le_n|]. hts. lia. Qed.
Lemma take_dims n (E : Ctx K) : dims (Brep.take n E) <= dims E.
Proof. induction E as [|E IH A]; [apply le_n|]. cbn [Brep.take]. destruct (Nat.leb _ _); [apply le_n|]. cbn [dims]. lia. Qed.
Lemma take_len_le n (E : Ctx K) : len (Brep.take n E) <= n.
Proof. induction E as [|E IH A]; [apply Nat.le_0_l|]. cbn [Brep.take]. destruct (Nat.leb_spec (len (extend E A)) n); [assumption|exact IH]. Qed.
Lemma lookup_h_ty (E : Ctx K) i A : lookup E i = Some A -> ty A <= cx_ E /\ dim A <= dims E.
Proof.
  induction E as [|E IH B]; cbn [lookup dims]; [discriminate|]. hts. destruct (Nat.eqb i (len E)); [intros [= <-]; lia|]. intros e. specialize (IH e). lia.
Qed.
Lemma extend_sub_h s n m : su (extend_sub s n m) = su s.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [extend_sub]. hts. lia. Qed.
Lemma instantiate_low P q v E n : cx_ P <= n -> su v <= n -> cx_ E <= n -> cx_ (instantiate P q v E) <= n.
Proof.
  intros p s. induction E as [|E IH A]; intros l; [exact p|]. cbn [instantiate]. destruct (Nat.leb _ _); [exact p|]. hts.
  apply Nat.max_lub; [apply IH; lia|]. apply subst_ty_low; [lia|]. now rewrite extend_sub_h.
Qed.

(* Induction on ≡ *)
Lemma ind_low P B a A s n : calm_ctx bonus cap weight P -> calm bonus cap weight B -> calm bonus cap weight A ->
  cx_ P <= n -> ty B <= n -> tm a <= n -> ty A <= n -> cap + dims P <= n -> cap + S (dim B) <= n -> cap + dim A <= n ->
  tm (ind cell P B a A false s) <= Nat.max (S (S n)) (su s).
Proof.
  intros cP cB cA l1 l2 l3 l4 d1 d2 d3. unfold ind, via.
  assert (r : tm (refl_ cell B a) <= n) by (pose proof (refl_height cell bonus cap weight plain_low light B a cB); lia).
  assert (st_ : su (start cell P B a) <= n) by (unfold start; hts; lia).
  assert (b1 : ty (subst_ty A (start cell P B a)) <= n) by (now apply subst_ty_low).
  set (D := ind_ctx cell P B a A).
  assert (cD : calm_ctx bonus cap weight D).
  { unfold D, ind_ctx, motive_ctx. repeat apply calm_extend; auto. now apply calm_subst. }
  assert (hD : cx_ D <= n) by (unfold D, ind_ctx, motive_ctx; hts; lia).
  assert (sD : cap + dims D <= n) by (unfold D, ind_ctx, motive_ctx; cbn [dims dim]; rewrite dim_subst; lia).
  destruct (contraction cell _ D) as [[[G k] l]|] eqn:c; [|hts; lia].
  destruct (h_contraction cell bonus cap weight plain_low light _ D G k l n cD hD sD c) as (g1 & g2 & g3).
  destruct (h_shape bonus cap weight A cA) as (s1 & s2 & s3 & s4 & s5 & s6 & s7).
  assert (p : tm (coh_ cell (ContractInduction.disk A) (generic A) (ids (len (ContractInduction.disk A)))) <= S n).
  { unfold coh_. eapply Nat.le_trans; [apply (h_coherence cell bonus cap weight plain_low light _ _ _ _ n)|]; unfold ContractInduction.disk; [now apply calm_extend|..]; try (hts; cbn [dims]; lia).
    intros B' u' q' x1 x2 x3. pose proof (refl_height cell bonus cap weight plain_low light B' u' q'). cbn [dims] in x1. lia. }
  assert (bb : su (boundary (base_ty cell P B a A)) <= n).
  { destruct (h_shape bonus cap weight (base_ty cell P B a A) ltac:(now apply calm_subst)) as (_ & _ & z & _). unfold base_ty in *. lia. }
  rewrite former_h. unfold rank. rewrite via_flat, light. unfold via_ix. cbn [size].
  apply Nat.max_lub; [|lia].
  assert (di : cx_ (ContractInduction.disk A) <= n) by (unfold ContractInduction.disk; hts; lia). hts. lia.
Qed.

(* Whiskering *)
Lemma comp_low a b f c g n : tm a <= n -> tm b <= n -> tm f <= n -> tm c <= n -> tm g <= n -> tm (comp a b f c g) <= n.
Proof. intros. unfold comp, composition. rewrite coh_h, !subx_h, sub0_h. change (cx_ (composition_context 0)) with 0. change (ty (arr (disk_ty 0) (var (0 + 0)) (var (3 + (0 + 0))))) with 0. lia. Qed.
Lemma one_h a : tm (one a) = tm a.
Proof. change (tm (one a)) with (Nat.max (cx_ (extend empty star)) (Nat.max (ty (arr star (var 0) (var 0))) (su (sub_extend sub_empty a)))). hts. lia. Qed.
Definition tame n (A : Ty K) : Prop := ty A <= n /\ low_gaps A = true.
Lemma tame_calm n A : tame n A -> calm bonus cap weight A. Proof. intros [_ l]. now apply low_calm. Qed.
Lemma tame_cx n (As : list (Ty K)) : Forall (tame n) As -> cx_ (cx As) <= n /\ calm_ctx bonus cap weight (cx As).
Proof.
  intros a. split; [apply cx_low; revert a; apply Forall_impl; now intros ? []|]. apply low_calm_ctx, cx_lowgaps. revert a. apply Forall_impl. now intros ? [].
Qed.
Lemma tame_more n m A : n <= m -> tame n A -> tame m A. Proof. intros l [a b]. split; [lia|exact b]. Qed.
Lemma ind_step P B a R (W : Tm K -> Tm K) v t n : calm_ctx bonus cap weight P -> cx_ P <= n -> tame n B -> tame n R -> tm (W a) <= n -> tm (W v) <= n -> tm a <= n -> tm v <= n ->
  cap + dims P <= n -> cap + S (dim B) <= n -> cap + S (dim R) <= n ->
  tm (ind cell P B a (eqv R (W a) (W v)) false (sub_extend (sub_extend (sub_extend (ids (len P)) v) t) (refl_ cell R (W a)))) <= Nat.max (S (S n)) (tm t).
Proof.
  intros cP l1 tB tR l2 l3 l4 l5 d1 d2 d3. destruct tB as [hB cB], tR as [hR cR].
  assert (r : tm (refl_ cell R (W a)) <= n) by (pose proof (refl_height cell bonus cap weight plain_low light R (W a) ltac:(now apply low_calm)); lia).
  eapply Nat.le_trans; [apply (ind_low _ _ _ _ _ n)|]; first [assumption|apply low_calm; assumption|hts; lia|cbn [dim]; lia].
Qed.
Lemma etys_tame m B0 b k : tame b B0 -> tame b (etys m B0 k) /\ dim (etys m B0 k) = k + dim B0.
Proof.
  intros t. induction k as [|k [IH d]]; [now split|]. cbn [etys]. split; [split; [destruct IH; hts; lia|exact (proj2 IH)]|cbn [dim]; lia].
Qed.
Lemma in_pairs {X} (P : X -> Prop) (f : nat -> X) k : (forall j, j < k -> P (f j)) -> Forall P (flat_map (fun j => [f j; f j]) (seq 0 k)).
Proof. intros h. apply Forall_flat_map, Forall_forall. intros j i. apply in_seq in i. repeat constructor; apply h; lia. Qed.
Lemma pairs_len {X} (f : nat -> X) m : forall a, length (flat_map (fun j => [f j; f j]) (seq a m)) = 2 * m.
Proof. induction m as [|m IH]; intros a; [reflexivity|]. cbn [seq flat_map app length]. rewrite IH. lia. Qed.
Lemma cx_len (l : list (Ty K)) : len (cx l) = length l.
Proof.
  unfold cx. enough (e : forall (G : Ctx K), len (fold_left extend l G) = len G + length l) by (now rewrite e).
  induction l as [|A l IH]; intros G; cbn [fold_left length]; [lia|]. rewrite IH. cbn [len]. lia.
Qed.
Lemma elvl_low pre B0 R0 W0 b : cap + 3 <= b -> Forall (fun A => tame b A /\ dim A <= 1) pre -> tame b B0 -> dim B0 = 1 -> tame b R0 -> dim R0 = 1 ->
  (forall t, tm (W0 t) <= Nat.max b (tm t)) -> forall k, let '(R, W) := elvl cell pre B0 R0 W0 k in
  tame (b + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (b + 2 * k) (tm t)).
Proof.
  intros big hp hB dB hR dR hW. induction k as [|k IH]; cbn [elvl]; [rewrite Nat.add_0_r; auto|].
  destruct (elvl cell pre B0 R0 W0 k) as [R W]. destruct IH as (tR & eR & wW).
  pose proof (wW (var (length pre + 2 * k))) as wu. pose proof (wW (var (S (length pre + 2 * k)))) as wv. rewrite var_h in wu, wv.
  destruct (etys_tame (length pre) B0 b k hB) as [tE dE].
  assert (all : Forall (fun A => tame b A /\ dim A <= S k) (pre ++ flat_map (fun j => [etys (length pre) B0 j; etys (length pre) B0 j]) (seq 0 k) ++ [etys (length pre) B0 k])).
  { apply Forall_app. split; [revert hp; apply Forall_impl; intros A []; split; [assumption|lia]|]. apply Forall_app. split.
    - apply in_pairs. intros j l. destruct (etys_tame (length pre) B0 b j hB) as [a e]. split; [exact a|lia].
    - constructor; [split; [exact tE|lia]|constructor]. }
  split; [split; [destruct tR; hts; lia|exact (proj2 tR)]|]. split; [cbn [dim]; lia|]. intros t.
  destruct (tame_cx b (pre ++ flat_map (fun j => [etys (length pre) B0 j; etys (length pre) B0 j]) (seq 0 k) ++ [etys (length pre) B0 k])) as [hc cc]; [revert all; apply Forall_impl; now intros ? []|].
  assert (dc : dims (ectx pre B0 k) <= S k) by (unfold ectx; apply cx_dims; revert all; apply Forall_impl; now intros ? []). fold (ectx pre B0 k) in hc, cc.
  assert (ln : S (length pre + 2 * k) = len (ectx pre B0 k)).
  { unfold ectx. rewrite cx_len, !length_app, pairs_len. cbn [length]. lia. }
  rewrite ln at 2. eapply Nat.le_trans; [apply (ind_step _ _ _ _ _ _ _ (b + 2 * k))|]; try assumption; try lia; try (apply Nat.le_0_l); eauto using tame_more with arith.
Qed.
Lemma wtys_tame dirs k : tame 0 (wtys (K := K) dirs k) /\ dim (wtys (K := K) dirs k) = S k.
Proof.
  induction k as [|k [[a b] d]]; [split; [split; [apply le_n|reflexivity]|reflexivity]|]. cbn [wtys]. unfold tame. rewrite rel_h. split; [split; [hts; lia|]|]; destruct (nth k dirs true); cbn [rel low_gaps dim]; auto; now rewrite b.
Qed.
Lemma wtys_firstn (dirs : list bool) m k : k <= m -> wtys (K := K) (firstn m dirs) k = wtys dirs k.
Proof.
  induction k as [|k IH]; intros l; [reflexivity|]. cbn [wtys]. rewrite IH by lia. f_equal. rewrite nth_firstn. destruct (Nat.ltb_spec k m); [reflexivity|lia].
Qed.
Lemma wctx_tame dirs : cx_ (wctx dirs) = 0 /\ calm_ctx bonus cap weight (wctx dirs) /\ dims (wctx (K := K) dirs) <= S (length dirs) /\ len (wctx (K := K) dirs) = 5 + 2 * length dirs.
Proof.
  unfold wctx. set (L := _ ++ _). assert (all : Forall (fun A => tame 0 A /\ dim A <= S (length dirs)) L).
  { unfold L. apply Forall_app. split; [repeat (apply Forall_cons; [split; [split; [exact (le_n 0)|reflexivity]|cbn [obs2 dim]; lia]|]); apply Forall_nil|]. apply Forall_app. split.
    - apply in_pairs. intros j l. destruct (wtys_tame dirs j) as [a e]. split; [exact a|lia].
    - destruct (wtys_tame dirs (length dirs)) as [a e]. constructor; [split; [exact a|lia]|constructor]. }
  destruct (tame_cx 0 L) as [a b]; [revert all; apply Forall_impl; now intros ? []|]. split; [lia|]. split; [exact b|]. split; [apply cx_dims; revert all; apply Forall_impl; now intros ? []|].
  rewrite cx_len. unfold L. rewrite !length_app, pairs_len. cbn [length]. lia.
Qed.
Lemma wlvl_low dirs k : k <= length dirs -> let '(R, W) := wlvl cell dirs k in
  tame (cap + 3 + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (cap + 3 + 2 * k) (tm t)).
Proof.
  induction k as [|k IH]; intros l; cbn [wlvl].
  - split; [split; [apply Nat.le_0_l|reflexivity]|]. split; [reflexivity|]. intros t. apply comp_low; hts; lia.
  - specialize (IH ltac:(lia)). destruct (wlvl cell dirs k) as [R W]. destruct IH as (tR & eR & wW).
    pose proof (wW (var (4 + 2 * k))) as wu. pose proof (wW (var (5 + 2 * k))) as wv. rewrite var_h in wu, wv. pose proof tR as [hR gR].
    destruct (nth k dirs true).
    + split; [split; [hts; lia|exact gR]|]. split; [cbn [dim]; lia|]. intros t. rewrite coh_h, arr_h, (proj1 (wctx_tame _)). apply Nat.max_lub; [lia|]. apply Nat.max_lub; [lia|].
      apply sb_low, below_app; [repeat constructor; hts; lia|]. apply below_app; [apply below_vars|]. repeat constructor. lia.
    + split; [split; [hts; lia|exact gR]|]. split; [cbn [dim]; lia|]. intros t.
      destruct (wctx_tame (firstn k dirs)) as (c1 & c2 & c3 & c4). rewrite length_firstn, Nat.min_l in c3, c4 by lia. destruct (wtys_tame dirs k) as [tT dT].
      rewrite <- c4 at 2. eapply Nat.le_trans; [apply (ind_step _ _ _ _ _ _ _ (cap + 3 + 2 * k))|]; try assumption; try lia; try (apply Nat.le_0_l).
      apply (tame_more 0); [lia|exact tT].
Qed.
Lemma pairs_low n (uvs : list (Tm K * Tm K)) : Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> below n (flat_map (fun '(u, v) => [u; v]) uvs).
Proof. intros a. apply Forall_flat_map. revert a. apply Forall_impl. intros [u v] []. repeat constructor; assumption. Qed.
Lemma whiskN_low dirs w x h y uvs c n : cap + 3 + 2 * length dirs <= n -> tm w <= n -> tm x <= n -> tm h <= n -> tm y <= n -> Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> tm c <= n ->
  tm (whiskN cell dirs w x h y uvs c) <= n.
Proof.
  intros big. intros. unfold whiskN. pose proof (wlvl_low dirs (length dirs) (le_n _)) as l. destruct (wlvl cell dirs (length dirs)) as [R W]. destruct l as (_ & _ & l). cbn [snd].
  apply subst_tm_low; [specialize (l (var (4 + 2 * length dirs))); rewrite var_h in l; lia|]. apply sb_low, below_app; [repeat constructor; assumption|]. apply below_app; [now apply pairs_low|now repeat constructor].
Qed.
End Heights.
