(* The rows of first and last structures fall in the rank of Core/RuleDecidable.v.

   A row at a signature E writes terms that hold these heads again: (nat) and (nat-β) at
   the shorter prefixes of E, with types C that the row computes ([nat_head], [one_f]), and
   whiskerings of a cell of dimension d, which nest d inductions on ≡ ([wlvl], [elvl]). So
   their rank counts the highest rank in E, the length of E and its dimension
   ([st_weight]). With data at the carriers, the rows read a longer
   signature that they compute from the index; its height is bounded by the same count
   ([data_fits]). The heads at one signature are ordered by [st_position]: the
   carriers, the operations and cells in their order, the lifts, the cells of the lifts in
   their order, (unit), (unit-β).

   The computed terms are bounded one after the other: induction on ≡ ([ind_low]), the
   whiskerings ([whiskN_low], [lwhisk_low]), S(h) ; c and its type ([whisk_low],
   [ctype_low]), 1_σ ([one_f_low]), the component of a morphism ([comp_ty_low]), then the
   rows ([structures_fall], [graded_fall]). Typing is used for one fact: an entry of a
   typed signature uses only the entries before it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractInduction Core.Variables Core.Brep Core.StructureNames Core.Structures Core.StructuresGrpd Core.CheckerComplete Core.RuleDecidable.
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

Local Ltac parts := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.
Section Heights.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Context (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis plain_low : bonus (cell plain_name) = 0.
Hypothesis via_flat : bonus (cell (via_name false)) = 0.
Hypothesis light : forall c ix a b, weight (cell c) ix a b = 0.
Hypothesis flat : forall n, bonus (mm (Multimap.mm_list n)) = 0.
Hypothesis nearly_flat : forall a b c, bonus (mm (Multimap.mm_psub a b c)) <= 1.
Hypothesis light_mm : forall m ix a b, weight (mm m) ix a b = 0.
(* Equal heads by the test are equal. *)
Hypothesis sound : forall a b, same a b = true -> a = b.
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
Lemma elvl_low_d pre B0 R0 W0 b d : cap + 2 + d <= b -> Forall (fun A => tame b A /\ dim A <= d) pre -> tame b B0 -> dim B0 = d -> tame b R0 -> dim R0 = d ->
  (forall t, tm (W0 t) <= Nat.max b (tm t)) -> forall k, let '(R, W) := elvl cell pre B0 R0 W0 k in
  tame (b + 2 * k) R /\ dim R = d + k /\ (forall t, tm (W t) <= Nat.max (b + 2 * k) (tm t)).
Proof.
  intros big hp hB dB hR dR hW. induction k as [|k IH]; cbn [elvl]; [rewrite !Nat.add_0_r; auto|].
  destruct (elvl cell pre B0 R0 W0 k) as [R W]. destruct IH as (tR & eR & wW).
  pose proof (wW (var (length pre + 2 * k))) as wu. pose proof (wW (var (S (length pre + 2 * k)))) as wv. rewrite var_h in wu, wv.
  destruct (etys_tame (length pre) B0 b k hB) as [tE dE].
  assert (all : Forall (fun A => tame b A /\ dim A <= d + k) (pre ++ flat_map (fun j => [etys (length pre) B0 j; etys (length pre) B0 j]) (seq 0 k) ++ [etys (length pre) B0 k])).
  { apply Forall_app. split; [revert hp; apply Forall_impl; intros A []; split; [assumption|lia]|]. apply Forall_app. split.
    - apply in_pairs. intros j l. destruct (etys_tame (length pre) B0 b j hB) as [a e]. split; [exact a|lia].
    - constructor; [split; [exact tE|lia]|constructor]. }
  split; [split; [destruct tR; hts; lia|exact (proj2 tR)]|]. split; [cbn [dim]; lia|]. intros t.
  destruct (tame_cx b (pre ++ flat_map (fun j => [etys (length pre) B0 j; etys (length pre) B0 j]) (seq 0 k) ++ [etys (length pre) B0 k])) as [hc cc]; [revert all; apply Forall_impl; now intros ? []|].
  assert (dc : dims (ectx pre B0 k) <= d + k) by (unfold ectx; apply cx_dims; revert all; apply Forall_impl; now intros ? []). fold (ectx pre B0 k) in hc, cc.
  assert (ln : S (length pre + 2 * k) = len (ectx pre B0 k)).
  { unfold ectx. rewrite cx_len, !length_app, pairs_len. cbn [length]. lia. }
  rewrite ln at 2. eapply Nat.le_trans; [apply (ind_step _ _ _ _ _ _ _ (b + 2 * k))|]; try assumption; try lia; try (apply Nat.le_0_l); eauto using tame_more with arith.
Qed.
Lemma elvl_low pre B0 R0 W0 b : cap + 3 <= b -> Forall (fun A => tame b A /\ dim A <= 1) pre -> tame b B0 -> dim B0 = 1 -> tame b R0 -> dim R0 = 1 ->
  (forall t, tm (W0 t) <= Nat.max b (tm t)) -> forall k, let '(R, W) := elvl cell pre B0 R0 W0 k in
  tame (b + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (b + 2 * k) (tm t)).
Proof. intros big hp hB dB hR dR hW k. exact (elvl_low_d pre B0 R0 W0 b 1 ltac:(lia) hp hB dB hR dR hW k). Qed.
Lemma wtys_tame sd dirs k : tame 0 (wtys (K := K) sd dirs k) /\ dim (wtys (K := K) sd dirs k) = S k.
Proof.
  induction k as [|k [[a b] d]]; [destruct sd; (split; [split; [apply le_n|reflexivity]|reflexivity])|]. cbn [wtys]. unfold tame. rewrite rel_h. split; [split; [hts; lia|]|]; destruct (nth k dirs true); cbn [rel low_gaps dim]; auto; now rewrite b.
Qed.
Lemma wtys_firstn sd (dirs : list bool) m k : k <= m -> wtys (K := K) sd (firstn m dirs) k = wtys sd dirs k.
Proof.
  induction k as [|k IH]; intros l; [reflexivity|]. cbn [wtys]. rewrite IH by lia. f_equal. rewrite nth_firstn. destruct (Nat.ltb_spec k m); [reflexivity|lia].
Qed.
Lemma wctx_tame sd dirs : cx_ (wctx sd dirs) = 0 /\ calm_ctx bonus cap weight (wctx sd dirs) /\ dims (wctx (K := K) sd dirs) <= S (length dirs) /\ len (wctx (K := K) sd dirs) = 5 + 2 * length dirs.
Proof.
  unfold wctx. set (L := _ ++ _). assert (all : Forall (fun A => tame 0 A /\ dim A <= S (length dirs)) L).
  { unfold L. apply Forall_app. split; [destruct sd; cbn [wpre]; repeat (apply Forall_cons; [split; [split; [exact (le_n 0)|reflexivity]|cbn [obs2 dim]; lia]|]); apply Forall_nil|]. apply Forall_app. split.
    - apply in_pairs. intros j l. destruct (wtys_tame sd dirs j) as [a e]. split; [exact a|lia].
    - destruct (wtys_tame sd dirs (length dirs)) as [a e]. constructor; [split; [exact a|lia]|constructor]. }
  destruct (tame_cx 0 L) as [a b]; [revert all; apply Forall_impl; now intros ? []|]. split; [lia|]. split; [exact b|]. split; [apply cx_dims; revert all; apply Forall_impl; now intros ? []|].
  rewrite cx_len. unfold L. rewrite !length_app, pairs_len. destruct sd; cbn [wpre length]; lia.
Qed.
Lemma wcoh_low sd dirs R t n : ty R <= n -> tm t <= n -> tm (wcoh sd dirs R t) <= n.
Proof.
  intros r h. assert (us : below n (map (@var K) (seq 4 (2 * length dirs)))) by apply below_vars.
  assert (pl : su (wplace (K := K) (length dirs)) <= 0) by (unfold wplace; apply sb_low, below_app; [repeat constructor|apply below_vars]).
  unfold wcoh. destruct sd; rewrite coh_h.
  - rewrite (proj1 (wctx_tame _ _)). apply Nat.max_lub; [lia|]. apply Nat.max_lub; [exact r|]. apply sb_low, below_app; [repeat constructor; hts; lia|]. apply below_app; [exact us|now repeat constructor].
  - apply Nat.max_lub; [|apply Nat.max_lub; [apply subst_ty_low; [exact r|lia]|]].
    + assert (e : forall j, ty (subst_ty (wtys (K := K) false dirs j) (wplace (length dirs))) <= 0) by (intros j; apply subst_ty_low; [exact (proj1 (proj1 (wtys_tame false dirs j)))|exact pl]).
      enough (z : cx_ (wpaste (K := K) dirs) <= 0) by lia. apply cx_low. apply Forall_app; split; [repeat constructor|].
      apply Forall_app; split; [apply in_pairs; intros j _; apply e|constructor; [apply e|repeat constructor]].
    + apply sb_low, below_app; [repeat constructor; hts; lia|]. apply below_app; [exact us|]. constructor; [exact h|]. repeat constructor; hts; lia.
Qed.
Lemma wlvl_low sd dirs k : k <= length dirs -> let '(R, W) := wlvl cell sd dirs k in
  tame (cap + 3 + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (cap + 3 + 2 * k) (tm t)).
Proof.
  induction k as [|k IH]; intros l; cbn [wlvl].
  - destruct sd; (split; [split; [apply Nat.le_0_l|reflexivity]|]; split; [reflexivity|]; intros t; apply comp_low; hts; lia).
  - specialize (IH ltac:(lia)). destruct (wlvl cell sd dirs k) as [R W]. destruct IH as (tR & eR & wW).
    pose proof (wW (var (4 + 2 * k))) as wu. pose proof (wW (var (5 + 2 * k))) as wv. rewrite var_h in wu, wv. pose proof tR as [hR gR].
    destruct (nth k dirs true).
    + split; [split; [hts; lia|exact gR]|]. split; [cbn [dim]; lia|]. intros t. apply wcoh_low; [rewrite arr_h; lia|lia].
    + split; [split; [hts; lia|exact gR]|]. split; [cbn [dim]; lia|]. intros t.
      destruct (wctx_tame sd (firstn k dirs)) as (c1 & c2 & c3 & c4). rewrite length_firstn, Nat.min_l in c3, c4 by lia. destruct (wtys_tame sd dirs k) as [tT dT].
      rewrite <- c4 at 2. eapply Nat.le_trans; [apply (ind_step _ _ _ _ _ _ _ (cap + 3 + 2 * k))|]; try assumption; try lia; try (apply Nat.le_0_l).
      apply (tame_more 0); [lia|exact tT].
Qed.
Lemma pairs_low n (uvs : list (Tm K * Tm K)) : Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> below n (flat_map (fun '(u, v) => [u; v]) uvs).
Proof. intros a. apply Forall_flat_map. revert a. apply Forall_impl. intros [u v] []. repeat constructor; assumption. Qed.
Lemma whisk_at_low sd dirs args uvs c n : cap + 3 + 2 * length dirs <= n -> below n args -> Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> tm c <= n ->
  tm (whisk_at cell sd dirs args uvs c) <= n.
Proof.
  intros big. intros. unfold whisk_at. pose proof (wlvl_low sd dirs (length dirs) (le_n _)) as l. destruct (wlvl cell sd dirs (length dirs)) as [R W]. destruct l as (_ & _ & l). cbn [snd].
  apply subst_tm_low; [specialize (l (var (4 + 2 * length dirs))); rewrite var_h in l; lia|]. apply sb_low, below_app; [assumption|]. apply below_app; [now apply pairs_low|now repeat constructor].
Qed.
Lemma whiskN_low dirs w x h y uvs c n : cap + 3 + 2 * length dirs <= n -> tm w <= n -> tm x <= n -> tm h <= n -> tm y <= n -> Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> tm c <= n ->
  tm (whiskN cell dirs w x h y uvs c) <= n.
Proof. intros. unfold whiskN. apply whisk_at_low; auto. Qed.

(* Whiskering at a list source *)
Lemma psub_at_low i m cur sa Z f g n : 2 <= n -> below n cur -> below n sa -> tm Z <= n -> tm f <= n -> tm g <= n -> tm (psub_at mm i m cur sa Z f g) <= n.
Proof.
  intros two a b z hf hg. unfold psub_at. rewrite former_h. unfold rank. rewrite light_mm, d_nil_h. cbn [size]. pose proof (nearly_flat i 0 (m - S i)) as l. apply Nat.max_lub; [lia|].
  apply sb_low. repeat (apply below_app); auto using below_firstn, below_skipn; repeat constructor; auto using below_nth.
Qed.
Lemma lpre_low ps sa sb' hs Z g n : 2 <= n -> below n sa -> below n sb' -> (forall i, i < length ps -> tm (hs i) <= n) -> tm Z <= n -> tm g <= n -> tm (lpre mm ps sa sb' hs Z g) <= n.
Proof.
  intros two a b h z hg. unfold lpre.
  enough (e : forall l cf, (forall i, In i l -> i < length ps) -> below n (fst cf) -> tm (snd cf) <= n ->
    tm (snd (fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur, psub_at mm i (length ps) cur sa Z f (hs i)) else (cur, f)) l cf)) <= n).
  { apply e; [intros i j; apply in_seq in j; lia|exact b|exact hg]. }
  induction l as [|i l IH]; intros [cur f] inl c hf; [exact hf|]. cbn [fold_left fst snd] in *. apply IH; [intros j ij; apply inl; now right|..]; destruct (carries _); cbn [fst snd]; auto.
  - repeat apply below_app; auto using below_firstn, below_skipn. repeat constructor. now apply below_nth.
  - apply psub_at_low; auto. apply h, inl. now left.
Qed.
Lemma lgen_low n m vs : 1 <= n -> below n vs -> tm (lgen mm m vs) <= n.
Proof. intros o a. unfold lgen. rewrite former_h. unfold rank. rewrite flat, light_mm, d_nil_h. cbn [size]. apply Nat.max_lub; [cbn; lia|now apply sb_low]. Qed.
Lemma lsrc_low n ps : below n (lsrc ps).
Proof. unfold lsrc. apply Forall_map, Forall_forall. intros i _. destruct (carries _); apply Nat.le_0_l. Qed.
Lemma llvl_low ps k : let '(R, W) := llvl cell mm ps k in
  tame (cap + 3 + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (cap + 3 + 2 * k) (tm t)).
Proof.
  unfold llvl. apply elvl_low; auto.
  - unfold lslots. assert (st0 : tame (cap + 3) star /\ dim (K := K) star <= 1) by (split; [split; [apply Nat.le_0_l|reflexivity]|cbn; lia]).
    repeat (apply Forall_app; split); [apply Forall_forall; intros A i; apply repeat_spec in i as ->; exact st0..| |constructor; [exact st0|constructor]].
    apply Forall_map, Forall_forall. intros i _. split; [split; [apply Nat.le_0_l|reflexivity]|apply le_n].
  - split; [|reflexivity]. rewrite arr_h, star_h, var_h. pose proof (lgen_low 1 (length ps) (map var (seq 0 (length ps))) (le_n _) (below_vars _ _)). lia.
  - split; [|reflexivity]. rewrite arr_h, star_h, var_h. pose proof (lgen_low 1 (length ps) (lsrc ps) (le_n _) (lsrc_low _ _)). lia.
  - intros t. apply lpre_low; [lia|apply lsrc_low|apply below_vars|intros; apply Nat.le_0_l|apply Nat.le_0_l|lia].
Qed.
Lemma linst_low ps sa sb' hs Z n : below n sa -> below n sb' -> (forall i, i < length ps -> tm (hs i) <= n) -> tm Z <= n -> below n (linst ps sa sb' hs Z).
Proof.
  intros a b h z. unfold linst. repeat (apply Forall_app; split); [..|now repeat constructor]; apply Forall_map, Forall_forall; intros i j; apply in_seq in j; try destruct (carries _); auto using below_nth.
  - apply h. lia.
  - change (unit_ star (nth i sa (var 0))) with (one (nth i sa (var 0))). rewrite one_h. now apply below_nth.
Qed.
Lemma lwhisk_low ps sa sb' hs Z uvs c n : cap + 3 + 2 * length uvs <= n -> below n sa -> below n sb' -> (forall i, i < length ps -> tm (hs i) <= n) -> tm Z <= n ->
  Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> (tm c <= n -> tm (lwhisk cell mm ps sa sb' hs Z uvs c) <= n) /\ ty (ltype cell mm ps sa sb' hs Z uvs) <= n.
Proof.
  intros big a b h z u. unfold lwhisk, ltype. pose proof (llvl_low ps (length uvs)) as l. destruct (llvl cell mm ps (length uvs)) as [R W]. destruct l as (l1 & _ & l). cbn [fst snd]. split.
  - intros hc. apply subst_tm_low; [specialize (l (var (S (3 * length ps) + 2 * length uvs))); rewrite var_h in l; lia|]. apply sb_low, below_app; [now apply linst_low|]. apply below_app; [now apply pairs_low|now repeat constructor].
  - apply subst_ty_low; [destruct l1; lia|]. apply sb_low, below_app; [now apply linst_low|now apply pairs_low].
Qed.
Lemma ltype_dim ps sa sb' hs Z uvs : dim (ltype cell mm ps sa sb' hs Z uvs) = S (length uvs).
Proof. unfold ltype. rewrite dim_subst. pose proof (llvl_low ps (length uvs)) as l. destruct (llvl cell mm ps (length uvs)). apply l. Qed.

(* Levels of → at a list source (S86 (a)): the pattern [wpat] at height k + 1 has height at
   most cap + 2 + 2k, so the coherence [lcoh] over it at most cap + 3 + 2k ([lcoh_low]) *)
Lemma wH_tame ps : tame 1 (wH mm ps) /\ dim (wH mm ps) = 1.
Proof.
  unfold wH. split; [|reflexivity]. split; [|reflexivity]. rewrite arr_h, star_h, var_h.
  pose proof (lgen_low 1 (length ps) (map var (seq 0 (length ps))) (le_n _) (below_vars _ _)). lia.
Qed.
Lemma wCk_tame ps i : tame 1 (wCk mm ps 0 i) /\ dim (wCk mm ps 0 i) = S (S i).
Proof.
  induction i as [|i [[a b] d]]; cbn [wCk].
  - destruct (wH_tame ps) as [[a b] d]. split; [split; [rewrite arr_h, !var_h; lia|cbn [low_gaps]; exact b]|cbn [dim]; now rewrite d].
  - split; [split; [rewrite arr_h, !var_h; lia|cbn [low_gaps]; exact b]|cbn [dim]; now rewrite d].
Qed.
Lemma wcol_tame ps k : Forall (fun A => tame 1 A /\ dim A <= S (S k)) (wcol mm ps 0 k).
Proof.
  unfold wcol. apply Forall_app. split.
  - apply in_pairs. intros j l. destruct (wCk_tame ps j) as [a e]. split; [exact a|lia].
  - destruct (wCk_tame ps k) as [a e]. constructor; [split; [exact a|lia]|constructor].
Qed.
Lemma wbase_tame ps cl d : 1 <= d -> Forall (fun A => tame 1 A /\ dim A <= d) cl -> Forall (fun A => tame 1 A /\ dim A <= d) (Structures.wbase mm ps cl).
Proof.
  intros one hc. destruct (wH_tame ps) as [h dh].
  assert (st0 : tame 1 (@star K) /\ dim (K := K) star <= d) by (split; [split; [apply Nat.le_0_l|reflexivity]|cbn; lia]).
  unfold Structures.wbase. repeat (apply Forall_app; split).
  - apply Forall_forall. intros A i. apply repeat_spec in i as ->. exact st0.
  - apply Forall_forall. intros A i. apply repeat_spec in i as ->. exact st0.
  - constructor; [exact st0|]. constructor; [split; [exact h|lia]|]. constructor; [split; [exact h|lia]|constructor].
  - exact hc.
  - apply Forall_map, Forall_forall. intros j _. split; [split; [rewrite arr_h, star_h, !var_h; lia|reflexivity]|cbn; lia].
Qed.
Lemma wpat_ctx ps k : cx_ (cx (Structures.wbase mm ps (wcol mm ps 0 k))) <= 1 /\ calm_ctx bonus cap weight (cx (Structures.wbase mm ps (wcol mm ps 0 k))) /\
  dims (cx (Structures.wbase mm ps (wcol mm ps 0 k))) <= S (S k).
Proof.
  assert (all := wbase_tame ps (wcol mm ps 0 k) (S (S k)) ltac:(lia) (wcol_tame ps k)).
  destruct (tame_cx 1 (Structures.wbase mm ps (wcol mm ps 0 k))) as [a b]; [revert all; apply Forall_impl; now intros ? []|].
  split; [exact a|split; [exact b|]]. apply cx_dims. revert all. apply Forall_impl. now intros ? [].
Qed.
Lemma wL_low ps cl t : tm t <= 2 -> tm (wL mm ps cl t) <= 2.
Proof.
  intros ht. unfold wL. apply lpre_low; auto; first [lia|apply below_vars|unfold wsrc; apply Forall_map, Forall_forall; intros i _; destruct (carries _); apply Nat.le_0_l|intros; apply Nat.le_0_l|apply Nat.le_0_l].
Qed.
Lemma wAk_low ps k : forall cl, tame (cap + 2 + 2 * k) (wAk cell mm ps 0 k cl).
Proof.
  induction k as [|k IH]; intros cl; cbn [wAk].
  - unfold wA1. split; [|reflexivity]. rewrite arr_h. pose proof (wL_low ps cl (var (wZ ps + 1)) ltac:(rewrite var_h; lia)). pose proof (wL_low ps cl (var (wZ ps + 2)) ltac:(rewrite var_h; lia)). rewrite arr_h, star_h, var_h.
    assert (tm (lgen mm (length ps) (wsrc ps)) <= 1) by (apply lgen_low; [lia|unfold wsrc; apply Forall_map, Forall_forall; intros i _; destruct (carries _); apply Nat.le_0_l]). lia.
  - destruct (IH cl) as [a b]. destruct (IH (wcol mm ps 0 k)) as [a' _]. destruct (wpat_ctx ps k) as (c1 & c2 & c3).
    assert (co : forall x, tm x = 0 -> tm (coh_ cell (cx (Structures.wbase mm ps (wcol mm ps 0 k))) (wAk cell mm ps 0 k (wcol mm ps 0 k))
      (sb (map var (seq 0 (wZ ps + 2 + length (wcol mm ps 0 k))) ++ [x] ++ map (fun j => var (wZ ps + 3 + length cl + j)) (seq 0 (length (wcar ps)))))) <= cap + 2 + 2 * S k).
    { intros x hx. unfold coh_. eapply Nat.le_trans; [apply (h_coherence cell bonus cap weight plain_low light _ _ _ _ (cap + 2 + 2 * k))|]; try lia.
      - exact c2.
      - intros B' u' q' x1 x2 x3. pose proof (refl_height cell bonus cap weight plain_low light B' u' q'). lia.
      - apply Nat.max_lub; [lia|]. assert (su (sb (map var (seq 0 (wZ ps + 2 + length (wcol mm ps 0 k))) ++ [x] ++ map (fun j => var (wZ ps + 3 + length cl + j)) (seq 0 (length (wcar ps))))) <= 0); [|lia].
        apply sb_low, below_app; [apply below_vars|]. apply below_app; [constructor; [lia|constructor]|]. apply Forall_map, Forall_forall. intros. apply Nat.le_0_l. }
    split; [|cbn [low_gaps]; exact b]. rewrite arr_h. pose proof (co _ (var_h (wZ ps + 3 + 2 * k))). pose proof (co _ (var_h (wZ ps + 4 + 2 * k))). lia.
Qed.
Lemma lcoh_low ps j t : tm (lcoh cell mm ps j t) <= Nat.max (cap + 3 + 2 * j) (tm t).
Proof.
  unfold lcoh, wpat. cbn [fst snd]. destruct (wAk_low ps j (wcol mm ps 0 j)) as [a _]. destruct (wpat_ctx ps j) as (c1 & c2 & c3).
  unfold coh_. eapply Nat.le_trans; [apply (h_coherence cell bonus cap weight plain_low light _ _ _ _ (cap + 2 + 2 * j))|]; try lia.
  - exact c2.
  - intros B' u' q' x1 x2 x3. pose proof (refl_height cell bonus cap weight plain_low light B' u' q'). lia.
  - apply Nat.max_lub; [lia|]. assert (su (sb (wargs ps j t)) <= tm t); [|lia]. apply sb_low.
    unfold wargs. cbv zeta. repeat (apply below_app); try apply below_vars; try (constructor; [|constructor]); try lia; try rewrite var_h; try lia;
      apply Forall_map, Forall_forall; intros; rewrite var_h; lia.
Qed.
Lemma alvl_low ps k : let '(R, W) := alvl cell mm ps k in
  tame (cap + 3 + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (cap + 3 + 2 * k) (tm t)).
Proof.
  induction k as [|k IH]; [apply llvl_low|]. cbn [alvl]. destruct (alvl cell mm ps k) as [R W]. destruct IH as ([a b] & d & w).
  pose proof (w (var (S (3 * length ps) + 2 * k))) as wu. pose proof (w (var (S (S (3 * length ps) + 2 * k)))) as wv. rewrite var_h in wu, wv.
  split; [split; [rewrite arr_h; lia|cbn [low_gaps]; exact b]|]. split; [cbn [dim]; now rewrite d|].
  intros t. destruct (wcar ps); [lia|]. pose proof (lcoh_low ps k t). lia.
Qed.
Lemma aty_tame n j : tame 1 (aty mm n j) /\ dim (aty mm n j) = S j.
Proof.
  induction j as [|j [[a b] d]]; cbn [aty].
  - split; [split; [rewrite arr_h, star_h, var_h; pose proof (lgen_low 1 n (map var (seq 0 n)) (le_n _) (below_vars _ _)); lia|reflexivity]|reflexivity].
  - split; [split; [rewrite arr_h, !var_h; lia|cbn [low_gaps]; exact b]|cbn [dim]; now rewrite d].
Qed.
Lemma lslots_tame n : Forall (fun A => tame 0 A /\ dim A <= 1) (lslots (K := K) n).
Proof.
  unfold lslots. assert (st0 : tame 0 star /\ dim (K := K) star <= 1) by (split; [split; [apply Nat.le_0_l|reflexivity]|cbn; lia]).
  repeat (apply Forall_app; split); [apply Forall_forall; intros A i; apply repeat_spec in i as ->; exact st0..| |constructor; [exact st0|constructor]].
  apply Forall_map, Forall_forall. intros i _. split; [split; [apply Nat.le_0_l|reflexivity]|apply le_n].
Qed.
Lemma plvl_low ps p k : let '(R, W) := plvl cell mm ps p k in
  tame (cap + 3 + 2 * k) R /\ dim R = S k /\ (forall t, tm (W t) <= Nat.max (cap + 3 + 2 * k) (tm t)).
Proof.
  unfold plvl. destruct (Nat.leb_spec k p) as [le|gt]; [apply alvl_low|].
  pose proof (alvl_low ps p) as al. destruct (alvl cell mm ps p) as [R0 W0] eqn:e. destruct al as (t0 & d0 & w0). cbn [fst snd].
  destruct (aty_tame (length ps) p) as [ta da].
  assert (pre : Forall (fun A => tame (cap + 3 + 2 * p) A /\ dim A <= S p) (apre mm (length ps) p)).
  { unfold apre. apply Forall_app. split.
    - generalize (lslots_tame (length ps)). apply Forall_impl. intros A [a b]. split; [apply (tame_more 0); [lia|exact a]|lia].
    - apply in_pairs. intros j l. destruct (aty_tame (length ps) j) as [a b]. split; [apply (tame_more 1); [lia|exact a]|lia]. }
  pose proof (elvl_low_d (apre mm (length ps) p) (aty mm (length ps) p) R0 W0 (cap + 3 + 2 * p) (S p) ltac:(lia) pre
    (tame_more 1 (cap + 3 + 2 * p) _ ltac:(lia) ta) da t0 d0 w0 (k - p)) as h.
  destruct (elvl cell (apre mm (length ps) p) (aty mm (length ps) p) R0 W0 (k - p)) as [R W]. destruct h as (a & b & c).
  replace (cap + 3 + 2 * p + 2 * (k - p)) with (cap + 3 + 2 * k) in a, c by lia. split; [exact a|]. split; [lia|exact c].
Qed.
Lemma lwhiskP_low ps p sa sb' hs Z uvs c n : cap + 3 + 2 * length uvs <= n -> below n sa -> below n sb' -> (forall i, i < length ps -> tm (hs i) <= n) -> tm Z <= n ->
  Forall (fun '(u, v) => tm u <= n /\ tm v <= n) uvs -> (tm c <= n -> tm (lwhiskP cell mm ps p sa sb' hs Z uvs c) <= n) /\ ty (ltypeP cell mm ps p sa sb' hs Z uvs) <= n.
Proof.
  intros big a b h z u. unfold lwhiskP, ltypeP. pose proof (plvl_low ps p (length uvs)) as l. destruct (plvl cell mm ps p (length uvs)) as [R W]. destruct l as (l1 & _ & l). cbn [fst snd]. split.
  - intros hc. apply subst_tm_low; [specialize (l (var (S (3 * length ps) + 2 * length uvs))); rewrite var_h in l; lia|]. apply sb_low, below_app; [now apply linst_low|]. apply below_app; [now apply pairs_low|now repeat constructor].
  - apply subst_ty_low; [destruct l1; lia|]. apply sb_low, below_app; [now apply linst_low|now apply pairs_low].
Qed.
Lemma ltypeP_dim ps p sa sb' hs Z uvs : dim (ltypeP cell mm ps p sa sb' hs Z uvs) = S (length uvs).
Proof. unfold ltypeP. rewrite dim_subst. pose proof (plvl_low ps p (length uvs)) as l. destruct (plvl cell mm ps p (length uvs)). apply l. Qed.

(* The levels of a cell *)
Lemma tower_h A : match tower A with
  | Some (ds, Sr, Tg) => tm Sr <= ty A /\ tm Tg <= ty A /\ S (length ds) = dim A /\ Forall (fun '(_, u, v) => tm u <= ty A /\ tm v <= ty A) ds /\
      (forall e, ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true /\ Forall (fun '(_, u, v) => tm_in e u = true /\ tm_in e v = true) ds)
  | None => True end.
Proof.
  assert (go : forall B u v d, match tower B with
    | Some (ds, Sr, Tg) => tm Sr <= ty B /\ tm Tg <= ty B /\ S (length ds) = dim B /\ Forall (fun '(_, u, v) => tm u <= ty B /\ tm v <= ty B) ds /\
        (forall e, ty_in e B = true -> tm_in e Sr = true /\ tm_in e Tg = true /\ Forall (fun '(_, u, v) => tm_in e u = true /\ tm_in e v = true) ds)
    | None => True end ->
    match option_map (fun '(ds, Sr, Tg) => (ds ++ [(d, u, v)], Sr, Tg)) (tower B) with
    | Some (ds, Sr, Tg) => tm Sr <= Nat.max (ty B) (Nat.max (tm u) (tm v)) /\ tm Tg <= Nat.max (ty B) (Nat.max (tm u) (tm v)) /\ S (length ds) = S (dim B) /\
        Forall (fun '(_, u', v') => tm u' <= Nat.max (ty B) (Nat.max (tm u) (tm v)) /\ tm v' <= Nat.max (ty B) (Nat.max (tm u) (tm v))) ds /\
        (forall e, ty_in e B && (tm_in e u && tm_in e v) = true -> tm_in e Sr = true /\ tm_in e Tg = true /\ Forall (fun '(_, u, v) => tm_in e u = true /\ tm_in e v = true) ds)
    | None => True end).
  { intros B u v d. destruct (tower B) as [[[ds Sr] Tg]|]; [|auto]. intros (a & b & c & e & f). cbn [option_map]. rewrite length_app. cbn [length]. repeat split; try lia.
    - apply Forall_app. split; [revert e; apply Forall_impl; intros [[? ?] ?] []; lia|repeat constructor; lia].
    - apply andb_true_iff in H as [h _]. now apply f.
    - apply andb_true_iff in H as [h _]. now apply f.
    - apply andb_true_iff in H as [h k]. apply andb_true_iff in k as [k1 k2]. apply Forall_app. split; [now apply f|now repeat constructor]. }
  induction A as [|B IH t u g|B IH t u]; [exact I|..].
  - destruct B as [|B' t' u' g'|B' t' u'].
    + destruct g; [|exact I]. cbn [tower]. hts. repeat split; try lia; [constructor|cbn [ty_in] in H; parts; assumption..|constructor].
    + destruct g; [|exact I]. exact (go _ t u true IH).
    + destruct g; [|exact I]. exact (go _ t u true IH).
  - destruct B as [|B' t' u' g'|B' t' u']; [exact I|exact (go _ t u false IH)..].
Qed.
Lemma cshape_h A : match cshape_of A with
  | Some (c_op Sr Tg) => tm Sr <= ty A /\ tm Tg <= ty A /\ dim A = 1 /\ (forall e, ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true)
  | Some (c_cells ds Sr Tg) => tm Sr <= ty A /\ tm Tg <= ty A /\ S (length ds) = dim A /\ Forall (fun '(_, u, v) => tm u <= ty A /\ tm v <= ty A) ds /\
      (forall e, ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true /\ Forall (fun '(_, u, v) => tm_in e u = true /\ tm_in e v = true) ds)
  | _ => True end.
Proof.
  assert (e : cshape_of A = match A with star => Some c_sort | _ => match tower A with Some ([], Sr, Tg) => Some (c_op Sr Tg)
      | Some (ds, Sr, Tg) => if upright (map (fun '(d, _, _) => d) ds) then Some (c_cells ds Sr Tg) else None | None => None end end) by (now destruct A).
  rewrite e. pose proof (tower_h A) as h. destruct (tower A) as [[[[|d ds] Sr] Tg]|] eqn:t; [..|now destruct A].
  - destruct h as (a & b & c & _ & f). cbn [length] in c. destruct A; [discriminate|..]; repeat split; auto; now apply f.
  - destruct A; [discriminate|..]; destruct (upright _); auto.
Qed.
Lemma list_args_h t ts : list_args same mm t = Some ts -> below (tm t) ts /\ (forall e, tm_in e t = true -> Forall (fun a => tm_in e a = true) ts).
Proof.
  unfold list_args. destruct t as [| |h [| | | |] s]; try discriminate. destruct (_ && _); [|discriminate]. intros [= <-]. rewrite former_h. split.
  - enough (l : below (su s) (sub_list s)) by (revert l; apply Forall_impl; intros; lia). induction s as [|s IH t]; [constructor|]. cbn [sub_list]. rewrite subx_h. apply Forall_app. split; [revert IH; apply Forall_impl; intros; lia|repeat constructor; lia].
  - intros e. cbn [tm_in]. induction s as [|s IH t]; [constructor|]. cbn [sub_in sub_list]. intros h0. apply andb_true_iff in h0 as [a b]. apply Forall_app. split; [now apply IH|now repeat constructor].
Qed.

(* The bound at the entry e of a signature of height at most H and dimension at most dm.
   Every term that a row writes at that entry is within three of it, and the bound grows
   by three from one entry to the next. *)
Definition bound (H dm e : nat) : nat := cap + H + 3 * (e + dm + 1).
Lemma nat_rank (beta : bool) f q i j E C H dm : cx_ E <= H -> dims E <= dm ->
  rk (st (mk_st (if beta then s_nat_beta else s_nat) f q i)) (d_ctx (Brep.take j E) [] (d_ty C d_nil)) <= (if beta then 1 else 0) + S (Nat.max (ty C) (bound H dm j)).
Proof.
  intros h d. unfold rank. rewrite st_bon, st_wei. pose proof (take_h j E). pose proof (take_dims j E). pose proof (take_len_le j E). hts. unfold bound.
  destruct beta; unfold st_bonus, st_weight; cbn [s_kind size h_first]; lia.
Qed.
Section Morphisms.
Context (q : nat) (E : Ctx K) (H dm : nat).
Hypothesis low : cx_ E <= H.
Hypothesis small : dims E <= dm.
Section At.
Context (e : nat) (src tgt : Sub K) (hm hc : nat -> Tm K) (n : nat).
Hypothesis qe : q <= e.
Hypothesis room : S (bound H dm e) <= n.
Hypothesis src_ok : forall k, k < e -> tm (sub_lookup src k) <= n.
Hypothesis tgt_ok : forall k, k < e -> tm (sub_lookup tgt k) <= n.
Hypothesis at_m : forall k, q <= k -> k < e -> tm (hm k) <= n.
Hypothesis at_c : forall k, q <= k -> k < e -> tm (hc k) <= n.
Lemma over_src t : tm_in e t = true -> tm t <= n -> tm (subst_tm t src) <= n.
Proof. exact (proj1 (proj2 (subst_in e src n src_ok)) t). Qed.
Lemma over_tgt t : tm_in e t = true -> tm t <= n -> tm (subst_tm t tgt) <= n.
Proof. exact (proj1 (proj2 (subst_in e tgt n tgt_ok)) t). Qed.
Lemma prefix_low j p : j <= e -> tm p <= n -> su (prefix_args q E j src tgt hm hc p) <= n.
Proof.
  intros l hp. unfold prefix_args. rewrite subx_h. apply Nat.max_lub; [|exact hp]. repeat apply sub_steps; [rewrite ids_h; lia|..]; intros k i; apply in_seq in i.
  - apply src_ok. lia.
  - apply tgt_ok. lia.
  - destruct (lookup E k) as [[]|]; [apply at_m|apply at_c..]; lia.
Qed.
Lemma tsub_h j : su (tsub (K := K) q j) = 0. Proof. unfold tsub. now rewrite extend_sub_h, ids_h. Qed.
Lemma shat_index j t p : j <= e -> tm t <= H -> tm p <= n ->
  tm (former (st (mk_st s_nat true q 0)) (d_ctx (Brep.take j E) [] (d_ty (arr star t (subst_tm t (tsub q j))) d_nil)) (prefix_args q E j src tgt hm hc p)) <= n.
Proof.
  intros l ht hp. rewrite former_h. apply Nat.max_lub; [|now apply prefix_low]. pose proof (nat_rank false true q 0 j E (arr star t (subst_tm t (tsub q j))) H dm low small) as r. cbv iota in r. cbn [Nat.add] in r.
  assert (z : tm (subst_tm t (tsub q j)) <= H) by (apply subst_tm_low; [exact ht|rewrite tsub_h; lia]).
  eapply Nat.le_trans; [exact r|]. rewrite arr_h, star_h. unfold bound in *. lia.
Qed.
Lemma shat_low t : tm_in e t = true -> tm t <= H -> match shat st same mm q E src tgt hm hc t with Some h => tm h <= n | None => True end.
Proof.
  intros inside ht. assert (Hn : H <= n) by (unfold bound in room; lia). unfold shat. destruct (classify st same mm q E t) as [[k| |]|] eqn:c; try exact I.
  - apply classify_sort in c as [-> so]. unfold sort_at in so. apply andb_true_iff in so as [so _]. apply Nat.leb_le in so. cbn [tm_in] in inside. apply Nat.ltb_lt in inside. now apply at_m.
  - assert (oe : open_top q t <= e).
    { apply open_top_le; [exact qe|]. intros k i. pose proof (proj1 (proj1 (proj2 vars_below) _ _) inside) as f. rewrite Forall_forall in f. exact (f k i). }
    apply shat_index; [exact oe|exact ht|]. rewrite one_h. apply over_src; [exact inside|lia].
Qed.
Lemma all_parts_len ts ps : all_parts st same mm q E ts = Some ps -> length ps = length ts.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps; cbn [all_parts]; [now intros [= <-]|].
  destruct (classify st same mm q E t) as [[]|]; try discriminate; destruct (all_parts st same mm q E ts); try discriminate; intros [= <-]; cbn [length]; now rewrite (IH _ eq_refl).
Qed.
Lemma lmaps_low ts i : Forall (fun a => tm_in e a = true) ts -> below H ts -> i < length ts -> tm (lmaps st same mm q E src tgt hm hc ts i) <= n.
Proof.
  intros a b l. unfold lmaps. pose proof (nth_In ts (var 0) l) as h.
  rewrite Forall_forall in a, b. pose proof (shat_low (nth i ts (var 0)) (a _ h) (b _ h)) as r. destruct (shat st same mm q E src tgt hm hc (nth i ts (var 0))); [exact r|apply Nat.le_0_l].
Qed.
(* An entry: S(h) ; c and its type *)
Context (A : Ty K).
Hypothesis inside : ty_in e A = true.
Hypothesis lowA : ty A <= H.
Hypothesis smallA : dim A <= dm.
Lemma pre_low Sa Sb hS Tb g : tm Sa <= n -> tm Sb <= n -> match hS with Some h => tm h <= n | None => True end -> tm Tb <= n -> tm g <= n -> tm (pre Sa Sb hS Tb g) <= n.
Proof. intros. unfold pre. destruct hS; [now apply comp_low|assumption]. Qed.
Lemma ends_low ds : Forall (fun '(_, u, v) => tm u <= ty A /\ tm v <= ty A) ds -> Forall (fun '(_, u, v) => tm_in e u = true /\ tm_in e v = true) ds ->
  Forall (fun '(u, v) => tm u <= n /\ tm v <= n) (ends_of (at_tgt tgt ds)).
Proof.
  intros a b. assert (Hn : H <= n) by (unfold bound in room; lia). unfold ends_of, at_tgt. rewrite map_map. apply Forall_map. rewrite Forall_forall in *. intros [[d u] v] i.
  specialize (a _ i). specialize (b _ i). cbn in a, b. destruct a, b. split; apply over_tgt; auto; lia.
Qed.
Lemma wat_low Sa Sb hS Tb ds x : cap + 3 + 2 * length ds <= n -> tm Sa <= n -> tm Sb <= n -> match hS with Some h => tm h <= n | None => True end -> tm Tb <= n ->
  Forall (fun '(_, u, v) => tm u <= n /\ tm v <= n) ds -> tm x <= n -> tm (wat cell Sa Sb hS Tb ds x) <= n.
Proof.
  intros big a b h t l hx. unfold wat. destruct hS as [h'|]; [|exact hx]. apply whiskN_low; auto; [unfold dirs_of; now rewrite length_map|].
  unfold ends_of. apply Forall_map. revert l. apply Forall_impl. now intros [[? ?] ?].
Qed.
Lemma wtower_low Sa Sb hS Tb rest : tm Sa <= n -> tm Sb <= n -> match hS with Some h => tm h <= n | None => True end -> tm Tb <= n ->
  forall done R W, cap + 3 + 2 * (length done + length rest) <= n -> Forall (fun '(_, u, v) => tm u <= n /\ tm v <= n) done -> Forall (fun '(_, u, v) => tm u <= n /\ tm v <= n) rest ->
  ty R <= n -> (forall x, tm x <= n -> tm (W x) <= n) -> ty (wtower cell Sa Sb hS Tb done rest R W) <= n /\ dim (wtower cell Sa Sb hS Tb done rest R W) = dim R + length rest.
Proof.
  intros a b h t. induction rest as [|[[d u] v] rest IH]; intros done R W big l1 l2 hR hW; cbn [wtower length] in *; [split; [exact hR|lia]|].
  pose proof (Forall_inv l2) as uv. pose proof (Forall_inv_tail l2) as l3. cbn beta iota in uv. destruct uv as [hu hv]. assert (l4 : Forall (fun '(_, u, v) => tm u <= n /\ tm v <= n) (done ++ [(d, u, v)])) by (apply Forall_app; split; [exact l1|now repeat constructor]).
  assert (len_ : length (done ++ [(d, u, v)]) = S (length done)) by (rewrite length_app; cbn [length]; lia).
  destruct (IH (done ++ [(d, u, v)]) (rel d R (W u) (W v)) (wat cell Sa Sb hS Tb (done ++ [(d, u, v)]))) as [x y]; auto.
  - rewrite len_. lia.
  - rewrite rel_h. pose proof (hW u hu). pose proof (hW v hv). lia.
  - intros z hz. apply wat_low; auto. rewrite len_. lia.
  - split; [exact x|]. rewrite y. destruct d; cbn [rel dim]; lia.
Qed.
Lemma whisk_low c : tm c <= n -> tm (whisk st cell same mm q E src tgt hm hc A c) <= n.
Proof.
  intros hx. assert (big : H <= n /\ cap + 3 + 2 * dm <= n) by (unfold bound in room; lia). destruct big as [Hn big].
  unfold whisk. pose proof (cshape_h A) as sh. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try exact hx.
  - destruct sh as (a & b & _ & f). destruct (f e inside) as [f1 f2].
    assert (plain : tm (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) c) <= n)
      by (apply pre_low; auto; [apply over_src|apply over_tgt|apply shat_low|apply over_tgt]; auto; lia).
    destruct (classify st same mm q E Sr); [exact plain|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:p; [|exact plain]. destruct (list_args same mm Sr) as [ts|] eqn:l; [|exact plain].
    unfold list_parts in p. rewrite l in p. apply all_parts_len in p. apply list_args_h in l as [l1 l2]. specialize (l2 e f1).
    apply lpre_low; [lia|..]; auto.
    + apply Forall_map. rewrite Forall_forall in *. intros t i. apply over_src; [auto|]. specialize (l1 t i). lia.
    + apply Forall_map. rewrite Forall_forall in *. intros t i. apply over_tgt; [auto|]. specialize (l1 t i). lia.
    + intros i li. apply lmaps_low; [exact l2|revert l1; apply Forall_impl; intros; lia|lia].
    + apply over_tgt; auto. lia.
  - destruct sh as (a & b & d & g & f). destruct (f e inside) as (f1 & f2 & f3). pose proof (ends_low ds g f3) as en.
    assert (le : length (ends_of (at_tgt tgt ds)) = length ds) by (unfold ends_of, at_tgt; now rewrite !length_map).
    assert (plain : tm (match shat st same mm q E src tgt hm hc Sr with
      | Some h => whiskN cell (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c | None => c end) <= n).
    { pose proof (shat_low Sr f1 ltac:(lia)) as sl. destruct (shat st same mm q E src tgt hm hc Sr); [|exact hx].
      apply whiskN_low; auto; [unfold dirs_of; rewrite length_map; lia|apply over_src|apply over_tgt|apply over_tgt]; auto; lia. }
    destruct (classify st same mm q E Sr); [exact plain|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:p; [|exact plain]. destruct (list_args same mm Sr) as [ts|] eqn:l; [|exact plain].
    unfold list_parts in p. rewrite l in p. apply all_parts_len in p. apply list_args_h in l as [l1 l2]. specialize (l2 e f1).
    destruct (all_eqv ds); [apply lwhisk_low|apply lwhiskP_low]; auto;
      first [rewrite le; lia
        |apply Forall_map; rewrite Forall_forall in *; intros t i; apply over_src; [auto|]; specialize (l1 t i); lia
        |apply Forall_map; rewrite Forall_forall in *; intros t i; apply over_tgt; [auto|]; specialize (l1 t i); lia
        |intros i li; apply lmaps_low; [exact l2|revert l1; apply Forall_impl; intros; lia|lia]
        |apply over_tgt; auto; lia|assumption].
Qed.
Lemma ctype_low : ty (ctype st cell same mm q E src tgt hm hc A) <= n /\ dim (ctype st cell same mm q E src tgt hm hc A) <= dim A.
Proof.
  assert (big : H <= n /\ cap + 3 + 2 * dm <= n) by (unfold bound in room; lia). destruct big as [Hn big].
  unfold ctype. pose proof (cshape_h A) as sh. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try (split; apply Nat.le_0_l).
  - destruct sh as (a & b & d & f). destruct (f e inside) as [f1 f2]. split; [|rewrite d; apply le_n]. rewrite arr_h, star_h.
    pose proof (over_src Sr f1 ltac:(lia)). pose proof (over_tgt Tg f2 ltac:(lia)). lia.
  - destruct sh as (a & b & d & g & f). destruct (f e inside) as (f1 & f2 & f3). pose proof (ends_low ds g f3) as en.
    assert (le : length (ends_of (at_tgt tgt ds)) = length ds) by (unfold ends_of, at_tgt; now rewrite !length_map).
    pose proof (over_src Sr f1 ltac:(lia)) as s1. pose proof (over_tgt Sr f1 ltac:(lia)) as s2. pose proof (over_tgt Tg f2 ltac:(lia)) as s3. pose proof (shat_low Sr f1 ltac:(lia)) as s4.
    assert (plain : let R := wtower cell (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) [] (at_tgt tgt ds)
        (arr star (subst_tm Sr src) (subst_tm Tg tgt)) (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt)) in ty R <= n /\ dim R <= dim A).
    { cbv zeta. assert (ld : length (at_tgt tgt ds) = length ds) by (unfold at_tgt; now rewrite length_map).
      destruct (wtower_low (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) (at_tgt tgt ds) s1 s2 s4 s3 []
        (arr star (subst_tm Sr src) (subst_tm Tg tgt)) (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt))) as [x y].
      - rewrite ld. cbn [length]. lia.
      - constructor.
      - unfold ends_of in en. apply Forall_map in en. revert en. apply Forall_impl. now intros [[? ?] ?].
      - hts. lia.
      - intros. now apply pre_low.
      - split; [exact x|]. rewrite y, ld. cbn [dim]. lia. }
    destruct (classify st same mm q E Sr); [exact plain|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:p; [|exact plain]. destruct (list_args same mm Sr) as [ts|] eqn:l; [|exact plain].
    unfold list_parts in p. rewrite l in p. apply all_parts_len in p. apply list_args_h in l as [l1 l2]. specialize (l2 e f1).
    destruct (all_eqv ds); [split; [|rewrite ltype_dim, le; lia]; refine (proj2 (lwhisk_low ps _ _ _ _ _ (var 0) n _ _ _ _ _ _))
      |split; [|rewrite ltypeP_dim, le; lia]; refine (proj2 (lwhiskP_low ps _ _ _ _ _ _ (var 0) n _ _ _ _ _ _))];
      first [rewrite le; lia
        |apply Forall_map; rewrite Forall_forall in *; intros t i; apply over_src; [auto|]; specialize (l1 t i); lia
        |apply Forall_map; rewrite Forall_forall in *; intros t i; apply over_tgt; [auto|]; specialize (l1 t i); lia
        |intros i li; apply lmaps_low; [exact l2|revert l1; apply Forall_impl; intros; lia|lia]
        |apply over_tgt; auto; lia|assumption].
Qed.
End At.

End Morphisms.

(* The heads at an entry of a closed signature, and 1_σ *)
Section Closed.
Context (q : nat) (E : Ctx K) (H dm : nat).
Hypothesis low : cx_ E <= H.
Hypothesis small : dims E <= dm.
Hypothesis closed : ctx_in E = true.
Lemma entry_facts k A : lookup E k = Some A -> ty_in k A = true /\ ty A <= H /\ dim A <= dm /\ k < len E.
Proof.
  intros l. pose proof (entry_scope E k closed) as i. unfold entry in i. rewrite l in i. pose proof (lookup_h_ty E k A l). split; [exact i|]. split; [lia|]. split; [lia|]. exact (lookup_below _ _ _ l).
Qed.
Lemma take_low j : cx_ (Brep.take j E) <= H /\ dims (Brep.take j E) <= dm.
Proof. pose proof (take_h j E). pose proof (take_dims j E). lia. Qed.
Lemma head_low (beta : bool) k A : q <= k -> lookup E k = Some A ->
  rk (st (mk_st (if beta then s_nat_beta else s_nat) true q 0)) (nat_head st cell same mm q E k A) <= (if beta then 1 else 0) + S (S (bound H dm k)).
Proof.
  intros qk l. destruct (entry_facts k A l) as (a & b & c & _). destruct (take_low k) as [t1 t2]. unfold nat_head. eapply Nat.le_trans; [now apply (nat_rank _ _ _ _ _ _ _ H dm)|].
  destruct (ctype_low q (Brep.take k E) H dm t1 t2 k (ids k) (tsub q k) (hv q k) (hv q k) (S (bound H dm k)) qk (le_n _)
    ltac:(intros; apply lookup_h; rewrite ids_h; lia) ltac:(intros; apply lookup_h; rewrite tsub_h; lia) ltac:(intros; apply Nat.le_0_l) ltac:(intros; apply Nat.le_0_l) A a b c) as [d _]. lia.
Qed.
Lemma one_f_low f : forall k, q <= k -> tm (one_f st cell same mm f q E k) <= bound H dm k + 3.
Proof.
  induction f as [|f IH]; intros k qk; cbn [one_f]; [apply Nat.le_0_l|]. destruct (lookup E k) as [A|] eqn:l; [|apply Nat.le_0_l].
  assert (go : tm (former (st (mk_st s_nat_beta true q 0)) (nat_head st cell same mm q E k A)
      (sub_extend (ids k) (whisk st cell same mm q E (ids k) (ids k) (fun m => one (var m)) (one_f st cell same mm f q E) A (var k)))) <= bound H dm k + 3).
  { destruct (entry_facts k A l) as (a & b & c & _). rewrite former_h, subx_h, ids_h. pose proof (head_low true k A qk l) as r. cbv iota in r.
    enough (tm (whisk st cell same mm q E (ids k) (ids k) (fun m => one (var m)) (one_f st cell same mm f q E) A (var k)) <= bound H dm k + 3) by lia.
    apply (whisk_low q E H dm low small k); auto; try lia; try (intros; apply lookup_h; rewrite ids_h; lia); [intros; rewrite one_h; apply Nat.le_0_l| |apply Nat.le_0_l].
    intros j qj jk. specialize (IH j qj). unfold bound in *. lia. }
  destruct A; [rewrite one_h; apply Nat.le_0_l|exact go..].
Qed.
Lemma one_at_low k e : q <= k -> k < e -> tm (one_at st cell same mm q E k) <= bound H dm e.
Proof. intros a b. pose proof (one_f_low (S k) k a). unfold one_at, bound in *. lia. Qed.

(* The component of a morphism at an entry *)
Lemma comp_ty_low e A src tgt hm hc n : q <= e -> lookup E e = Some A -> 2 + bound H dm e <= n -> su src <= n -> su tgt <= n ->
  (forall k, q <= k -> k < e -> tm (hm k) <= n) -> (forall k, q <= k -> k < e -> tm (hc k) <= n) ->
  ty (comp_ty st cell same mm q E e A src tgt hm hc) <= n /\ dim (comp_ty st cell same mm q E e A src tgt hm hc) <= S (dim A).
Proof.
  intros qe l room s1 s2 m c. destruct (entry_facts e A l) as (a & b & d & _). unfold comp_ty.
  assert (v : forall s, su s <= n -> tm (subst_tm (var e) s) <= n) by (intros s hs; apply subst_tm_low; [apply Nat.le_0_l|exact hs]).
  destruct (ctype_low q E H dm low small e src tgt hm hc n) with (A := A) as [t1 t2]; auto; try lia; try (intros; now apply lookup_h).
  split; [|cbn [dim]; lia]. rewrite eqv_h, former_h. pose proof (head_low false e A qe l) as r. cbv iota in r.
  assert (w : tm (whisk st cell same mm q E src src (fun k => one (subst_tm (var k) src)) (fun k => subst_tm (one_at st cell same mm q E k) src) A (subst_tm (var e) src)) <= n).
  { apply (whisk_low q E H dm low small e); auto; try lia; try (intros; now apply lookup_h).
    - intros k qk ke. cbv beta. apply subst_tm_low; [|exact s1]. pose proof (one_at_low k e qk ke). lia. }
  assert (p : su (prefix_args q E e src tgt hm hc (whisk st cell same mm q E src src (fun k => one (subst_tm (var k) src)) (fun k => subst_tm (one_at st cell same mm q E k) src) A (subst_tm (var e) src))) <= n)
    by (apply (prefix_low q E H dm low small e); auto; try lia; intros; now apply lookup_h).
  assert (w2 : tm (whisk st cell same mm q E src tgt hm hc A (subst_tm (var e) tgt)) <= n) by (apply (whisk_low q E H dm low small e); auto; try lia; intros; now apply lookup_h).
  apply Nat.max_lub; [exact t1|]. apply Nat.max_lub; [|exact w2]. apply Nat.max_lub; [lia|exact p].
Qed.
Lemma one_sub_low j : su (one_sub st cell same mm q E j) <= bound H dm j.
Proof.
  unfold one_sub. repeat apply sub_steps; [rewrite ids_h; apply Nat.le_0_l|intros; apply Nat.le_0_l|]. intros k i. apply in_seq in i. apply one_at_low; lia.
Qed.
End Closed.
Lemma take_closed (E : Ctx K) j : ctx_in E = true -> ctx_in (Brep.take j E) = true.
Proof. induction E as [|E IH A]; [auto|]. cbn [Brep.take]. destruct (Nat.leb _ _); [auto|]. cbn [ctx_in]. intros h. parts. auto. Qed.
Lemma ncx_low q E H dm j : cx_ E <= H -> dims E <= dm -> ctx_in E = true -> cx_ (ncx st cell same mm q E j) <= bound H dm j.
Proof.
  intros a b c. unfold ncx. destruct (take_low E H dm a b j) as [t1 t2]. apply ctx_steps.
  - assert (z : H <= bound H dm j) by (unfold bound; lia). apply instantiate_low; [lia|rewrite ids_h; lia|lia].
  - intros k i. apply in_seq in i. unfold mor_ty. destruct (lookup (Brep.take j E) k) as [A|] eqn:l; [|apply Nat.le_0_l].
    assert (go : ty (comp_ty st cell same mm q (Brep.take j E) k A (ids j) (tsub q j) (hv q j) (hv q j)) <= bound H dm j).
    { apply (comp_ty_low q (Brep.take j E) H dm t1 t2 (take_closed E j c) k); auto; try lia; try (intros; apply Nat.le_0_l); [unfold bound; lia|rewrite ids_h; lia|rewrite tsub_h; lia]. }
    destruct A; [apply Nat.le_0_l|exact go..].
Qed.

(* The value of a substitution built entry by entry *)
Lemma steps_lookup (g : nat -> nat) (f : nat -> Tm K) m : forall s, (forall k, k < sub_len s -> tm (sub_lookup s k) <= g k) -> (forall k, sub_len s <= k -> k < sub_len s + m -> tm (f k) <= g k) ->
  forall k, tm (sub_lookup (fold_left (fun s j => sub_extend s (f j)) (seq (sub_len s) m) s) k) <= g k.
Proof.
  induction m as [|m IH]; intros s a b k; cbn [seq fold_left].
  - destruct (Nat.lt_ge_cases k (sub_len s)) as [l|l]; [now apply a|]. replace (tm (sub_lookup s k)) with 0; [apply Nat.le_0_l|].
    clear -l. induction s as [|s IH t]; [reflexivity|]. cbn [sub_len sub_lookup] in *. destruct (Nat.eqb_spec k (sub_len s)); [lia|]. apply IH. lia.
  - change (S (sub_len s)) with (sub_len (sub_extend s (f (sub_len s)))). apply IH; cbn [sub_len].
    + intros j lj. cbn [sub_lookup]. destruct (Nat.eqb_spec j (sub_len s)) as [->|]; [apply b; lia|apply a; lia].
    + intros j l1 l2. apply b; lia.
Qed.
Lemma place_low (E G : Ctx K) g s n : su g <= n -> su s <= n -> su (place E G g s) <= n.
Proof.
  intros a b. unfold place. cbv zeta. apply sub_steps; [rewrite ids_h; apply Nat.le_0_l|]. intros j _. apply subst_tm_low; [now apply lookup_h|now rewrite extend_sub_h].
Qed.
Lemma framed_h q E rest G g prem C : framed q E rest = Some (G, g, prem, C) -> cx_ G <= Nat.max (cx_ E) (da rest) /\ su g <= da rest /\ ty C <= da rest /\
  Forall (fun h => high_premise K rk h <= Nat.max (cx_ E) (da rest)) prem.
Proof.
  destruct (high_is bonus cap weight) as (_ & _ & h3 & h4 & _). unfold framed. destruct rest as [|G0 [|] [| | | |g0 [| |C0 [| | | |]| |]]|C0 [| | | |]| |]; try discriminate.
  - destruct (_ && _); [|discriminate]. intros [= <- <- <- <-]. hts. pose proof (take_h (sub_len g0) E). repeat split; try lia. constructor; [|constructor]. cbn [high_premise]. rewrite !h3, h4. lia.
  - intros [= <- <- <- <-]. hts. pose proof (take_h q E). repeat split; try lia; constructor.
Qed.
Lemma rows_need E ps Ar R : (forall T : table K, ok_all K T (given {| premises := is_ctx E :: ps; arity := Ar; result := R |}) -> ctx_in E = true).
Proof. intros T all. inversion all as [|? ? _ more]; subst. inversion more as [|? ? here _]; subst. inversion here; subst. now apply (ctx_scope K T). Qed.

Lemma steps_closed (f : nat -> Ty K) l : forall G : Ctx K, ctx_in (fold_left (fun G j => extend G (f j)) l G) = true -> ctx_in G = true.
Proof. induction l as [|x l IH]; intros G; [auto|]. cbn [fold_left]. intros h. apply IH in h. cbn [ctx_in] in h. now parts. Qed.

(* The heads at one index. [top] bounds what the signature and its morphisms need, [N] is
   the length of the contexts of the index. *)
Definition top (ix : Data K) : nat := 2 * cap + da ix + 9 * (spread ix + tallest ix + 2).
Definition natural_kind (b : st_name) : bool := match s_kind b with s_nat | s_nat_beta => true | _ => false end.
Lemma head_rank b D l d : natural_kind b = false -> rk (st b) (d_ctx D l d) = S (top (d_ctx D l d) + st_position b (spread (d_ctx D l d))).
Proof.
  intros k. unfold rank. rewrite st_bon, st_wei. unfold st_bonus, st_weight, natural_kind in *.
  assert (z : cap + dims D <= top (d_ctx D l d)) by (unfold top; cbn [tallest]; lia). assert (w : da (d_ctx D l d) <= top (d_ctx D l d)) by (unfold top; lia).
  destruct (s_kind b) eqn:e; try discriminate; cbn [size]; fold (top (d_ctx D l d)); lia.
Qed.
Lemma sig_low first q D l d E : structure_sig st cell same mm first q (d_ctx D l d) = Some E -> ctx_in E = true ->
  2 + bound (cx_ E) (dims E) (len E) <= top (d_ctx D l d) /\ len E <= 2 * spread (d_ctx D l d).
Proof.
  unfold structure_sig. destruct l; [|discriminate]. destruct d; try discriminate.
  destruct (signature _ _ _ _ _ _); [|discriminate]. intros [= <-] _. unfold top, bound. cbn [spread tallest]. hts. lia.
Qed.
Section One.
Context (first : bool) (q : nat) (D : Ctx K) (l0 : labels) (d : Data K) (E : Ctx K).
Local Notation ix := (d_ctx D l0 d).
Local Notation N := (spread ix).
Hypothesis closed : ctx_in E = true.
Hypothesis fits : 2 + bound (cx_ E) (dims E) (len E) <= top ix.
Hypothesis short : len E <= 2 * N.
Lemma E_low : cx_ E <= top ix. Proof. unfold bound in fits. lia. Qed.
Lemma head_h k i s n : (match k with s_nat | s_nat_beta => False | _ => True end) -> S (top ix + st_position (mk_st k first q i) N) <= n -> su s <= n -> tm (at_head st k first q i ix s) <= n.
Proof. intros a b c. unfold at_head. rewrite former_h, head_rank by (now destruct k). lia. Qed.
Lemma gen_term_low j : tm (gen_term st first q ix E j) <= S (top ix + 1 + j).
Proof.
  unfold gen_term. destruct (lookup E j) as [[]|]; (apply head_h; [exact I| |rewrite ids_h; lia]); cbn [st_position s_kind s_i]; lia.
Qed.
Lemma gens_low : su (gen_sub st first q ix E) <= S (top ix + 1 + 2 * N).
Proof. unfold gen_sub. apply sub_steps; [rewrite ids_h; lia|]. intros j i. apply in_seq in i. pose proof (gen_term_low j). lia. Qed.
Lemma gens_lookup k : tm (sub_lookup (gen_sub st first q ix E) k) <= S (top ix + 1 + k).
Proof.
  unfold gen_sub. replace (seq q (len E - q)) with (seq (sub_len (ids (K := K) q)) (len E - q)) by (now rewrite ids_len). apply (steps_lookup (fun k => S (top ix + 1 + k))).
  - intros j _. eapply Nat.le_trans; [apply lookup_h; rewrite ids_h; apply Nat.le_0_l|]. apply Nat.le_0_l.
  - intros j _ _. apply gen_term_low.
Qed.
Lemma gen_result i A : lookup E i = Some A -> ty (subst_ty A (gen_sub st first q ix E)) <= S (top ix + i).
Proof.
  intros l. pose proof (entry_scope E i closed) as inside. unfold entry in inside. rewrite l in inside. pose proof (lookup_h_ty E i A l) as [h _]. pose proof E_low.
  apply (proj1 (subst_in i (gen_sub st first q ix E) (S (top ix + i)) ltac:(intros k ki; pose proof (gens_lookup k); lia))); [exact inside|lia].
Qed.
(* The cell of the lift at the entry i of E₁, which is E or the part of E before its data *)
Lemma lift_cell_low (E1 : Ctx K) i A m : ctx_in E1 = true -> 2 + bound (cx_ E1) (dims E1) (len E1) <= top ix -> q <= i -> lookup E1 i = Some A ->
  let lift k := at_head st s_lift first q k ix (ids m) in let lcell k := at_head st s_lift_cell first q k ix (ids m) in let gs := gen_sub st first q ix E in
  forall m1, ty (comp_ty st cell same mm q E1 i A gs (ids m1) lift lcell) <= S (top ix + 2 + 2 * N + i) /\ ty (comp_ty st cell same mm q E1 i A (ids m1) gs lift lcell) <= S (top ix + 2 + 2 * N + i).
Proof.
  intros c f qi l lift lcell gs m1. pose proof (lookup_below _ _ _ l) as il. pose proof gens_low as g. fold gs in g.
  assert (r : 2 + bound (cx_ E1) (dims E1) i <= S (top ix + 2 + 2 * N + i)) by (unfold bound in *; lia).
  assert (a : forall k, q <= k -> k < i -> tm (lift k) <= S (top ix + 2 + 2 * N + i)) by (intros; apply head_h; [exact I| |rewrite ids_h; lia]; cbn [st_position s_kind s_i]; lia).
  assert (b : forall k, q <= k -> k < i -> tm (lcell k) <= S (top ix + 2 + 2 * N + i)) by (intros; apply head_h; [exact I| |rewrite ids_h; lia]; cbn [st_position s_kind s_i]; lia).
  split; apply (comp_ty_low q E1 (cx_ E1) (dims E1) (le_n _) (le_n _) c i A); auto; try (rewrite ids_h; lia); lia.
Qed.
Lemma ucx_low n0 : n0 <= len E -> cx_ (ucx_d st cell same mm first q ix E n0) <= S (top ix + 1 + 2 * N).
Proof.
  intros le. pose proof gens_low as g. pose proof E_low. unfold ucx_d. apply ctx_steps; [lia|]. intros k i. apply in_seq in i. destruct (lookup E k) as [A|] eqn:l; [|apply Nat.le_0_l].
  assert (go : forall s t, su s <= S (top ix + 1 + 2 * N) -> su t <= S (top ix + 1 + 2 * N) -> ty (comp_ty st cell same mm q E k A s t (uh E q) (uh E q)) <= S (top ix + 1 + 2 * N)).
  { intros s t a b. apply (comp_ty_low q E (cx_ E) (dims E) (le_n _) (le_n _) closed k A); auto; try (intros; apply Nat.le_0_l); [lia|]. unfold bound in *. lia. }
  assert (go' : ty (if first then comp_ty st cell same mm q E k A (gen_sub st first q ix E) (ids (len E)) (uh E q) (uh E q) else comp_ty st cell same mm q E k A (ids (len E)) (gen_sub st first q ix E) (uh E q) (uh E q)) <= S (top ix + 1 + 2 * N))
    by (destruct first; apply go; try exact g; rewrite ids_h; lia).
  destruct A; [|exact go'..]. assert (u : tm (at_head st s_form first q k ix (ids q)) <= S (top ix + 1 + 2 * N)) by (apply head_h; [exact I| |rewrite ids_h; lia]; cbn [st_position s_kind]; lia).
  destruct first; rewrite arr_h, star_h, var_h; lia.
Qed.
Lemma lifts_low n0 : n0 <= len E -> su (lift_sub_d st first q ix E n0) <= S (top ix + 3 + 4 * N).
Proof.
  intros le. unfold lift_sub_d. apply sub_steps; [rewrite ids_h; lia|]. intros k i. apply in_seq in i.
  destruct (lookup E k) as [[]|]; (apply head_h; [exact I| |rewrite ids_h; lia]); cbn [st_position s_kind s_i]; lia.
Qed.
End One.

(* The rows *)
Local Notation falls := (falls_at bonus cap weight).
Lemma falls_below b ix E ps Ar R M : M < rk (st b) ix -> cx_ Ar <= M -> ty R <= M -> cx_ E <= M -> Forall (fun h => high_premise K rk h <= M) ps ->
  falls (st b) ix {| premises := is_ctx E :: ps; arity := Ar; result := R |}.
Proof.
  intros m a b' c d. destruct (high_is bonus cap weight) as (h1 & _ & h3 & _). unfold falls_at. rewrite h1, h3. cbn [arity result premises]. repeat split; try lia.
  constructor; [cbn [high_premise]; rewrite h3; lia|]. revert d. apply Forall_impl. intros. lia.
Qed.
Section Units.
Context (first : bool) (q : nat) (D : Ctx K) (l0 : labels) (d rest rest' : Data K) (E : Ctx K) (n0 : nat).
Hypothesis closed : ctx_in E = true.
Hypothesis fits : 2 + bound (cx_ E) (dims E) (len E) <= top (d_ctx D l0 d).
Hypothesis short : len E <= 2 * spread (d_ctx D l0 d).
Hypothesis part : n0 <= len E.
Hypothesis inner : top (d_ctx D l0 d) <= top (d_ctx D l0 rest) /\ spread d <= spread rest /\ da rest' <= da rest.
Lemma units_fall (beta : bool) G g prem C : framed q E rest' = Some (G, g, prem, C) ->
  let ix := d_ctx D l0 rest in let sx := d_ctx D l0 d in let n := len G + (len E - sub_len g) in let L := place E G g (lift_sub_d st first q sx E n0) in let C1 := subst_ty C L in
  falls (st (mk_st (if beta then s_unit_beta else s_unit) first q 0)) ix
    (if beta then {| premises := is_ctx E :: prem; arity := extend (instantiate G (sub_len g) g E) C1; result := eqv C1 (former (st (mk_st s_unit first q 0)) ix (sub_extend L (var n))) (var n) |}
     else {| premises := is_ctx E :: prem; arity := extend (instantiate G (sub_len g) g (ucx_d st cell same mm first q sx E n0)) C1; result := C |}).
Proof.
  intros f ix sx n L C1. destruct inner as (i1 & i2 & i3). apply framed_h in f as (f1 & f2 & f3 & f4).
  assert (e1 : cx_ E <= top sx) by (unfold sx, bound in *; lia). assert (e2 : da rest <= top ix) by (unfold ix, top; hts; lia).
  assert (e3 : spread sx <= spread ix) by (unfold sx, ix; cbn [spread]; lia). fold sx in i1, short, fits. fold ix in i1.
  assert (l1 : su L <= S (top ix + 3 + 4 * spread ix)).
  { apply place_low; [lia|]. pose proof (lifts_low first q D l0 d E fits short n0 part) as l. fold sx in l. lia. }
  assert (c1 : ty C1 <= S (top ix + 3 + 4 * spread ix)) by (apply subst_ty_low; [lia|exact l1]).
  assert (r : forall k, natural_kind (mk_st k first q 0) = false -> rk (st (mk_st k first q 0)) ix = S (top ix + st_position (mk_st k first q 0) (spread ix))) by (intros; now apply head_rank).
  assert (p : Forall (fun h => high_premise K rk h <= S (top ix + 3 + 4 * spread ix)) prem) by (revert f4; apply Forall_impl; intros; lia).
  destruct beta.
  - apply (falls_below _ _ _ _ _ _ (S (top ix + 4 + 4 * spread ix))); [rewrite r by reflexivity; cbn [st_position s_kind]; lia|..|lia|revert p; apply Forall_impl; intros; lia].
    + rewrite ext_h. apply Nat.max_lub; [apply instantiate_low; lia|lia].
    + rewrite eqv_h, former_h, r, subx_h, !var_h by reflexivity. cbn [st_position s_kind]. lia.
  - apply (falls_below _ _ _ _ _ _ (S (top ix + 3 + 4 * spread ix))); [rewrite r by reflexivity; cbn [st_position s_kind]; lia|..|lia|exact p].
    + rewrite ext_h. apply Nat.max_lub; [|exact c1]. apply instantiate_low; [lia|lia|]. pose proof (ucx_low first q D l0 d E closed fits short n0 part) as u. fold sx in u. lia.
    + lia.
Qed.
End Units.
Lemma naturals_fall (beta : bool) q E rest G g prem C : ctx_in E = true -> framed q E rest = Some (G, g, prem, C) ->
  let ix := d_ctx E [] rest in let n := len G + (len E - sub_len g) in let L := place E G g (one_sub st cell same mm q E (len E)) in let C1 := subst_ty C L in
  falls (st (mk_st (if beta then s_nat_beta else s_nat) true q 0)) ix
    (if beta then {| premises := is_ctx E :: prem; arity := extend (instantiate G (sub_len g) g E) C1; result := eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend L (var n))) (var n) |}
     else {| premises := is_ctx E :: prem; arity := extend (instantiate G (sub_len g) g (ncx st cell same mm q E (len E))) C1; result := C |}).
Proof.
  intros closed f ix n L C1. apply framed_h in f as (f1 & f2 & f3 & f4). set (M := Nat.max (da ix) (bound (cx_ E) (dims E) (len E))).
  assert (r : forall beta : bool, rk (st (mk_st (if beta then s_nat_beta else s_nat) true q 0)) ix = (if beta then 1 else 0) + S M).
  { intros b. unfold rank. rewrite st_bon, st_wei. unfold M, bound, ix. destruct b; unfold st_bonus, st_weight; cbn [s_kind size h_first]; lia. }
  assert (m : cx_ E <= M /\ da rest <= M) by (unfold M, ix; hts; lia). destruct m as [m1 m2].
  assert (l1 : su L <= M) by (apply place_low; [lia|]; pose proof (one_sub_low q E (cx_ E) (dims E) (le_n _) (le_n _) closed (len E)); unfold M; lia).
  assert (c1 : ty C1 <= M) by (apply subst_ty_low; [lia|exact l1]).
  assert (p : Forall (fun h => high_premise K rk h <= M) prem) by (revert f4; apply Forall_impl; intros; lia).
  destruct beta.
  - apply (falls_below _ _ _ _ _ _ (S M)); [rewrite (r true); lia|..|lia|revert p; apply Forall_impl; intros; lia].
    + rewrite ext_h. apply Nat.max_lub; [apply instantiate_low; lia|lia].
    + rewrite eqv_h, former_h, (r false), subx_h, !var_h. lia.
  - apply (falls_below _ _ _ _ _ _ M); [rewrite (r false); lia|..|lia|exact p].
    + rewrite ext_h. apply Nat.max_lub; [|exact c1]. apply instantiate_low; [lia|lia|]. pose proof (ncx_low q E (cx_ E) (dims E) (len E) (le_n _) (le_n _) closed). unfold M. lia.
    + lia.
Qed.
Theorem structures_fall (T : table K) b ix r : st_rows st cell same mm b ix = Some r -> ok_all K T (given r) -> falls (st b) ix r.
Proof.
  destruct b as [k first q i]. unfold st_rows. cbn [s_kind s_first s_q s_i].
  assert (simple : forall D l0 d E Ar R M, ix = d_ctx D l0 d -> structure_sig st cell same mm first q ix = Some E -> natural_kind (mk_st k first q i) = false ->
    M <= st_position (mk_st k first q i) (spread ix) ->
    (ctx_in E = true -> 2 + bound (cx_ E) (dims E) (len E) <= top (d_ctx D l0 d) -> len E <= 2 * spread (d_ctx D l0 d) -> cx_ Ar <= top ix + M /\ ty R <= top ix + M) ->
    ok_all K T (given {| premises := [is_ctx E]; arity := Ar; result := R |}) -> falls (st (mk_st k first q i)) ix {| premises := [is_ctx E]; arity := Ar; result := R |}).
  { intros D l0 d E Ar R M -> sg nk m go all. apply rows_need in all as c. destruct (sig_low _ _ _ _ _ _ sg c) as [s1 s2]. destruct (go c s1 s2) as [g1 g2].
    apply (falls_below _ _ _ _ _ _ (top (d_ctx D l0 d) + M)); [rewrite head_rank by exact nk; lia|exact g1|exact g2|unfold bound in s1; lia|constructor]. }
  destruct k.
  - destruct (structure_sig _ _ _ _ _ _ ix) as [E|] eqn:sg; [|discriminate]. destruct (sort_entry q E i); [|discriminate]. intros [= <-].
    destruct ix as [|D l0 d| | |]; try discriminate. apply (simple D l0 d E _ _ 0 eq_refl eq_refl eq_refl (Nat.le_0_l _)). intros _ s1 _. pose proof (take_h q E). split; [unfold bound in s1; lia|apply Nat.le_0_l].
  - destruct (structure_sig _ _ _ _ _ _ ix) as [E|] eqn:sg; [|discriminate]. destruct (lookup E i) as [A|] eqn:l; [|discriminate]. destruct (op_entry q E i); [|discriminate]. intros [= <-].
    destruct ix as [|D l0 d| | |]; try discriminate. apply (simple D l0 d E _ _ (S i) eq_refl eq_refl eq_refl (le_n _)). intros c s1 s2. pose proof (take_h q E). split; [unfold bound in s1; lia|].
    pose proof (gen_result first q D l0 d E c s1 s2 i A l). lia.
  - destruct (structure_sig _ _ _ _ _ _ ix) as [E|] eqn:sg; [|discriminate]. destruct (sort_entry q E i); [|discriminate]. intros [= <-].
    destruct ix as [|D l0 d| | |]; try discriminate. apply (simple D l0 d E _ _ 1 eq_refl eq_refl eq_refl ltac:(cbn; lia)). intros c s1 s2. split; [unfold bound in s1; lia|].
    assert (u : tm (at_head st s_form first q i (d_ctx D l0 d) (ids q)) <= S (top (d_ctx D l0 d))) by (apply (head_h first q D l0 d E); auto; [cbn [st_position s_kind]; lia|rewrite ids_h; lia]).
    destruct first; rewrite arr_h, star_h, var_h; lia.
  - destruct (structure_sig _ _ _ _ _ _ ix) as [E|] eqn:sg; [|discriminate]. destruct (lookup E i) as [A|] eqn:l; [|discriminate]. destruct (op_entry q E i) eqn:op; [|discriminate]. intros [= <-].
    unfold op_entry in op. apply andb_true_iff in op as [qi _]. apply Nat.leb_le in qi.
    destruct ix as [|D l0 d| | |]; try discriminate. apply (simple D l0 d E _ _ (3 + 2 * spread (d_ctx D l0 d) + i) eq_refl eq_refl eq_refl (le_n _)). intros c s1 s2. split; [unfold bound in s1; lia|].
    pose proof (lift_cell_low first q D l0 d E s1 s2 E i A (len E) c s1 qi l (len E)) as x. cbv zeta in x. destruct x as [x y]. destruct first; lia.
  - destruct ix as [|E0 [|] rest| | |]; try discriminate. cbv beta iota zeta.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] d_nil)) as [E|] eqn:sg; [|discriminate]. destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:f; [|discriminate]. destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros found all. cbv beta iota zeta in found. injection found as <-.
    apply rows_need in all as c. destruct (sig_low _ _ _ _ _ _ sg c) as [s1 s2]. exact (units_fall first q E0 [] d_nil rest rest E (len E) c s1 s2 (le_n _) ltac:(unfold top; cbn [spread tallest]; hts; lia) false G g prem C f).
  - destruct ix as [|E [|] rest| | |]; try discriminate. destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:f; [|discriminate]. destruct (_ && _) eqn:ok; [|discriminate]. intros found all. cbv beta iota zeta in found. injection found as <-.
    rewrite !andb_true_iff in ok. destruct ok as (_ & _ & i0 & ->). apply Nat.eqb_eq in i0 as ->. apply rows_need in all as c. exact (naturals_fall false q E rest G g prem C c f).
  - destruct ix as [|E [|] rest| | |]; try discriminate. destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:f; [|discriminate]. destruct (_ && _) eqn:ok; [|discriminate]. intros found all. cbv beta iota zeta in found. injection found as <-.
    rewrite !andb_true_iff in ok. destruct ok as (_ & _ & i0 & ->). apply Nat.eqb_eq in i0 as ->. apply rows_need in all as c. exact (naturals_fall true q E rest G g prem C c f).
  - destruct ix as [|E0 [|] rest| | |]; try discriminate. cbv beta iota zeta.
    destruct (structure_sig st cell same mm first q (d_ctx E0 [] d_nil)) as [E|] eqn:sg; [|discriminate]. destruct (framed q E rest) as [[[[G g] prem] C]|] eqn:f; [|discriminate]. destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros found all. cbv beta iota zeta in found. injection found as <-.
    apply rows_need in all as c. destruct (sig_low _ _ _ _ _ _ sg c) as [s1 s2]. exact (units_fall first q E0 [] d_nil rest rest E (len E) c s1 s2 (le_n _) ltac:(unfold top; cbn [spread tallest]; hts; lia) true G g prem C f).
Qed.

(* The rows with data at the carriers *)
Lemma app_h E0 D : cx_ (app_ctx E0 D) = Nat.max (cx_ E0) (cx_ D) /\ dims (app_ctx E0 D) = Nat.max (dims E0) (dims D) /\ len (app_ctx E0 D) = len E0 + len D /\
  (ctx_in (app_ctx E0 D) = true -> ctx_in E0 = true).
Proof.
  induction D as [|D (a & b & c & d) A]; cbn [app_ctx dims len ctx_in]; hts; [repeat split; auto; lia|]. repeat split; try lia. intros h. parts. auto.
Qed.
Lemma data_fits E0 D rest : let ix := d_ctx E0 [] (d_ctx D [] rest) in let E := app_ctx E0 D in
  2 + bound (cx_ E) (dims E) (len E) <= top ix /\ 2 + bound (cx_ E0) (dims E0) (len E0) <= top ix /\ len E <= 2 * spread ix /\ len E0 <= len E.
Proof. cbv zeta. destruct (app_h E0 D) as (a & b & c & _). rewrite a, b, c. unfold top, bound. cbn [spread tallest]. hts. lia. Qed.
Theorem graded_fall (T : table K) b ix r : grpd_rows st cell same mm b ix = Some r -> ok_all K T (given r) -> falls (st b) ix r.
Proof.
  intros found all. unfold grpd_rows in found.
  destruct ix as [|E0 [|] [|D [|] rest| | |]| | |]; try exact (structures_fall T b _ r found all).
  assert (units : forall G g prem C (beta : bool), framed (s_q b) (app_ctx E0 D) rest = Some (G, g, prem, C) -> ctx_in (app_ctx E0 D) = true -> _) by
    (intros G g prem C beta f c; destruct (data_fits E0 D rest) as (f1 & f2 & f3 & f4); destruct (data_fits E0 D d_nil) as (h1 & h2 & h3 & h4);
     exact (units_fall (s_first b) (s_q b) E0 [] (d_ctx D [] d_nil) (d_ctx D [] rest) rest (app_ctx E0 D) (len E0) c h1 h3 h4
       ltac:(unfold top; cbn [spread tallest]; hts; lia) beta G g prem C f)).
  destruct b as [k first q i]. cbn [s_kind s_first s_q s_i] in *.
  assert (unit_row : (match framed q (app_ctx E0 D) rest with
            | Some (G, g, prem, C) =>
                if Nat.eqb i 0 then
                  let E := app_ctx E0 D in let sx := d_ctx E0 [] (d_ctx D [] d_nil) in
                  let L := place E G g (lift_sub_d st first q sx E (len E0)) in let C1 := subst_ty C L in
                  match k with
                  | s_unit => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx_d st cell same mm first q sx E (len E0))) C1) C)
                  | s_unit_beta => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) C1)
                                 (eqv C1 (former (st (mk_st s_unit first q 0)) (d_ctx E0 [] (d_ctx D [] rest)) (sub_extend L (var (len G + (len E - sub_len g))))) (var (len G + (len E - sub_len g)))))
                  | _ => None
                  end
                else None
            | None => None end) = Some r -> falls (st (mk_st k first q i)) (d_ctx E0 [] (d_ctx D [] rest)) r).
  { clear found. destruct (framed q (app_ctx E0 D) rest) as [[[[G g] prem] C]|] eqn:f; [|discriminate]. destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. cbv beta iota zeta.
    destruct k; try discriminate; intros [= <-]; apply rows_need in all as c; [exact (units G g prem C false eq_refl c)|exact (units G g prem C true eq_refl c)]. }
  clear units.
  assert (kinds : rest = d_nil -> k <> s_unit -> k <> s_unit_beta -> falls (st (mk_st k first q i)) (d_ctx E0 [] (d_ctx D [] rest)) r).
  { clear unit_row. intros -> _ _. set (ix := d_ctx E0 [] (d_ctx D [] d_nil)) in *. set (E := app_ctx E0 D) in *. destruct (data_ok _ _ _ _ _ _ _ _); [|discriminate].
    destruct (data_fits E0 D d_nil) as (f1 & f2 & f3 & f4). fold ix E in f1, f2, f3, f4.
    assert (rk_ : natural_kind (mk_st k first q i) = false -> rk (st (mk_st k first q i)) ix = S (top ix + st_position (mk_st k first q i) (spread ix))) by apply head_rank.
    cbv zeta in found. destruct k; try discriminate found; specialize (rk_ eq_refl); cbn [st_position s_kind s_i] in rk_.
    - destruct (sort_entry q E0 i); [|discriminate]. injection found as <-. pose proof (take_h q E).
      apply (falls_below _ _ _ _ _ _ (top ix)); [lia|unfold bound in f1; lia|apply Nat.le_0_l|unfold bound in f1; lia|constructor].
    - destruct (lookup E i) as [A|] eqn:l; [|discriminate]. destruct (op_entry q E i); [|discriminate]. injection found as <-. apply rows_need in all as c. pose proof (take_h q E).
      pose proof (gen_result first q E0 [] (d_ctx D [] d_nil) E c f1 f3 i A l) as g. fold ix in g.
      apply (falls_below _ _ _ _ _ _ (S (top ix + i))); [lia|unfold bound in f1; lia|exact g|unfold bound in f1; lia|constructor].
    - destruct (sort_entry q E0 i); [|discriminate]. injection found as <-.
      assert (u : tm (at_head st s_form first q i ix (ids q)) <= S (top ix)) by (apply (head_h first q E0 [] (d_ctx D [] d_nil) E); auto; [fold ix; cbn [st_position s_kind]; lia|rewrite ids_h; lia]).
      apply (falls_below _ _ _ _ _ _ (S (top ix))); [lia|unfold bound in f1; lia| |unfold bound in f1; lia|constructor]. destruct first; rewrite arr_h, star_h, var_h; lia.
    - destruct (lookup E0 i) as [A|] eqn:l; [|discriminate]. destruct (op_entry q E0 i) eqn:op; [|discriminate]. injection found as <-. apply rows_need in all as c.
      unfold op_entry in op. apply andb_true_iff in op as [qi _]. apply Nat.leb_le in qi. pose proof (proj2 (proj2 (proj2 (app_h E0 D))) c) as c0.
      pose proof (lift_cell_low first q E0 [] (d_ctx D [] d_nil) E f1 f3 E0 i A (len E) c0 f2 qi l (len E0)) as x. fold ix in x. cbv zeta in x. destruct x as [x y].
      apply (falls_below _ _ _ _ _ _ (S (top ix + 2 + 2 * spread ix + i))); [lia|unfold bound in f1; lia| |unfold bound in f1; lia|constructor]. destruct first; assumption. }
  destruct rest as [|G1 l1 rest1|A1 rest1|t1 rest1|s1 rest1]; [| | | |exact (structures_fall T _ _ r found all)];
    (destruct (data_ok _ _ _ _ _ _ _ _); [|discriminate found]); destruct k; try discriminate found; try (apply unit_row; exact found); apply kinds; congruence.
Qed.
End Heights.
