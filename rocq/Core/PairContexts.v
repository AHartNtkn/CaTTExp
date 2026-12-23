(* The contraction of a context that is built from pairs.

   Start from an object, and repeat: for a type X and a term a : X, add a cell y : X, and
   then a cell a → y or a ≡ y. Disks are built like this, and so are two disks glued along a cell,
   with → and ≡ mixed. Every pair with ≡ goes in the contraction, and κ sends it to
   a, refl_a. Every other pair stays. So Γ₀ is built from the pairs that stay
   ([contraction_pairs]), and a coherence over such a context is typed as soon as the
   side condition holds for A[κ] over Γ₀ ([pairs_coherence]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractOrder Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.Eliminate Core.ContractComplete Core.ArrowLaws Core.InductionEvery.
Import ListNotations.

Section Pairs.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis plain : plain_reads cell T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation refl_ := (refl_ cell).

Inductive pairs : Ctx K -> Ctx K -> Sub K -> Type :=
| pair_point : pairs (extend empty star) (extend empty star) (ids 1)
| pair_arrow D G k X a : pairs D G k -> ok_ty D X -> ok_tm D a X -> has_arrows X = true ->
    pairs (extend (extend D X) (arr X a (var (len D)))) (extend (extend G (subst_ty X k)) (arr (subst_ty X k) (subst_tm a k) (var (len G))))
      (sub_extend (sub_extend k (var (len G))) (var (S (len G))))
| pair_cell D G k X a : pairs D G k -> ok_ty D X -> ok_tm D a X -> last_gaps X = true ->
    pairs (extend (extend D X) (eqv X a (var (len D)))) G (sub_extend (sub_extend k (subst_tm a k)) (refl_ (subst_ty X k) (subst_tm a k))).

(* ** Typing *)
Lemma low_ty (D : Ctx K) (k : Sub K) p q A : sub_len k = len D -> ty_in (len D) A = true -> subst_ty A (sub_extend (sub_extend k p) q) = subst_ty A k.
Proof. intros L h. rewrite !(proj1 unused); cbn [sub_len]; rewrite ?L; auto. exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ h). Qed.
Lemma low_tm (D : Ctx K) (k : Sub K) p q t : sub_len k = len D -> tm_in (len D) t = true -> subst_tm t (sub_extend (sub_extend k p) q) = subst_tm t k.
Proof. intros L h. rewrite !(proj1 (proj2 unused)); cbn [sub_len]; rewrite ?L; auto. exact (proj1 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ h). Qed.
Lemma pair_sub H D k X p q B : ok_sub H k D -> ok_ctx D -> ok_ty D X -> ok_tm H p (subst_ty X k) -> ok_tm H q (subst_ty B (sub_extend k p)) -> ok_sub H (sub_extend (sub_extend k p) q) (extend (extend D X) B).
Proof. intros. constructor; [now constructor|assumption]. Qed.
Lemma pairs_typed D G k : pairs D G k -> ok_ctx D * ok_ctx G * ok_sub G k D.
Proof.
  induction 1 as [|D G k X a _ [[wD wG] dk] dX da h|D G k X a _ [[wD wG] dk] dX da lX].
  - assert (w : ok_ctx (extend empty star)) by (repeat constructor). repeat split; auto. exact (ids_into K T _ _ (fun _ _ h => h) w).
  - assert (iD : ctx_in D = true) by exact (ctx_scope K T D wD). pose proof (ty_subst K T _ _ _ dk iD _ dX) as X'. pose proof (tm_subst K T _ _ _ dk iD _ _ da) as a'.
    assert (one : forall P (Y : Ty K) b, ok_ctx P -> ok_ty P Y -> ok_tm P b Y -> has_arrows Y = true -> ok_ctx (extend P Y) * ok_ctx (extend (extend P Y) (arr Y b (var (len P))))).
    { intros P Y b wP dY db hY. assert (w : ok_ctx (extend P Y)) by now constructor. split; [exact w|]. constructor; [exact w|]. constructor; [exact hY|now apply wk_ty|now apply wk_tm|constructor; apply lookup_last]. }
    assert (h' : has_arrows (subst_ty X k) = true) by now rewrite has_arrows_subst.
    destruct (one _ _ _ wD dX da h) as [_ w1]. destruct (one _ _ _ wG X' a' h') as [w w2]. repeat split; [exact w1|exact w2|].
    pose proof (sub_length T _ _ _ dk) as L. apply pair_sub; auto.
    + apply wk_sub_any; [exact w|exact wD|]. now apply wk_sub_any.
    + apply wk_tm; [exact w|]. apply last_ok.
    + cbn [subst_ty subst_tm]. rewrite (proj1 unused), (proj1 (proj2 unused)), sub_last by (rewrite ?L; first [exact (ty_scope K T _ _ dX)|exact (tm_scope K T _ _ _ da)|reflexivity|auto]). exact (last_ok T (extend G (subst_ty X k)) _).
  - assert (iD : ctx_in D = true) by exact (ctx_scope K T D wD). pose proof (ty_subst K T _ _ _ dk iD _ dX) as X'. pose proof (tm_subst K T _ _ _ dk iD _ _ da) as a'.
    assert (w : ok_ctx (extend D X)) by now constructor. pose proof (sub_length T _ _ _ dk) as L. repeat split; [|exact wG|].
    + constructor; [exact w|]. constructor; [now apply wk_ty|now apply wk_tm|constructor; apply lookup_last].
    + apply pair_sub; auto. cbn [subst_ty subst_tm]. rewrite (proj1 unused), (proj1 (proj2 unused)), sub_last by (rewrite ?L; first [exact (ty_scope K T _ _ dX)|exact (tm_scope K T _ _ _ da)|reflexivity|auto]).
      apply (refl_ok cell T); auto. now rewrite last_subst.
Qed.

(* ** The contraction *)
(* An elimination, one entry later *)
Lemma later D B s hs : ctx_in D = true -> eliminates cell D s hs -> eliminates cell (extend D B) (sub_extend s (var (len D))) hs.
Proof.
  intros iD. induction 1 as [|s hs c A a b p q y e IH at_ ends kc py ne yq cq cB]; [exact (starts cell (extend D B))|].
  destruct (elim_scope cell D iD s hs e) as [L [vs _]]. destruct (cell_scope D iD _ _ _ _ at_) as (lc & sA & _). destruct (ends_scope D iD _ _ _ _ _ _ at_ ends) as [sp sq].
  assert (sY : ty_in (len D) (subst_ty A s) = true) by now apply (elim_in cell D iD s hs e). assert (sU : tm_in (len D) (subst_tm q s) = true) by now apply (elim_in cell D iD s hs e).
  assert (ly : y < len D).
  { assert (h : In y (tm_vars (subst_tm p s))) by (rewrite py; now left). assert (sP : tm_in (len D) (subst_tm p s) = true) by now apply (elim_in cell D iD s hs e). now apply (proj1 (in_scope _ _) sP). }
  assert (eA : subst_ty A (sub_extend s (var (len D))) = subst_ty A s) by (apply (proj1 unused); now rewrite L).
  assert (eq_ : subst_tm q (sub_extend s (var (len D))) = subst_tm q s) by (apply (proj1 (proj2 unused)); now rewrite L).
  assert (ep : subst_tm p (sub_extend s (var (len D))) = subst_tm p s) by (apply (proj1 (proj2 unused)); now rewrite L).
  replace (sub_extend (compose s (step refl_ (len D) y c (subst_ty A s) (subst_tm q s))) (var (len D))) with
    (compose (sub_extend s (var (len D))) (step refl_ (len (extend D B)) y c (subst_ty A (sub_extend s (var (len D)))) (subst_tm q (sub_extend s (var (len D)))))).
  - apply (steps cell (extend D B) _ hs c A a b p q y); rewrite ?eA, ?eq_, ?ep; auto; [now apply lookup_up|]. rewrite snoc_old by lia. exact kc.
  - rewrite eA, eq_. cbn [compose subst_tm]. cbn [len]. f_equal.
    + apply sub_ext; rewrite !compose_len; [reflexivity|]. intros i lt. rewrite !compose_at by exact lt. apply (proj1 (proj2 agree)). intros j h.
      destruct (vs i j ltac:(lia) h) as [lj _]. unfold step. rewrite !put_at by lia. destruct (Nat.eqb j c); [|reflexivity]. f_equal.
      apply (proj1 agree). intros m hm. now rewrite !lookup_set by lia.
    + unfold step. rewrite put_at by lia. now rewrite !eq_no by lia.
Qed.

(* Names go down: a variable is sent to an earlier one or stays *)
Definition down (D : Ctx K) (s : Sub K) := forall i x, i < len D -> sub_lookup s i = var x -> x <= i.
Definition names (m : nat) xs : Sub K := arguments (map (fun i => var (index_in i xs)) (seq 0 m)).
Lemma names_at m xs j : j < m -> sub_lookup (names m xs) j = var (index_in j xs).
Proof. intros lt. unfold names. now rewrite lookup_list. Qed.
Lemma index_old x xs ys : In x xs -> index_in x (xs ++ ys) = index_in x xs.
Proof. induction xs as [|z xs IH]; [intros []|]. cbn [app index_in]. destruct (Nat.eqb_spec z x); [reflexivity|]. intros [e|h]; [contradiction|]. now rewrite IH. Qed.
Lemma index_new x xs ys : ~ In x xs -> index_in x (xs ++ ys) = length xs + index_in x ys.
Proof. induction xs as [|z xs IH]; [reflexivity|]. cbn [app index_in length In]. intros no. destruct (Nat.eqb_spec z x); [tauto|]. rewrite IH by tauto. reflexivity. Qed.
Lemma left_more D B (s : Sub K) t : sub_len s = len D -> left_over (extend D B) (sub_extend s t) = left_over D s ++ (if match t with var y => Nat.eqb y (len D) | _ => false end then [len D] else []).
Proof.
  intros L. unfold left_over. cbn [len]. rewrite seq_S, filter_app. f_equal.
  - apply filter_ext_in. intros x h. apply in_seq in h. unfold is_left. now rewrite snoc_old by lia.
  - cbn [filter Nat.add]. unfold is_left. now rewrite snoc_last by now rewrite L.
Qed.
Lemma left_in D (s : Sub K) x : In x (left_over D s) <-> x < len D /\ is_left s x = true.
Proof. unfold left_over. rewrite filter_In, in_seq. intuition lia. Qed.
Lemma entry_old (D : Ctx K) X B x : x < len D -> entry (extend (extend D X) B) x = entry D x.
Proof. intros lt. unfold entry. now rewrite !lookup_down by (cbn [len]; lia). Qed.
Lemma entry_in (D : Ctx K) x : ctx_in D = true -> x < len D -> ty_in (len D) (entry D x) = true.
Proof. intros iD lt. unfold entry. destruct (lookup D x) eqn:e; [eapply lookup_scope; eauto|reflexivity]. Qed.

Record contracted (D G : Ctx K) (k s : Sub K) : Prop := {
  c_steps : exists hs, eliminates cell D s hs; c_none : no_cell D s; c_down : down D s;
  c_names : compose s (names (len D) (left_over D s)) = k;
  c_left : context (map (fun x => subst_ty (entry D x) k) (left_over D s)) = G }.
Lemma contracts D G k : pairs D G k -> exists s, contracted D G k s.
Proof.
  induction 1 as [|D G k X a p [s [[hs e] no dn nm lf]] dX da h|D G k X a p [s [[hs e] no dn nm lf]] dX da h lX].
  - exists (ids 1). constructor.
    + exists []. exact (starts cell (extend empty star)).
    + intros c (B & b & b' & at_ & _). cbn [lookup len] in at_. now destruct (Nat.eqb c 0).
    + intros i x _. rewrite ids_lookup. intros [= ->]. lia.
    + reflexivity.
    + reflexivity.
  - destruct (pairs_typed _ _ _ p) as [[wD wG] dk]. pose proof (ctx_scope K T D wD) as iD. destruct (elim_scope cell D iD s hs e) as [L [vs _]].
    pose proof (ty_scope K T _ _ dX) as sX. pose proof (tm_scope K T _ _ _ da) as sa. pose proof (sub_length T _ _ _ dk) as Lk.
    set (n := len D) in *. set (B := arr X a (var n)). set (D' := extend (extend D X) B). set (s2 := sub_extend (sub_extend s (var n)) (var (S n))).
    assert (iX : ctx_in (extend D X) = true) by (cbn [ctx_in]; fold n; now rewrite iD, sX).
    assert (lo : left_over D' s2 = left_over D s ++ [n; S n]).
    { unfold D', s2. rewrite left_more by (cbn [sub_len len]; lia). rewrite left_more by exact L. cbn [len]. fold n. rewrite !Nat.eqb_refl, <- app_assoc. reflexivity. }
    assert (len_ : length (left_over D s) = len G) by (now rewrite <- lf, context_len, length_map).
    assert (nin : forall x, n <= x -> ~ In x (left_over D s)) by (intros x le i; apply left_in in i; fold n in i; lia).
    exists s2. constructor.
    + exists hs. exact (later (extend D X) B _ hs iX (later D X s hs iD e)).
    + intros c (Y & b & b' & at_ & k_). unfold D', B, s2 in *. cbn [lookup len] in at_. fold n in at_. destruct (Nat.eqb_spec c (S n)) as [->|ne]; [discriminate|]. destruct (Nat.eqb_spec c n) as [->|ne'].
      * injection at_ as ->. discriminate.
      * pose proof (lookup_below _ _ _ at_) as lt. fold n in lt. apply (no c). exists Y, b, b'. split; [exact at_|]. rewrite !snoc_old in k_ by (cbn [sub_len]; lia). exact k_.
    + intros i x lt. unfold s2. cbn [D' len] in lt. unfold D' in lt. cbn [len] in lt. fold n in lt. destruct (Nat.eq_dec i (S n)) as [->|ne]; [rewrite snoc_last by (cbn [sub_len]; lia); intros [= <-]; lia|].
      rewrite snoc_old by (cbn [sub_len]; lia). destruct (Nat.eq_dec i n) as [->|ne']; [rewrite snoc_last by lia; intros [= <-]; lia|]. rewrite snoc_old by lia. apply dn. fold n. lia.
    + rewrite lo. unfold s2. cbn [compose subst_tm]. unfold D'. cbn [len]. fold n. rewrite !names_at by lia. rewrite !index_new by (apply nin; lia). rewrite len_. cbn [index_in]. rewrite !Nat.eqb_refl, eq_no by lia.
      rewrite Nat.add_0_r, Nat.add_1_r. f_equal. f_equal. rewrite <- nm. apply sub_ext; rewrite !compose_len; [reflexivity|]. intros i lt. rewrite !compose_at by exact lt. apply (proj1 (proj2 agree)). intros j h'.
      destruct (vs i j ltac:(fold n; lia) h') as [lj kj]. fold n in lj. rewrite !names_at by lia. f_equal. apply index_old, left_in. split; [exact lj|now apply is_left_ok].
    + rewrite lo, map_app. cbn [map]. change [?x; ?y] with ([x] ++ [y]). rewrite app_assoc, !context_snoc. f_equal; [f_equal|].
      * transitivity (context (map (fun x => subst_ty (entry D x) k) (left_over D s))); [|exact lf]. f_equal. apply map_ext_in. intros x i. apply left_in in i as [lx _]. unfold D'. rewrite entry_old by exact lx. apply (low_ty D); [exact Lk|now apply entry_in].
      * unfold D', entry. rewrite lookup_down by (cbn [len]; fold n; lia). rewrite (lookup_top D X : lookup (extend D X) n = _). now apply (low_ty D).
      * unfold D', entry. rewrite (lookup_top (extend D X) B : lookup _ (S n) = _). unfold B. cbn [subst_ty subst_tm]. rewrite (low_ty D), (low_tm D) by assumption. f_equal. rewrite snoc_old, snoc_last by (cbn [sub_len]; lia). reflexivity.
  - destruct (pairs_typed _ _ _ p) as [[wD wG] dk]. pose proof (ctx_scope K T D wD) as iD. destruct (elim_scope cell D iD s hs e) as [L [vs _]].
    pose proof (ty_scope K T _ _ dX) as sX. pose proof (tm_scope K T _ _ _ da) as sa. pose proof (sub_length T _ _ _ dk) as Lk.
    set (n := len D) in *. set (B := eqv X a (var n)). set (D' := extend (extend D X) B). set (u := subst_tm a s). set (Y := subst_ty X s). set (s2 := sub_extend (sub_extend s u) (refl_ Y u)).
    assert (iX : ctx_in (extend D X) = true) by (cbn [ctx_in]; fold n; now rewrite iD, sX).
    assert (su : tm_in n u = true) by now apply (elim_in cell D iD s hs e). assert (sY : ty_in n Y = true) by now apply (elim_in cell D iD s hs e).
    assert (below : forall x, In x (tm_vars u) -> x < n) by (apply in_scope; exact su).
    assert (belowY : forall x, In x (ty_vars Y) -> x < n) by (pose proof (proj1 (proj1 vars_below _ _) sY) as f; now rewrite Forall_forall in f).
    assert (lo : left_over D' s2 = left_over D s).
    { unfold D', s2. rewrite left_more by (cbn [sub_len len]; lia). rewrite left_more by exact L. pose proof (refl_no_var cell Y u) as nv. destruct (refl_ Y u); [discriminate|..]; rewrite app_nil_r;
        (destruct u as [y| |]; [|now rewrite app_nil_r..]; rewrite eq_no by (specialize (below y (or_introl eq_refl)); fold n; lia); now rewrite app_nil_r). }
    exists s2. constructor.
    + exists (S n :: hs). pose proof (later (extend D X) B _ hs iX (later D X s hs iD e)) as e2. cbn [len] in e2. fold n in e2.
      assert (at_ : lookup D' (S n) = Some (eqv X a (var n))) by exact (lookup_top (extend D X) B).
      assert (qa : subst_tm a (sub_extend (sub_extend s (var n)) (var (S n))) = u) by (apply (low_tm D); assumption).
      assert (qX : subst_ty X (sub_extend (sub_extend s (var n)) (var (S n))) = Y) by (apply (low_ty D); assumption).
      pose proof (steps cell D' _ hs (S n) X a (var n) (var n) a n e2 at_ (or_intror (conj eq_refl eq_refl))) as go. rewrite qa, qX in go.
      replace s2 with (compose (sub_extend (sub_extend s (var n)) (var (S n))) (step refl_ (len D') n (S n) Y u)).
      * apply go; [apply snoc_last; cbn [sub_len]; lia|cbn [subst_tm]; rewrite snoc_old, snoc_last by (cbn [sub_len]; lia); reflexivity|lia|intros i; apply below in i; lia|intros i; apply below in i; lia|intros i; apply belowY in i; lia].
      * unfold s2. cbn [compose subst_tm]. unfold D'. cbn [len]. fold n. unfold step. rewrite !put_at by lia. rewrite !Nat.eqb_refl, eq_no by lia. f_equal; [f_equal|f_equal].
        -- rewrite <- (proj2 (proj2 (subst_ids n)) s) at 2. apply sub_ext; rewrite !compose_len; [reflexivity|]. intros i lt. rewrite !compose_at by exact lt. apply (proj1 (proj2 agree)). intros j hj.
           destruct (vs i j ltac:(fold n; lia) hj) as [lj _]. fold n in lj. rewrite put_at by lia. rewrite !eq_no by lia. now rewrite ids_lookup.
        -- apply (proj1 fixes). intros j hj. apply belowY in hj. rewrite lookup_set by lia. now rewrite eq_no by lia.
    + intros c (Z & b & b' & at_ & k_). unfold D', B, s2 in *. cbn [lookup len] in at_. fold n in at_. destruct (Nat.eqb_spec c (S n)) as [->|ne].
      { rewrite snoc_last in k_ by (cbn [sub_len]; lia). pose proof (refl_no_var cell Y u) as nv. rewrite k_ in nv. discriminate. }
      destruct (Nat.eqb_spec c n) as [->|ne'].
      { rewrite snoc_old, snoc_last in k_ by (cbn [sub_len]; lia). rewrite k_ in below. specialize (below n (or_introl eq_refl)). lia. }
      pose proof (lookup_below _ _ _ at_) as lt. fold n in lt. apply (no c). exists Z, b, b'. split; [exact at_|]. rewrite !snoc_old in k_ by (cbn [sub_len]; lia). exact k_.
    + intros i x lt. unfold s2. unfold D' in lt. cbn [len] in lt. fold n in lt. destruct (Nat.eq_dec i (S n)) as [->|ne].
      { rewrite snoc_last by (cbn [sub_len]; lia). intros r. pose proof (refl_no_var cell Y u) as nv. rewrite r in nv. discriminate. }
      rewrite snoc_old by (cbn [sub_len]; lia). destruct (Nat.eq_dec i n) as [->|ne']; [rewrite snoc_last by lia; intros r; rewrite r in below; specialize (below x (or_introl eq_refl)); lia|]. rewrite snoc_old by lia. apply dn. fold n. lia.
    + rewrite lo. unfold s2. cbn [compose]. rewrite refl_subst by (unfold Y; lists_tac).
      assert (same_ : compose s (names (len D') (left_over D s)) = k).
      { rewrite <- nm. apply sub_ext; rewrite !compose_len; [reflexivity|]. intros i lt. rewrite !compose_at by exact lt. apply (proj1 (proj2 agree)). intros j h'.
        destruct (vs i j ltac:(fold n; lia) h') as [lj kj]. fold n in lj. unfold D'. cbn [len]. fold n. now rewrite !names_at by lia. }
      unfold u, Y. rewrite (proj1 assoc), (proj1 (proj2 assoc)) by (rewrite L; assumption). now rewrite same_.
    + rewrite lo. transitivity (context (map (fun x => subst_ty (entry D x) k) (left_over D s))); [|exact lf]. f_equal. apply map_ext_in. intros x i. apply left_in in i as [lx _]. unfold D'. rewrite entry_old by exact lx. apply (low_ty D); [exact Lk|now apply entry_in].
Qed.

(* The computation sends names down as well, so it leaves the same variables. *)
Lemma reduce_down D fuel : forall s s', sub_len s = len D -> down D s -> reduce refl_ all fuel D s = Some s' -> down D s'.
Proof.
  induction fuel as [|fuel IH]; intros s s' L dn; cbn [reduce]; destruct (next all D s) as [c|]; try discriminate; try (intros [= <-]; exact dn).
  destruct (take refl_ all D s c) as [s1|] eqn:t; [|discriminate]. revert t. unfold take. destruct (subst_ty (entry D c) s) as [|B a b|B a b]; try discriminate.
  destruct (gone_end all a b) as [[y u]|] eqn:g; [|discriminate]. destruct (_ || _); [discriminate|]. intros [= <-]. apply IH; [now rewrite compose_len|].
  assert (le : forall x, u = var x -> x <= y).
  { intros x ->. revert g. unfold gone_end, all. destruct a as [p| |], b as [q| |]; cbn [Bool.eqb]; try discriminate; try (intros [= _ e]; discriminate e). destruct (Nat.ltb_spec p q); intros [= <- <-]; lia. }
  intros i x lt. rewrite compose_at by lia. destruct (sub_lookup s i) as [j| |] eqn:at_i; try discriminate. pose proof (dn i j lt at_i) as ji. cbn [subst_tm]. unfold step. rewrite put_at by lia.
  destruct (Nat.eqb j c); [intros r; pose proof (refl_no_var cell (subst_ty B (set_var (len D) y u)) u) as nv; rewrite r in nv; discriminate|].
  destruct (Nat.eqb_spec j y) as [->|]; [intros r; specialize (le x r); lia|intros [= <-]; lia].
Qed.
Theorem contraction_pairs D G k : pairs D G k -> exists l, contraction cell all D = Some (G, k, l) /\ sub_len l = len G.
Proof.
  intros p. destruct (contracts D G k p) as [s [[hs e] no dn nm lf]]. destruct (pairs_typed _ _ _ p) as [[wD _] _].
  destruct (computed cell T plain D wD s hs e no) as (r & hr & run & er & nr & sr & rs). exists (arguments (map var (left_over D r))).
  assert (dr : down D r) by (refine (reduce_down D _ _ _ (ids_len _) _ run); intros i x _; rewrite ids_lookup; intros [= ->]; lia).
  destruct (same_left cell T D wD r s hr hs er e sr rs (left_over D s) (left_over_lists D s)) as [ll [same_ _]].
  assert (fix_ : map (name_in r) (left_over D s) = left_over D s).
  { rewrite <- map_id. apply map_ext_in. intros x h. apply left_in in h as [lx kx]. destruct (partner cell T D wD r s hr er sr x lx kx) as [y [e1 [e2 [ly _]]]]. unfold name_in. rewrite e1.
    pose proof (dr x y lx e1). pose proof (dn y x ly e2). lia. }
  rewrite fix_ in ll, same_.
  assert (same_list : left_over D r = left_over D s).
  { unfold left_over at 1 2. apply filter_ext_in. intros x h. apply in_seq in h. destruct ll as [_ ok]. specialize (ok x). rewrite left_in in ok. apply Bool.eq_iff_eq_true. destruct ok as [o1 o2]. split; intros t; [apply o2|apply o1]; (split; [lia|exact t]). }
  split; [|rewrite arguments_length, length_map, same_list, <- lf, context_len, length_map; reflexivity]. unfold contraction, contract. rewrite run. cbn zeta. change (compose r _) with (renamed D r (left_over D r)). rewrite same_list, same_.
  change (renamed D s (left_over D s)) with (compose s (names (len D) (left_over D s))). now rewrite nm, lf.
Qed.

(* ** Coherences over a context that is built from pairs *)
Theorem pairs_coherence D G k A H s : pairs D G k -> pdeep_ctx cell (same_name K T) D = true -> pdeep_ty cell (same_name K T) A = true -> globular_accept G (subst_ty A k) = true ->
  ok_ty D A -> ok_sub H s D -> ok_tm H (coh_ cell D A s) (subst_ty A s).
Proof.
  intros p pD pA ac dA ds. destruct (pdeep_mixed cell (same_name K T)) as [mt _]. pose proof (mt _ pA) as mA. assert (mD : mixed_ctx cell (same_name K T) D = true) by (clear - pD mt; induction D as [|D IH B]; [reflexivity|]; rewrite pdeep_extend in pD; apply andb_true_iff in pD as [d b]; cbn [mixed_ctx]; now rewrite (IH d), (mt _ b)). destruct (pairs_typed _ _ _ p) as [[wD wG] dk]. assert (found : { l | contraction cell all D = Some (G, k, l) }).
  { destruct (contraction cell all D) as [[[G' k'] l]|] eqn:c; [exists l|exfalso]; destruct (contraction_pairs D G k p) as [l' [c' _]]; rewrite c in c'; [congruence|discriminate]. }
  destruct found as [l c].
  assert (mG : mixed_ctx cell (same_name K T) G = true) by (apply andb_true_iff in ac as [ac _]; now apply pure_mixed_ctx).
  assert (ps : Side.is_pasting G = true) by (apply andb_true_iff in ac as [_ ac]; now apply andb_true_iff in ac as [ac _]).
  rewrite (coh_pasting cell _ _ _ _ _ _ c ps). eapply (by_row T).
  - apply rows; [|cbn [deep_index index]; destruct (pdeep_contraction cell (same_name K T) name_refl _ _ _ _ _ pD c) as [pG pk]; now rewrite pG, (proj1 (pdeep_subst cell (same_name K T)) _ _ pA pk)]. unfold coh_rows. rewrite (plain_row cell (same_name K T) name_refl _ _ _ _ _ _ (full_pasting cell _ _ _ _ c ps)), mD, mG, mA, ac. reflexivity.
  - exact dA.
  - exact wD.
  - cbn [premises]. constructor; [|constructor]. constructor; [exact wG|exact dk].
  - exact ds.
  - reflexivity.
Qed.
End Pairs.
