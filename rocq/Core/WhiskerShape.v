(* S141 (notes/open-issues.md) at every height. At height 1: the input word reads the generic whiskering
   pattern ([pat] of Core/PlanarWhiskerExamples.v), for every list of n places, every
   nonempty set of places that carry and every gap g ≤ n, as the disk of dimension 2 with
   the type of its top cell ([reading_pat], [reads_disk]), so the kernel's coherence rule's
   test [Kernel.accept] holds on it ([accept_pat]); that the pattern is a type is checked
   separately in Core/PlanarWhiskerExamples.v. The steps follow [Generic.word_reading]: the entries and
   nodes of the context, its tree (the node f with h_j above the places that carry), its
   parts, the input word and the columns of the shape placed in gap g, the vertices,
   the value of f with h put in (the tree itself), the layout o₀, o₁, f, f′, c and the
   reading of each type. At every height k + 1: the pattern [patk k] (its column of cells
   c₀, c₀′, …, c_k and its type, whose ends are the whiskers of the height below; [pat] at
   height 1, and [pat2] at height 2 on the lists of [patk_two]) is read as the disk of dimension k + 2 with a type like
   that of its top cell ([reading_patk], [reads_disk_every]), and [Kernel.accept] holds on
   it ([accept_every]), for every list, nonempty set of places that carry and gap g ≤ n.
   The reading of an inner whisker is [wtm_W]; the type at each height is read by
   induction ([read_Ak]); the disk at each height is accepted ([accept_Thk]). That
   [patk] is a type is checked by computation up to height 5 only. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractRun Core.Multimap Core.Structures Core.MultimapStructures Core.Kernel Core.PlanarTree Core.PlanarWhiskerExamples.
From CaTTExp Require Core.Side Core.ContractInduction Core.ContractInverse Core.CellsTyped Core.WhiskerReading WhiskerSide DesArity Core.Variables PasteOrder Core.CarrierData Core.CarrierDataRows Core.Pure GrayBasis GraySupport.
Import ListNotations.

Local Abbreviation K := mhead.
Local Abbreviation sh := (same_head (fun (e : Empty_set) _ => match e with end)).
Local Abbreviation es := (Generic.es (K := K)).

Lemma entries_fold (l : list (Ty K)) : forall G, Multimap.entries (fold_left extend l G) = Multimap.entries G ++ combine (seq (len G) (length l)) l.
Proof.
  induction l as [|A l IH]; intros G; cbn [fold_left length seq combine]; [now rewrite app_nil_r|].
  rewrite IH. cbn [Multimap.entries len]. now rewrite <- app_assoc.
Qed.
Lemma entries_cx (l : list (Ty K)) : Multimap.entries (cx l) = combine (seq 0 (length l)) l.
Proof. unfold cx. now rewrite entries_fold. Qed.
Lemma combine_app {A B : Type} (xs xs' : list A) (ys ys' : list B) : length xs = length ys ->
  combine (xs ++ xs') (ys ++ ys') = combine xs ys ++ combine xs' ys'.
Proof. revert ys. induction xs as [|x xs IH]; intros [|y ys] e; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.
Lemma seq_app' s a b : seq s (a + b) = seq s a ++ seq (s + a) b.
Proof. apply seq_app. Qed.
Lemma sub_terms_fold (ts : list (Tm K)) : forall s, Generic.sub_terms (fold_left (@sub_extend K) ts s) = Generic.sub_terms s ++ ts.
Proof.
  induction ts as [|t ts IH]; intros s; cbn [fold_left]; [now rewrite app_nil_r|]. rewrite IH. cbn [Generic.sub_terms]. now rewrite <- app_assoc.
Qed.
Lemma sub_terms_sb (ts : list (Tm K)) : Generic.sub_terms (sb ts) = ts.
Proof. unfold sb. now rewrite sub_terms_fold. Qed.
Lemma sub_terms_sbs (ts : list (Tm K)) : Generic.sub_terms (sbs ts) = ts.
Proof. unfold sbs. now rewrite sub_terms_fold. Qed.
Lemma lookup_past (G : Ctx K) i : len G <= i -> lookup G i = None.
Proof. induction G as [|G IH A]; cbn [lookup len]; [reflexivity|]. intros le. destruct (Nat.eqb_spec i (len G)); [lia|]. apply IH. lia. Qed.
Lemma lookup_fold (l : list (Ty K)) : forall G i, lookup (fold_left extend l G) i = if Nat.ltb i (len G) then lookup G i else nth_error l (i - len G).
Proof.
  induction l as [|A l IH]; intros G i; cbn [fold_left].
  - destruct (Nat.ltb_spec i (len G)); [reflexivity|]. rewrite lookup_past by lia. destruct (i - len G); reflexivity.
  - rewrite IH. cbn [lookup len]. destruct (Nat.ltb_spec i (S (len G))), (Nat.ltb_spec i (len G)), (Nat.eqb_spec i (len G)); try lia; try reflexivity.
    + subst. now rewrite Nat.sub_diag.
    + replace (i - len G) with (S (i - S (len G))) by lia. reflexivity.
Qed.
Lemma lookup_cx (l : list (Ty K)) i : lookup (cx l) i = nth_error l i.
Proof. unfold cx. rewrite lookup_fold. cbn [len]. now rewrite Nat.sub_0_r. Qed.
Lemma combine_seq_app {A : Type} s (l1 l2 : list A) :
  combine (seq s (length (l1 ++ l2))) (l1 ++ l2) = combine (seq s (length l1)) l1 ++ combine (seq (s + length l1) (length l2)) l2.
Proof. rewrite length_app, seq_app. apply combine_app. now rewrite length_seq. Qed.
Lemma combine_seq_repeat {A : Type} (a : A) s k : combine (seq s k) (repeat a k) = map (fun i => (i, a)) (seq s k).
Proof. revert s. induction k as [|k IH]; intros s; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma combine_seq_map {A : Type} (f : nat -> A) s k : combine (seq s k) (map f (seq 0 k)) = map (fun j => (s + j, f j)) (seq 0 k).
Proof.
  revert s. induction k as [|k IH]; intros s; [reflexivity|]. rewrite !seq_S, map_app, combine_app by (now rewrite length_seq, length_map, length_seq).
  rewrite IH, map_app. reflexivity.
Qed.

Lemma flat_map_none {A B : Type} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. induction l as [|x l IH]; cbn; intros h; [reflexivity|]. rewrite h by now left. apply IH. intros; apply h; now right. Qed.
Lemma flat_map_one {A B : Type} (f : A -> list B) (h : A -> B) l : (forall x, In x l -> f x = [h x]) -> flat_map f l = map h l.
Proof. induction l as [|x l IH]; cbn; intros e; [reflexivity|]. rewrite e by now left. cbn. f_equal. apply IH. intros; apply e; now right. Qed.

(* The places that carry *)
Lemma car_in cs x : In x (car cs) <-> x < length cs /\ nth x cs false = true.
Proof. unfold car. rewrite filter_In, in_seq. split; intros [a b]; split; auto; lia. Qed.
Lemma car_nodup cs : NoDup (car cs).
Proof. unfold car. apply NoDup_filter, seq_NoDup. Qed.
Lemma nth_car cs j : j < length (car cs) -> nth j (car cs) 0 < length cs /\ nth (nth j (car cs) 0) cs false = true.
Proof. intros l. apply car_in. now apply nth_In. Qed.
Lemma car_length cs : length (car cs) <= length cs.
Proof. unfold car. rewrite <- (length_seq (length cs) 0) at 2. apply filter_length_le. Qed.

Lemma map_nth_seq (l : list nat) : map (fun j => nth j l 0) (seq 0 (length l)) = l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [length seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH.
Qed.
Lemma mem_iff x l : Generic.mem x l = true <-> In x l.
Proof. unfold Generic.mem. rewrite existsb_exists. split; [intros (y & i & e); apply Nat.eqb_eq in e; now subst|intros i; exists x; now rewrite Nat.eqb_refl]. Qed.
Lemma firsts_nodup l : forall seen, NoDup l -> (forall x, In x l -> ~ In x seen) -> Generic.firsts l seen = l.
Proof.
  induction l as [|x l IH]; intros seen nd out; [reflexivity|]. inversion nd as [|? ? nx nd']; subst. cbn [Generic.firsts].
  destruct (Generic.mem x seen) eqn:mx; [apply mem_iff in mx; exfalso; exact (out x (or_introl eq_refl) mx)|].
  f_equal. apply IH; [exact nd'|]. intros y i [<-|o]; [exact (nx i)|exact (out y (or_intror i) o)].
Qed.

Lemma find_map {A B : Type} (p : B -> bool) (f : A -> B) l : find p (map f l) = option_map f (find (fun x => p (f x)) l).
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (p (f x)); [reflexivity|exact IH]. Qed.
Lemma find_seq_nth (l : list nat) j0 : NoDup l -> j0 < length l ->
  forall s, s <= j0 -> find (fun j => Nat.eqb (nth j0 l 0) (nth j l 0)) (seq s (length l - s)) = Some j0.
Proof.
  intros nd lt s le. remember (length l - s) as k eqn:ek. revert s le ek. induction k as [|k IH]; intros s le ek; [lia|].
  cbn [seq find]. destruct (Nat.eqb_spec (nth j0 l 0) (nth s l 0)) as [e|ne].
  - destruct (Nat.eq_dec s j0) as [->|ne]; [reflexivity|]. exfalso. apply ne. symmetry. apply (proj1 (NoDup_nth l 0) nd); lia.
  - destruct (Nat.eq_dec s j0) as [->|ne']; [contradiction|]. apply IH; lia.
Qed.
Lemma find_none {A : Type} (p : A -> bool) l : (forall x, In x l -> p x = false) -> find p l = None.
Proof. induction l as [|x l IH]; cbn; intros h; [reflexivity|]. rewrite h by now left. apply IH. intros; apply h; now right. Qed.

Lemma car_cons b cs : car (b :: cs) = (if b then [0] else []) ++ map S (car cs).
Proof.
  unfold car. cbn [length seq filter nth]. rewrite <- seq_shift.
  assert (fm : forall l, filter (fun i => nth i (b :: cs) false) (map S l) = map S (filter (fun i => nth i cs false) l)).
  { induction l as [|x l IH]; [reflexivity|]. cbn [map filter nth]. destruct (nth x cs false); cbn [map]; f_equal; exact IH. }
  rewrite fm. destruct b; reflexivity.
Qed.
Lemma rk_cons b cs i : rk (b :: cs) (S i) = (if b then 1 else 0) + rk cs i.
Proof. unfold rk. cbn [firstn filter]. destruct b; reflexivity. Qed.
Lemma rk_car cs j : j < length (car cs) -> rk cs (nth j (car cs) 0) = j.
Proof.
  revert j. induction cs as [|b cs IH]; intros j lt; [cbn in lt; lia|]. rewrite car_cons in *. destruct b; cbn [app length] in *.
  - destruct j as [|j]; [reflexivity|]. cbn [nth]. rewrite length_map in lt. rewrite (nth_indep _ 0 (S 0)) by (rewrite length_map; lia).
    rewrite map_nth, rk_cons, IH by lia. reflexivity.
  - rewrite length_map in lt. rewrite (nth_indep _ 0 (S 0)) by (rewrite length_map; lia). rewrite map_nth, rk_cons, IH by lia. reflexivity.
Qed.
Lemma car_rk cs i : i < length cs -> nth i cs false = true -> rk cs i < length (car cs) /\ nth (rk cs i) (car cs) 0 = i.
Proof.
  revert i. induction cs as [|b cs IH]; intros i lt e; [cbn in lt; lia|]. rewrite car_cons. destruct i as [|i].
  - cbn [nth] in e. subst b. cbn. split; [lia|reflexivity].
  - rewrite rk_cons. cbn [nth length] in e, lt. destruct (IH i ltac:(lia) e) as [l1 l2]. destruct b; cbn [app length nth Nat.add]; rewrite length_map.
    + split; [lia|]. rewrite (nth_indep _ 0 (S 0)) by (rewrite length_map; lia). now rewrite map_nth, l2.
    + split; [lia|]. rewrite (nth_indep _ 0 (S 0)) by (rewrite length_map; lia). now rewrite map_nth, l2.
Qed.

Lemma count_nodup x l : NoDup l -> Generic.count x l <= 1.
Proof.
  induction 1 as [|y l ny nd IH]; cbn [Generic.count]; [lia|]. destruct (Nat.eqb_spec x y) as [->|]; [|lia].
  assert (Generic.count y l = 0) as ->; [|lia]. clear IH nd. induction l as [|z l IHl]; cbn; [reflexivity|].
  destruct (Nat.eqb_spec y z); [subst; exfalso; apply ny; now left|]. apply IHl. intros i; apply ny; now right.
Qed.

Lemma map_add_seq' a s k : map (fun j => a + j) (seq s k) = seq (a + s) k.
Proof. revert s. induction k as [|k IH]; intros s; [reflexivity|]. cbn. rewrite IH. now replace (a + S s) with (S (a + s)) by lia. Qed.

Lemma all_some_map {A B : Type} (f : A -> option B) (h : A -> B) l : (forall x, In x l -> f x = Some (h x)) -> Generic.all_some (map f l) = Some (map h l).
Proof. induction l as [|x l IH]; cbn; intros e; [reflexivity|]. rewrite e by now left. rewrite IH by (intros; apply e; now right). reflexivity. Qed.

Lemma filter_none {A : Type} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. induction l as [|x l IH]; cbn; intros h; [reflexivity|]. rewrite h by now left. apply IH. intros; apply h; now right. Qed.

Lemma list_eqb_refl' l : Generic.list_eqb l l = true.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. now rewrite Nat.eqb_refl, IH. Qed.
Lemma io_eqb_refl' io : Generic.io_eqb io io = true.
Proof. destruct io. unfold Generic.io_eqb. cbn [fst snd]. now rewrite list_eqb_refl', Nat.eqb_refl. Qed.

Lemma rebracket_le {X : Type} (a : nat -> list X) (b : nat -> X) K k : k <= K ->
  b 0 :: concat (map (fun j => a j ++ [b (S j)]) (seq 0 k)) = concat (map (fun j => b j :: (if Nat.ltb j K then a j else [])) (seq 0 k)) ++ [b k].
Proof.
  induction k as [|k IH]; intros le; [reflexivity|]. rewrite !seq_S, !map_app, !concat_app. cbn [map concat]. rewrite !app_nil_r.
  rewrite app_comm_cons, IH by lia. replace (Nat.ltb (0 + k) K) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite <- !app_assoc. reflexivity.
Qed.
Lemma rebracket {X : Type} (a : nat -> list X) (b : nat -> X) k :
  b 0 :: concat (map (fun j => a j ++ [b (S j)]) (seq 0 k)) = concat (map (fun j => b j :: (if Nat.ltb j k then a j else [])) (seq 0 (S k))).
Proof.
  rewrite (rebracket_le a b k k) by lia. rewrite seq_S, map_app, concat_app. cbn [map concat]. rewrite Nat.ltb_irrefl. reflexivity.
Qed.

Lemma unique_pos {X : Type} (P : X -> bool) A x B d : P x = true -> (forall y, In y A \/ In y B -> P y = false) ->
  filter (fun i => P (nth i (A ++ x :: B) d)) (seq 0 (length (A ++ x :: B))) = [length A].
Proof.
  intros px others. rewrite length_app. cbn [length]. replace (length A + S (length B)) with (length A + 1 + length B) by lia.
  rewrite !seq_app, !filter_app. cbn [seq filter]. rewrite filter_none, (filter_none _ (seq _ _)).
  - cbn [Nat.add app]. rewrite nth_middle, px. reflexivity.
  - intros i ii. apply in_seq in ii. rewrite app_nth2 by lia. replace (i - length A) with (S (i - length A - 1)) by lia. cbn [nth].
    apply others. right. apply nth_In. lia.
  - intros i ii. apply in_seq in ii. rewrite app_nth1 by lia. apply others. left. apply nth_In. lia.
Qed.

Lemma filter_seq_nth (l : list nat) j0 : NoDup l -> j0 < length l ->
  filter (fun j => Nat.eqb (nth j l 0) (nth j0 l 0)) (seq 0 (length l)) = [j0].
Proof.
  intros nd lt. assert (e : seq 0 (length l) = seq 0 j0 ++ [j0] ++ seq (S j0) (length l - S j0)).
  { replace (length l) with (j0 + S (length l - S j0)) at 1 by lia. rewrite seq_app. reflexivity. }
  rewrite e, !filter_app. cbn [filter].
  rewrite Nat.eqb_refl, !filter_none; [reflexivity| |].
  - intros j ij. apply in_seq in ij. apply Nat.eqb_neq. intros e'. apply (proj1 (NoDup_nth l 0) nd) in e'; lia.
  - intros j ij. apply in_seq in ij. apply Nat.eqb_neq. intros e'. apply (proj1 (NoDup_nth l 0) nd) in e'; lia.
Qed.

Lemma filter_map' {A B : Type} (p : B -> bool) (f : A -> B) l : filter p (map f l) = map f (filter (fun x => p (f x)) l).
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. destruct (p (f x)); cbn; now rewrite IH. Qed.

(* The leaf filling of [Generic.value] at planar substitution (a copy, as in
   Core/PlanarOrderFree.v) *)
Definition nl (gv : Generic.tr) := fix nth_leaf (i : nat) (t : Generic.tr) {struct t} : option (Generic.tr * nat) := match t with
  | Generic.Lf => match i with 0 => Some (Generic.Lf, 0) | S 0 => Some (gv, 0) | S j => Some (Generic.Lf, j) end
  | Generic.Nd n cs => let fix go (cs : list Generic.tr) (i : nat) : option (list Generic.tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nth_leaf i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end in
      match go cs i with Some (cs', j) => Some (Generic.Nd n cs', j) | None => None end end.
Definition ngo gv := fix go (cs : list Generic.tr) (i : nat) : option (list Generic.tr * nat) := match cs with
      | [] => Some ([], i)
      | c :: cs => match nl gv i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end.
Lemma nl_node gv x cs i : nl gv i (Generic.Nd x cs) = match ngo gv cs i with Some (cs', j) => Some (Generic.Nd x cs', j) | None => None end.
Proof. reflexivity. Qed.
Definition single (t : Generic.tr) : Prop := t = Generic.Lf \/ exists y, t = Generic.Nd y [Generic.Lf].
Lemma nl_single gv t k : single t -> 2 <= k -> nl gv k t = Some (t, k - 1).
Proof. intros [->|[y ->]] le; destruct k as [|[|k]]; try lia; cbn; repeat f_equal; lia. Qed.
Lemma nl_zero gv t : single t -> nl gv 0 t = Some (t, 0).
Proof. intros [->|[y ->]]; reflexivity. Qed.
Lemma ngo_zero gv cs : Forall single cs -> ngo gv cs 0 = Some (cs, 0).
Proof. induction 1 as [|c cs sc _ IH]; [reflexivity|]. cbn [ngo]. fold (ngo gv). rewrite nl_zero by exact sc. now rewrite IH. Qed.
Lemma ngo_fill gv cs : Forall single cs -> forall k, k < length cs -> nth k cs Generic.Lf = Generic.Lf ->
  ngo gv cs (S k) = Some (firstn k cs ++ gv :: skipn (S k) cs, 0).
Proof.
  induction 1 as [|c cs sc scs IH]; intros k lt e; cbn [length] in lt; [lia|]. cbn [ngo]. fold (ngo gv). destruct k as [|k].
  - cbn [nth] in e. subst c. cbn [nl]. rewrite ngo_zero by exact scs. reflexivity.
  - rewrite nl_single by (exact sc || lia). replace (S (S k) - 1) with (S k) by lia. cbn [nth] in e. rewrite IH by (lia || exact e). reflexivity.
Qed.

Lemma ps_nth cs i : carries (nth i (ps_of cs) p_const) = nth i cs false.
Proof. unfold ps_of. revert i. induction cs as [|[|] cs IH]; intros [|i]; cbn; try reflexivity; apply IH. Qed.

Lemma tr_eqb_refl t : Generic.tr_eqb t t = true.
Proof.
  revert t. fix IH 1. intros [|n cs]; cbn; [reflexivity|]. rewrite Nat.eqb_refl. cbn.
  induction cs as [|c cs IHc]; [reflexivity|]. apply andb_true_iff. split; [apply IH|exact IHc].
Qed.

Lemma list_eqb_sound a : forall b, Generic.list_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] h; cbn in h; try discriminate; [reflexivity|].
  apply andb_true_iff in h as [h1 h2]. apply Nat.eqb_eq in h1 as ->. f_equal. now apply IH.
Qed.

Definition Ts5 : list (Ty K) := [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1); arr (arr star (var 0) (var 1)) (var 2) (var 3)].
Lemma sorted5 : Generic.sorted_reading (fold_left extend Ts5 empty) (arr (arr star (var 0) (var 1)) (var 2) (var 3)) =
  (fold_left extend Ts5 empty, arr (arr star (var 0) (var 1)) (var 2) (var 3), [0; 1; 2; 3; 4]).
Proof. vm_compute. reflexivity. Qed.
Lemma accept5 : globular_accept (fold_left extend Ts5 empty) (arr (arr star (var 0) (var 1)) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fst_combine_seq {A : Type} (l : list A) : forall s, map fst (combine (seq s (length l)) l) = seq s (length l).
Proof. induction l as [|x l IH]; intros s; [reflexivity|]. cbn. now rewrite IH. Qed.

(* A coherence over a context without cells of type ≡ is a former at its index, with
   the context and type as given: nothing is contracted *)
Lemma coh_shape (D : Ctx K) A s : (forall c, Contract.to_go all D (ids (len D)) c = false) ->
  exists G0 k keep, coh_ m_rule D A s = former (m_rule plain_name) (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty (subst_ty A k) (d_sub keep d_nil))))) s.
Proof.
  intros h. assert (r : forall fuel, reduce (refl_ m_rule) all fuel D (ids (len D)) = Some (ids (len D))).
  { intros [|fuel]; cbn [reduce]; unfold next; rewrite filter_none by (intros c _; apply h); reflexivity. }
  assert (ec : exists c, contract (refl_ m_rule) all D = Some c) by (unfold contract; rewrite r; eexists; reflexivity).
  destruct ec as [c ec]. unfold coh_, coherence. rewrite ec. cbn [option_map]. destruct (arranged c) as [[G0 k] keep]. unfold index. eauto.
Qed.

Lemma coh_exact (D : Ctx K) A s : (forall c, Contract.to_go all D (ids (len D)) c = false) -> pure_ctx D = false ->
  coh_ m_rule D A s = former (m_rule plain_name) (d_ctx D [] (d_ty A (d_ctx D [] (d_ty (subst_ty A (ids (len D))) (d_sub (ids (len D)) d_nil))))) s.
Proof.
  intros h p. unfold coh_, coherence. rewrite contract_nothing by (intros c _; apply h). cbn [option_map]. unfold arranged. rewrite p, orb_true_r. reflexivity.
Qed.
Lemma sub_terms_ids n : Generic.sub_terms (@ids K n) = map var (seq 0 n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [ids Generic.sub_terms]. rewrite IH, seq_S, map_app. reflexivity. Qed.
Lemma map_nth_seq_any {A : Type} (l : list A) d : map (fun j => nth j l d) (seq 0 (length l)) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [length seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH. Qed.
Lemma kept_ids n (s0 : Sub K) : length (Generic.sub_terms s0) = n -> Generic.all_some (map (Generic.kept (@ids K n) s0) (seq 0 (sub_len (@ids K n)))) = Some (Generic.sub_terms s0).
Proof.
  intros ln. rewrite ids_len. rewrite (all_some_map _ (fun i => nth i (Generic.sub_terms s0) (var 0))).
  - rewrite <- ln. now rewrite map_nth_seq_any.
  - intros i [_ li]%in_seq. unfold Generic.kept. rewrite sub_terms_ids, nth_error_map, nth_error_seq. destruct (Nat.ltb_spec i n); [|lia].
    cbn [option_map Nat.add]. apply nth_error_nth'. lia.
Qed.
Lemma vvalue_coh G D A G0 k keep s : match A with arrg star _ _ _ | star => False | _ => True end ->
  Generic.vvalue rule sh as_multimap G (former (m_rule plain_name) (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty (subst_ty A k) (d_sub keep d_nil))))) s) = None.
Proof.
  intros hA. unfold Generic.vvalue. cbn [Generic.tdepth Generic.value]. unfold Generic.op_case.
  replace (Generic.node_io as_multimap (subst_ty A k)) with (@None (list nat * nat)); [now rewrite andb_false_r, andb_false_r|].
  destruct A as [|C a b g'|C a b]; try contradiction; [destruct C; try contradiction; reflexivity|reflexivity].
Qed.
Lemma sub_len_sbs (ts : list (Tm K)) : sub_len (sbs ts) = length ts.
Proof. unfold sbs. rewrite <- (rev_involutive ts). induction (rev ts) as [|t l IH]; [reflexivity|]. cbn [rev]. rewrite fold_left_app. cbn. rewrite IH, length_app, length_rev. cbn. lia. Qed.
Lemma sub_lookup_sbs (ts : list (Tm K)) i : i < length ts -> sub_lookup (sbs ts) i = nth i ts (var 0).
Proof.
  revert i. unfold sbs. rewrite <- (rev_involutive ts). induction (rev ts) as [|t l IH]; intros i lt; [cbn in lt; lia|].
  cbn [rev] in *. rewrite fold_left_app. cbn [fold_left sub_lookup]. fold (sbs (rev l)). rewrite sub_len_sbs, length_rev.
  rewrite length_app, length_rev in lt. cbn [length] in lt. destruct (Nat.eqb_spec i (length l)) as [->|ne].
  - rewrite app_nth2, length_rev, Nat.sub_diag by (rewrite length_rev; lia). reflexivity.
  - rewrite app_nth1 by (rewrite length_rev; lia). apply IH. rewrite length_rev. lia.
Qed.

Lemma compose_fold (ts : list (Tm K)) : forall r s, compose (fold_left (@sub_extend K) ts r) s = fold_left (@sub_extend K) (map (fun t => subst_tm t s) ts) (compose r s).
Proof. induction ts as [|t ts IH]; intros r s; [reflexivity|]. cbn [fold_left map]. rewrite IH. reflexivity. Qed.

Lemma pure_fold (l : list (Ty K)) : forall G, pure_ctx (fold_left extend l G) = pure_ctx G && forallb pure_ty l.
Proof. induction l as [|A l IH]; intros G; cbn [fold_left forallb]; [now rewrite andb_true_r|]. rewrite IH. cbn [pure_ctx]. now rewrite andb_assoc. Qed.

Lemma len_cx (l : list (Ty K)) : len (cx l) = length l.
Proof. unfold cx. rewrite <- (rev_involutive l). induction (rev l) as [|A r IH]; [reflexivity|]. cbn [rev]. rewrite fold_left_app. cbn. rewrite IH, length_app. cbn. lia. Qed.

Lemma all_some_app {A : Type} (a b : list (option A)) x y : Generic.all_some a = Some x -> Generic.all_some b = Some y -> Generic.all_some (a ++ b) = Some (x ++ y).
Proof.
  revert x. induction a as [|[u|] a IH]; intros x ea eb; cbn in ea |- *; [now injection ea as <-|..|discriminate].
  destruct (Generic.all_some a) as [x'|]; [|discriminate]. injection ea as <-. rewrite (IH x' eq_refl eb). reflexivity.
Qed.

Lemma map_seq_shift {A : Type} k : forall (f : nat -> A) s, map f (seq s k) = map (fun i => f (s + i)) (seq 0 k).
Proof. induction k as [|k IH]; intros f s; [reflexivity|]. cbn [seq map]. rewrite Nat.add_0_r. f_equal. rewrite IH, (IH _ 1). apply map_ext. intros i. f_equal. lia. Qed.

Lemma map_nth_error_all {A : Type} (l : list A) d : map (fun y => match nth_error l y with Some a => a | None => d end) (seq 0 (length l)) = l.
Proof. rewrite <- (map_nth_seq_any l d) at 2. apply map_ext_in. intros y [_ ly]%in_seq. rewrite (nth_error_nth' l d) by exact ly. reflexivity. Qed.

Section Pat.
Variables (cs : list bool) (g : nat) (cl : list (Ty K)).
Let n := length cs.
Let m := length (car cs).
Let Z := n + m.
Let q := length cl.
Definition Hty : Ty K := arr star (lgen m_mm n (map var (seq 0 n))) (var Z).
Definition Cty : Ty K := arrg Hty (var (Z + 1)) (var (Z + 2)) g.
Definition hty j : Ty K := arr star (var (n + j)) (var (nth j (car cs) 0)).
Definition pbase : list (Ty K) := repeat star n ++ repeat star m ++ [star; Hty; Hty] ++ cl ++ map hty (seq 0 m).
Lemma es_pat : es (cx pbase) = map (fun i => (i, star)) (seq 0 (S Z)) ++ [(Z + 1, Hty); (Z + 2, Hty)] ++ combine (seq (Z + 3) q) cl ++ map (fun j => (Z + 3 + q + j, hty j)) (seq 0 m).
Proof.
  unfold Generic.es. rewrite entries_cx. unfold pbase.
  rewrite !combine_seq_app, !repeat_length, length_map, length_seq, !combine_seq_repeat, combine_seq_map. cbn [length seq combine].
  change (0 :: seq 1 Z) with (seq 0 (S Z)).
  assert (e : seq 0 (S Z) = seq 0 n ++ seq n m ++ [Z]) by (unfold Z; rewrite seq_S, seq_app; cbn [Nat.add]; now rewrite <- app_assoc).
  rewrite e, !map_app. cbn [map]. rewrite <- !app_assoc. replace (0 + n) with n by lia. f_equal. f_equal. cbn [app].
  unfold Z, q. repeat f_equal; try lia.
Qed.
Local Abbreviation node_io := (Generic.node_io as_multimap).
Lemma all_some_vars (l : list nat) : Generic.all_some (map (@Generic.var_of K) (map var l)) = Some l.
Proof. induction l as [|x l IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma io_H : node_io Hty = Some (seq 0 n, Z).
Proof. cbn [Generic.node_io Hty lgen Generic.objects as_multimap]. rewrite sub_terms_sb, all_some_vars. reflexivity. Qed.
Lemma io_h j : node_io (hty j) = Some ([n + j], nth j (car cs) 0).
Proof. reflexivity. Qed.
Lemma io_C : node_io Cty = None.
Proof. reflexivity. Qed.
Hypothesis cl_cell : forall B, In B cl -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ node_io B = None /\ Generic.out_of as_multimap B = Some Z.
Lemma cl_nonstar B : In B cl -> B <> star.
Proof. intros i ->. destruct (cl_cell star i) as [h _]. discriminate h. Qed.
Lemma nodes_pat : Generic.all_nodes as_multimap (cx pbase) = [(Z + 1, (seq 0 n, Z)); (Z + 2, (seq 0 n, Z))] ++ map (fun j => (Z + 3 + q + j, ([n + j], nth j (car cs) 0))) (seq 0 m).
Proof.
  unfold Generic.all_nodes. rewrite es_pat, !flat_map_app.
  rewrite flat_map_none by (intros x i; apply in_map_iff in i as (? & <- & _); reflexivity).
  rewrite (flat_map_none _ (combine _ cl)) by (intros [e B] i; apply in_combine_r in i; destruct (cl_cell B i) as (_ & _ & h & _); change (match node_io B with Some io => [(e, io)] | None => [] end = []); now rewrite h).
  cbn [flat_map app]. rewrite io_H. cbn [app].
  f_equal. f_equal. induction (seq 0 m) as [|j l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. reflexivity.
Qed.


Lemma objs_pat : Generic.objs (cx pbase) = seq 0 (S Z).
Proof.
  unfold Generic.objs. rewrite es_pat, !filter_app.
  rewrite (forallb_filter_id _ (map _ (seq 0 (S Z)))) by (apply forallb_forall; intros x i; apply in_map_iff in i as (? & <- & _); reflexivity).
  cbn [filter app]. replace (filter _ (map _ (seq 0 m))) with (@nil (nat * Ty K)).
  2:{ symmetry. induction (seq 0 m); [reflexivity|]. exact IHl. }
  rewrite (filter_none _ (combine _ cl)) by (intros [e B] i; apply in_combine_r in i; destruct B; [now destruct (cl_nonstar _ i)|reflexivity|reflexivity]).
  rewrite app_nil_r, map_map. apply map_id.
Qed.

Local Abbreviation G := (cx pbase).
Lemma rep_Z : Generic.rep_of as_multimap G Z = Some (Z + 1, (seq 0 n, Z)).
Proof. unfold Generic.rep_of. rewrite nodes_pat. cbn [app find]. now rewrite Nat.eqb_refl. Qed.
Lemma rep_car j : j < m -> Generic.rep_of as_multimap G (nth j (car cs) 0) = Some (Z + 3 + q + j, ([n + j], nth j (car cs) 0)).
Proof.
  intros lt. pose proof (proj1 (nth_car cs j lt)) as below. unfold Generic.rep_of. rewrite nodes_pat. cbn [app find].
  destruct (Nat.eqb_spec (nth j (car cs) 0) Z) as [e|_]; [unfold Z, n in *; lia|]. clear below.
  rewrite find_map. cbn beta iota. fold m.
  replace (seq 0 m) with (seq 0 (length (car cs) - 0)) by (f_equal; unfold m; lia).
  rewrite (find_seq_nth (car cs) j (car_nodup cs) lt 0) by lia. reflexivity.
Qed.

Lemma pbase_length : length pbase = Z + 3 + q + m.
Proof. unfold pbase. rewrite !length_app, !repeat_length, length_map, length_seq. cbn [length]. unfold Z, q. lia. Qed.
Lemma pbase_eq : pbase = (repeat star Z ++ star :: Hty :: Hty :: cl) ++ map hty (seq 0 m).
Proof. unfold pbase, Z. rewrite repeat_app, <- !app_assoc. reflexivity. Qed.
Lemma look_obj e : e <= Z -> lookup G e = Some star.
Proof.
  intros le. rewrite lookup_cx, pbase_eq, nth_error_app1 by (rewrite length_app, repeat_length; cbn; lia).
  destruct (Nat.ltb_spec e Z).
  - rewrite nth_error_app1 by (rewrite repeat_length; lia). now apply nth_error_repeat.
  - rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length. replace (e - Z) with 0 by lia. reflexivity.
Qed.
Lemma look_mid k B : nth_error (Hty :: Hty :: cl) k = Some B -> lookup G (Z + 1 + k) = Some B.
Proof.
  intros e. assert (k < 2 + q) by (assert (h : k < length (Hty :: Hty :: cl)) by (apply nth_error_Some; now rewrite e); cbn [length] in h; unfold q; lia).
  rewrite lookup_cx, pbase_eq, nth_error_app1 by (rewrite length_app, repeat_length; cbn; unfold q in *; lia).
  rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length. replace (Z + 1 + k - Z) with (S k) by lia. exact e.
Qed.
Lemma look_h j : j < m -> lookup G (Z + 3 + q + j) = Some (hty j).
Proof.
  intros lt. rewrite lookup_cx, pbase_eq, nth_error_app2 by (rewrite length_app, repeat_length; cbn; unfold q; lia).
  rewrite length_app, repeat_length. cbn [length]. replace (Z + 3 + q + j - (Z + S (S (S (length cl))))) with j by (unfold q; lia).
  rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j m); [reflexivity|lia].
Qed.
Local Abbreviation out_of := (Generic.out_of as_multimap).
Local Abbreviation vout := (Generic.vout as_multimap G).
Lemma out_H : out_of Hty = Some Z.
Proof. change (option_map snd (node_io Hty) = Some Z). now rewrite io_H. Qed.
Lemma out_C : out_of Cty = Some Z.
Proof. exact out_H. Qed.
Lemma out_h j : out_of (hty j) = Some (nth j (car cs) 0).
Proof. reflexivity. Qed.
Lemma vout_obj e : e <= Z -> vout e = None.
Proof. intros le. unfold Generic.vout. now rewrite look_obj. Qed.
Lemma vout_mid k : k < 2 + q -> vout (Z + 1 + k) = Some Z.
Proof.
  intros lt. unfold Generic.vout. destruct k as [|[|k]].
  - rewrite (look_mid 0 Hty) by reflexivity. exact out_H.
  - rewrite (look_mid 1 Hty) by reflexivity. exact out_H.
  - destruct (nth_error cl k) as [B|] eqn:e; [|apply nth_error_None in e; unfold q in *; lia].
    rewrite (look_mid (S (S k)) B) by exact e. apply cl_cell. now apply nth_error_In in e.
Qed.
Lemma vout_h j : j < m -> vout (Z + 3 + q + j) = Some (nth j (car cs) 0).
Proof. intros lt. unfold Generic.vout. now rewrite look_h. Qed.


Definition ptree : Generic.tr := Generic.Nd (Z + 1) (map (fun i => if nth i cs false then Generic.Nd (Z + 3 + q + rk cs i) [Generic.Lf] else Generic.Lf) (seq 0 n)).
Definition pleaves : list nat := map (fun i => if nth i cs false then n + rk cs i else i) (seq 0 n).
Definition hnodes := map (fun j => (Z + 3 + q + j, ([n + j], nth j (car cs) 0))) (seq 0 m).
Lemma tnodes_pat : Generic.nodes as_multimap G [Z + 2] = (Z + 1, (seq 0 n, Z)) :: hnodes.
Proof.
  unfold Generic.nodes. rewrite nodes_pat. cbn [app filter]. unfold Generic.mem. cbn [existsb].
  rewrite !Nat.eqb_refl. replace (Z + 1 =? Z + 2) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb orb].
  f_equal. apply forallb_filter_id. apply forallb_forall. intros [i io] h. unfold hnodes in h. apply in_map_iff in h as (j & [= <- _] & _).
  cbn [existsb]. replace (Z + 3 + q + j =? Z + 2) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.

Local Abbreviation producer := (Generic.producer as_multimap G [Z + 2]).
Lemma prod_Z : producer Z = Some (Z + 1, (seq 0 n, Z)).
Proof. unfold Generic.producer. rewrite tnodes_pat. cbn [find]. now rewrite Nat.eqb_refl. Qed.
Lemma prod_hn x : x <> Z -> producer x = find (fun '(_, (_, y)) => Nat.eqb x y) hnodes.
Proof. intros ne. unfold Generic.producer. rewrite tnodes_pat. cbn [find]. now replace (x =? Z) with false by (symmetry; now apply Nat.eqb_neq). Qed.
Lemma prod_car i : i < n -> nth i cs false = true -> producer i = Some (Z + 3 + q + rk cs i, ([n + rk cs i], i)).
Proof.
  intros lt e. destruct (car_rk cs i lt e) as [l1 l2]. rewrite prod_hn by (unfold Z; lia). unfold hnodes. rewrite find_map. cbn beta iota.
  replace (seq 0 m) with (seq 0 (length (car cs) - 0)) by (f_equal; unfold m; lia).
  replace (fun x : nat => i =? nth x (car cs) 0) with (fun x => nth (rk cs i) (car cs) 0 =? nth x (car cs) 0) by (now rewrite l2).
  rewrite (find_seq_nth (car cs) (rk cs i) (car_nodup cs) l1 0) by lia. cbn [option_map]. now rewrite l2.
Qed.
Lemma prod_none x : x <> Z -> ~ In x (car cs) -> producer x = None.
Proof.
  intros ne out. rewrite prod_hn by exact ne. unfold hnodes. rewrite find_map. rewrite find_none; [reflexivity|]. intros j i. apply Nat.eqb_neq. intros ->. apply out, nth_In. apply in_seq in i. unfold m in i. lia.
Qed.

Lemma inputs_pat : Generic.all_inputs as_multimap G [Z + 2] = seq 0 Z.
Proof.
  unfold Generic.all_inputs. rewrite tnodes_pat. cbn [flat_map]. unfold hnodes.
  replace (flat_map _ _) with (map (fun j => n + j) (seq 0 m)) by (induction (seq 0 m) as [|j l IH]; [reflexivity|]; cbn [map flat_map app]; now rewrite IH).
  rewrite map_add_seq', Nat.add_0_r, <- seq_app. reflexivity.
Qed.
Lemma outputs_pat : Generic.all_outputs as_multimap G [Z + 2] = Z :: car cs.
Proof.
  unfold Generic.all_outputs. rewrite tnodes_pat. cbn [map]. f_equal. unfold hnodes. rewrite map_map. cbn beta iota.
  fold m. replace m with (length (car cs)) by reflexivity. apply map_nth_seq.
Qed.


Hypothesis some_carry : 1 <= m.
Lemma linear_pat : Generic.linear as_multimap G [Z + 2] = true.
Proof.
  unfold Generic.linear. rewrite objs_pat, inputs_pat, outputs_pat. apply forallb_forall. intros x _.
  rewrite !andb_true_iff, !Nat.leb_le. split; apply count_nodup; [apply seq_NoDup|].
  constructor; [|apply car_nodup]. intros i. apply car_in in i. unfold Z, n in *. lia.
Qed.
Lemma grow_pat f : 1 + m <= f -> Generic.grow as_multimap G [Z + 2] (S f) Z = Some ptree.
Proof.
  intros le. cbn [Generic.grow]. rewrite prod_Z. unfold ptree.
  rewrite (all_some_map _ (fun i => if nth i cs false then Generic.Nd (Z + 3 + q + rk cs i) [Generic.Lf] else Generic.Lf)); [reflexivity|].
  intros i ii. apply in_seq in ii. destruct f as [|[|f]]; [lia|lia|]. cbn [Generic.grow].
  destruct (nth i cs false) eqn:ci.
  - rewrite prod_car by first [exact ci|unfold n in *; lia]. cbn [map Generic.all_some Generic.grow].
    destruct (car_rk cs i ltac:(unfold n in *; lia) ci) as [l1 _].
    rewrite prod_none; [reflexivity|unfold Z, m in *; lia|]. intros h. apply car_in in h. unfold n in *; lia.
  - rewrite prod_none; [reflexivity|unfold Z in *; lia|]. intros h. apply car_in in h. rewrite ci in h. now destruct h.
Qed.

Lemma leaves_pat f : 1 + m <= f -> Generic.leaves_of as_multimap G [Z + 2] (S f) Z = pleaves.
Proof.
  intros le. cbn [Generic.leaves_of]. rewrite prod_Z. unfold pleaves. apply flat_map_one.
  intros i ii. apply in_seq in ii. destruct f as [|[|f]]; [lia|lia|]. cbn [Generic.leaves_of].
  destruct (nth i cs false) eqn:ci.
  - rewrite prod_car by first [exact ci|unfold n in *; lia]. cbn [flat_map Generic.leaves_of].
    destruct (car_rk cs i ltac:(unfold n in *; lia) ci) as [l1 _].
    rewrite prod_none; [reflexivity|unfold Z, m in *; lia|]. intros h. apply car_in in h. unfold n in *; lia.
  - rewrite prod_none; [reflexivity|unfold Z in *; lia|]. intros h. apply car_in in h. rewrite ci in h. now destruct h.
Qed.
Lemma count_true : length (filter (fun i => nth i cs false) (seq 0 n)) = m.
Proof. reflexivity. Qed.
Lemma tnodes_count : length (Generic.tr_nodes ptree) = S m.
Proof.
  cbn [Generic.tr_nodes ptree length]. f_equal. rewrite <- count_true. induction (seq 0 n) as [|i l IH]; [reflexivity|].
  cbn [map flat_map filter]. destruct (nth i cs false); cbn [Generic.tr_nodes flat_map app length]; [now rewrite IH|exact IH].
Qed.
Lemma total_pat : Generic.total as_multimap G [Z + 2] = Some (ptree, pleaves, Z).
Proof.
  unfold Generic.total. rewrite linear_pat. cbn [negb]. rewrite objs_pat, inputs_pat.
  assert (roots : filter (fun x => negb (Generic.mem x (seq 0 Z))) (seq 0 (S Z)) = [Z]).
  { rewrite seq_S, filter_app. replace (filter _ (seq 0 Z)) with (@nil nat).
    - cbn [filter app]. replace (Generic.mem (0 + Z) (seq 0 Z)) with false; [reflexivity|].
      symmetry. apply Bool.not_true_iff_false. rewrite mem_iff, in_seq. lia.
    - symmetry. apply filter_none. intros x i. apply Bool.negb_false_iff, mem_iff. exact i. }
  rewrite roots. assert (ln : length (Generic.nodes as_multimap G [Z + 2]) = S m) by (rewrite tnodes_pat; cbn [length]; unfold hnodes; now rewrite length_map, length_seq).
  rewrite ln, grow_pat, leaves_pat by lia. rewrite tnodes_count, Nat.eqb_refl. cbn [andb].
  replace (forallb _ _) with true; [reflexivity|]. symmetry. apply forallb_forall. intros x ix. apply in_seq in ix.
  rewrite outputs_pat. apply orb_true_iff. destruct (Nat.eq_dec x Z) as [->|nz]; [right; apply mem_iff; now left|].
  destruct (Nat.ltb_spec x n) as [xn|xn].
  - destruct (nth x cs false) eqn:cx.
    + right. apply mem_iff. right. apply car_in. unfold n in *. split; [lia|exact cx].
    + left. apply mem_iff. unfold pleaves. apply in_map_iff. exists x. rewrite cx. split; [reflexivity|]. apply in_seq. lia.
  - left. apply mem_iff. unfold pleaves. apply in_map_iff. set (j := x - n). assert (jm : j < m) by (unfold j, Z in *; lia).
    destruct (nth_car cs j jm) as [l1 l2]. exists (nth j (car cs) 0). rewrite l2, rk_car by exact jm. split; [unfold j; lia|]. apply in_seq. unfold n in *. lia.
Qed.

Lemma hn_outs : map (fun '(_, (_, y)) => y) hnodes = car cs.
Proof. unfold hnodes. rewrite map_map. cbn beta iota. apply map_nth_seq. Qed.
Lemma outs_pat : Generic.firsts (map (fun '(_, (_, y)) => y) (Generic.all_nodes as_multimap G)) [] = Z :: car cs.
Proof.
  rewrite nodes_pat. fold hnodes. cbn [map app]. rewrite hn_outs. cbn [Generic.firsts Generic.mem existsb]. rewrite Nat.eqb_refl. cbn [orb].
  f_equal. apply firsts_nodup; [apply car_nodup|]. intros x i [<-|[]]. apply car_in in i. unfold Z, n in *. lia.
Qed.


Lemma vout_f : vout (Z + 1) = Some Z. Proof. rewrite <- (Nat.add_0_r (Z + 1)). apply vout_mid. lia. Qed.
Lemma vout_f' : vout (Z + 2) = Some Z. Proof. replace (Z + 2) with (Z + 1 + 1) by lia. apply vout_mid. lia. Qed.
Lemma vout_c k : k < q -> vout (Z + 3 + k) = Some Z. Proof. intros lt. replace (Z + 3 + k) with (Z + 1 + (2 + k)) by lia. apply vout_mid. lia. Qed.
Definition prep (e : nat) : nat := match vout e with Some y => match Generic.rep_of as_multimap G y with Some (r, _) => r | None => e end | None => e end.
Lemma prep_f : prep (Z + 1) = Z + 1.
Proof. unfold prep. rewrite vout_f, rep_Z. reflexivity. Qed.
Lemma prep_f' : prep (Z + 2) = Z + 1.
Proof. unfold prep. rewrite vout_f', rep_Z. reflexivity. Qed.
Lemma prep_c k : k < q -> prep (Z + 3 + k) = Z + 1.
Proof. intros lt. unfold prep. rewrite vout_c, rep_Z by exact lt. reflexivity. Qed.
Lemma prep_h j : j < m -> prep (Z + 3 + q + j) = Z + 3 + q + j.
Proof. intros lt. unfold prep. rewrite vout_h, rep_car by exact lt. reflexivity. Qed.
Lemma wparts_pat : Generic.wparts_of as_multimap G = Some {| Generic.w_tree := ptree; Generic.w_leaves := pleaves; Generic.w_root := Z; Generic.w_rep := prep; Generic.w_outs := Z :: car cs |}.
Proof.
  unfold Generic.wparts_of. cbv zeta. rewrite outs_pat. fold prep.
  replace (map fst (filter _ (Generic.all_nodes as_multimap G))) with [Z + 2].
  2:{ rewrite nodes_pat. fold hnodes. cbn [app filter]. rewrite vout_f, vout_f', rep_Z. cbn [negb]. rewrite Nat.eqb_refl.
      replace (Z + 1 =? Z + 2) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb map].
      rewrite filter_none; [reflexivity|]. intros x i. unfold hnodes in i. apply in_map_iff in i as (j & <- & ij). apply in_seq in ij.
      rewrite vout_h, rep_car by lia. cbn [negb]. now rewrite Nat.eqb_refl. }
  rewrite total_pat.
  replace (forallb _ (Generic.all_nodes as_multimap G)) with true.
  2:{ symmetry. rewrite nodes_pat. fold hnodes. cbn [app forallb snd]. rewrite rep_Z, io_eqb_refl'. cbn [andb].
      apply forallb_forall. intros x i. unfold hnodes in i. apply in_map_iff in i as (j & <- & ij). apply in_seq in ij. cbn [snd].
      rewrite rep_car by lia. apply io_eqb_refl'. }
  replace (length (Generic.objs G) + _ =? length (es G)) with true; [reflexivity|].
  symmetry. apply Nat.eqb_eq. rewrite objs_pat, es_pat, !filter_app, !length_app, filter_none.
  2:{ intros x i. apply in_map_iff in i as (? & <- & _). reflexivity. }
  rewrite forallb_filter_id with (l := map _ (seq 0 m)).
  2:{ apply forallb_forall. intros x i. apply in_map_iff in i as (j & <- & ij). apply in_seq in ij. rewrite out_h.
      apply mem_iff. right. apply nth_In. unfold m in ij. lia. }
  rewrite forallb_filter_id with (l := combine _ cl).
  2:{ apply forallb_forall. intros [e B] i. apply in_combine_r in i. destruct (cl_cell B i) as (_ & _ & _ & o).
      destruct B; [now destruct (cl_nonstar _ i)| |]; cbv beta iota; rewrite o; cbn [Generic.mem existsb]; now rewrite Nat.eqb_refl. }
  cbn [filter length]. rewrite out_H. cbn [Generic.mem existsb]. rewrite Nat.eqb_refl. cbn [orb]. unfold Hty. cbn [length].
  rewrite length_combine, !length_map, !length_seq. unfold q. lia.
Qed.

Definition child i : Generic.tr := if nth i cs false then Generic.Nd (Z + 3 + q + rk cs i) [Generic.Lf] else Generic.Lf.
Definition blk j : list Generic.witem := Generic.w_gap (Z + 1) j :: (if Nat.ltb j n then Generic.word_of (child j) else []).
Lemma word_go (l : list Generic.tr) k : (fix go (cs : list Generic.tr) (k : nat) : list Generic.witem := match cs with
      | [] => [] | c :: cs => Generic.word_of c ++ Generic.w_gap (Z + 1) (S k) :: go cs (S k) end) l k =
  concat (map (fun j => Generic.word_of (nth (j - k) l Generic.Lf) ++ [Generic.w_gap (Z + 1) (S j)]) (seq k (length l))).
Proof.
  revert k. induction l as [|c l IH]; intros k; [reflexivity|]. cbn [length seq map concat]. rewrite IH, Nat.sub_diag. cbn [nth].
  rewrite <- app_assoc. cbn [app]. f_equal. f_equal. f_equal. apply map_ext_in. intros j ij. apply in_seq in ij.
  replace (j - k) with (S (j - S k)) by lia. reflexivity.
Qed.
Lemma word_pat : Generic.word_of ptree = concat (map blk (seq 0 (S n))).
Proof.
  unfold ptree. cbn [Generic.word_of]. rewrite word_go, length_map, length_seq.
  rewrite (map_ext_in _ (fun j => Generic.word_of (child j) ++ [Generic.w_gap (Z + 1) (S j)])).
  2:{ intros j ij. apply in_seq in ij. rewrite Nat.sub_0_r, (nth_indep _ Generic.Lf (child 0)) by (rewrite length_map, length_seq; lia).
      rewrite map_nth, seq_nth by lia. reflexivity. }
  exact (rebracket (fun j => Generic.word_of (child j)) (Generic.w_gap (Z + 1)) n).
Qed.

Lemma child_word i : Generic.word_of (child i) = if nth i cs false then [Generic.w_gap (Z + 3 + q + rk cs i) 0; Generic.w_obj; Generic.w_gap (Z + 3 + q + rk cs i) 1] else [Generic.w_obj].
Proof. unfold child. destruct (nth i cs false); reflexivity. Qed.
Lemma in_blk j y : In y (blk j) -> y = Generic.w_gap (Z + 1) j \/ y = Generic.w_obj \/ exists k, y = Generic.w_gap (Z + 3 + q + rk cs j) k.
Proof.
  unfold blk. intros [<-|i]; [now left|]. right. destruct (Nat.ltb j n); [|destruct i]. rewrite child_word in i.
  destruct (nth j cs false); cbn in i; repeat destruct i as [<-|i]; try contradiction; eauto.
Qed.
Lemma objs_blk j : length (filter Generic.is_obj (blk j)) = if Nat.ltb j n then 1 else 0.
Proof. unfold blk. cbn [filter Generic.is_obj]. destruct (Nat.ltb j n); [rewrite child_word; destruct (nth j cs false)|]; reflexivity. Qed.
Lemma objs_blks a b : length (filter Generic.is_obj (concat (map blk (seq a b)))) = length (filter (fun j => Nat.ltb j n) (seq a b)).
Proof.
  revert a. induction b as [|b IH]; intros a; [reflexivity|]. cbn [seq map concat filter]. rewrite filter_app, length_app, objs_blk, IH.
  destruct (Nat.ltb a n); reflexivity.
Qed.
Lemma count_tail d : forall k, k + d = n -> length (filter (fun j => Nat.ltb j n) (seq k (S d))) = d.
Proof.
  induction d as [|d IH]; intros k e.
  - change (seq k 1) with [k]. cbn [filter]. replace (Nat.ltb k n) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
  - change (seq k (S (S d))) with (k :: seq (S k) (S d)). cbn [filter]. replace (Nat.ltb k n) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [length]. rewrite IH by lia. reflexivity.
Qed.

Lemma word_split kk : kk <= n -> Generic.word_of ptree = concat (map blk (seq 0 kk)) ++ Generic.w_gap (Z + 1) kk :: ((if Nat.ltb kk n then Generic.word_of (child kk) else []) ++ concat (map blk (seq (S kk) (n - kk)))).
Proof.
  intros le. rewrite word_pat. replace (S n) with (kk + S (n - kk)) by lia. rewrite seq_app. cbn [seq]. rewrite map_app, concat_app. cbn [map concat].
  unfold blk at 2. cbn [Nat.add app]. reflexivity.
Qed.
Lemma wcolumns_pat p kk : Generic.w_tree p = ptree -> kk <= n -> Generic.wcolumns as_multimap G p [(Z + 1, kk)] = Some ([Z], n - kk, n).
Proof.
  intros tp le. unfold Generic.wcolumns. rewrite tp. cbv zeta. pose proof (word_split kk le) as ws.
  set (A := concat (map blk (seq 0 kk))) in ws. set (B := (if Nat.ltb kk n then Generic.word_of (child kk) else []) ++ concat (map blk (seq (S kk) (n - kk)))) in ws.
  assert (others : forall y, In y A \/ In y B -> Generic.shape_at [(Z + 1, kk)] y = false).
  { intros y iy. assert (h : exists j, j <> kk /\ In y (blk j) \/ (In y (Generic.word_of (child kk)))).
    { destruct iy as [iy|iy].
      - unfold A in iy. apply in_concat in iy as (l & il & iy). apply in_map_iff in il as (j & <- & ij). apply in_seq in ij. exists j. left. split; [lia|exact iy].
      - unfold B in iy. apply in_app_iff in iy as [iy|iy].
        + exists 0. right. destruct (Nat.ltb kk n); [exact iy|destruct iy].
        + apply in_concat in iy as (l & il & iy). apply in_map_iff in il as (j & <- & ij). apply in_seq in ij. exists j. left. split; [lia|exact iy]. }
    clear iy. destruct h as (j & [[ne iy]|iy]).
    - destruct (in_blk j y iy) as [->|[->|[k ->]]]; cbn [Generic.shape_at existsb]; [|reflexivity|].
      + rewrite Nat.eqb_refl. cbn [andb]. rewrite orb_false_r. now apply Nat.eqb_neq.
      + replace (Z + 3 + q + rk cs j =? Z + 1) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
    - rewrite child_word in iy. destruct (nth kk cs false); cbn in iy; repeat destruct iy as [<-|iy]; try contradiction;
      cbn [Generic.shape_at existsb]; try reflexivity; replace (Z + 3 + q + rk cs kk =? Z + 1) with false by (symmetry; apply Nat.eqb_neq; lia); reflexivity. }
  rewrite ws, (unique_pos _ A _ B Generic.w_obj); [|cbn [Generic.shape_at existsb]; now rewrite !Nat.eqb_refl|exact others]. cbn [List.last].
  replace (existsb _ _) with false.
  2:{ symmetry. apply Bool.not_true_iff_false. rewrite existsb_exists. intros (i & _ & h). apply andb_true_iff in h as [h _].
      apply andb_true_iff in h as [h1 h2]. apply Nat.ltb_lt in h1, h2. lia. }
  rewrite Nat.sub_diag. cbn [seq flat_map]. rewrite nth_middle, vout_f. cbn [Generic.shape_at existsb orb]. rewrite !Nat.eqb_refl. cbn [andb orb app Generic.firsts Generic.mem existsb].
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn filter Generic.is_obj].
  rewrite <- ws, word_pat, objs_blks. rewrite (count_tail n 0) by lia.
  unfold B. rewrite filter_app, length_app, objs_blks. f_equal. f_equal.
  destruct (Nat.ltb_spec kk n).
  - rewrite child_word. replace (n - kk) with (S (n - S kk)) by lia. rewrite (count_tail (n - S kk) (S kk)) by lia.
    destruct (nth kk cs false); cbn [filter Generic.is_obj length]; reflexivity.
  - replace (n - kk) with 0 by lia. reflexivity.
Qed.

Lemma look_cl k : k < q -> exists B, In B cl /\ lookup G (Z + 3 + k) = Some B.
Proof.
  intros lt. destruct (nth_error cl k) as [B|] eqn:e; [|apply nth_error_None in e; unfold q in *; lia].
  exists B. split; [now apply nth_error_In in e|]. replace (Z + 3 + k) with (Z + 1 + S (S k)) by lia. now apply look_mid.
Qed.
Lemma inv_Z : Generic.in_vertex as_multimap G Z = seq (Z + 1) (2 + q).
Proof.
  unfold Generic.in_vertex. rewrite es_pat, !filter_app, filter_none.
  2:{ intros x i. apply in_map_iff in i as (? & <- & _). reflexivity. }
  cbn [filter]. rewrite out_H, Nat.eqb_refl. rewrite (filter_none _ (map _ (seq 0 m))).
  2:{ intros x i. apply in_map_iff in i as (j & <- & ij). apply in_seq in ij. rewrite out_h. apply Nat.eqb_neq.
      pose proof (proj1 (nth_car cs j ltac:(unfold m in ij; lia))). unfold Z, n in *. lia. }
  rewrite forallb_filter_id.
  2:{ apply forallb_forall. intros [e B] i. apply in_combine_r in i. destruct (cl_cell B i) as (_ & _ & _ & o). rewrite o. apply Nat.eqb_refl. }
  rewrite app_nil_r. cbn [map app fst]. unfold q. rewrite fst_combine_seq. cbn [seq Nat.add]. repeat f_equal; lia.
Qed.
Lemma inv_car j : j < m -> Generic.in_vertex as_multimap G (nth j (car cs) 0) = [Z + 3 + q + j].
Proof.
  intros lt. pose proof (proj1 (nth_car cs j lt)) as below. unfold Generic.in_vertex. rewrite es_pat, !filter_app, filter_none.
  2:{ intros x i. apply in_map_iff in i as (? & <- & _). reflexivity. }
  cbn [filter]. rewrite out_H. replace (nth j (car cs) 0 =? Z) with false by (symmetry; apply Nat.eqb_neq; unfold Z, n in *; lia).
  rewrite (filter_none _ (combine _ cl)).
  2:{ intros [e B] i. apply in_combine_r in i. destruct (cl_cell B i) as (_ & _ & _ & o). rewrite o. apply Nat.eqb_neq. unfold Z, n in *. lia. }
  cbn [app]. rewrite filter_map'. cbn beta iota. unfold hty, Generic.out_of. cbn [Generic.wbase Generic.node_io Generic.objects option_map snd].
  replace m with (length (car cs)) by reflexivity.
  rewrite (filter_ext _ (fun j' => Nat.eqb (nth j' (car cs) 0) (nth j (car cs) 0))) by (intros j'; apply Nat.eqb_sym).
  rewrite filter_seq_nth by (apply car_nodup || exact lt). reflexivity.
Qed.
Lemma look_f : lookup G (Z + 1) = Some Hty. Proof. rewrite <- (Nat.add_0_r (Z + 1)). now apply (look_mid 0). Qed.
Lemma look_f' : lookup G (Z + 2) = Some Hty. Proof. replace (Z + 2) with (Z + 1 + 1) by lia. now apply (look_mid 1). Qed.
Hypothesis some_cell : 1 <= q.
Lemma cells_Z : Generic.has_cells as_multimap G Z = true.
Proof.
  unfold Generic.has_cells. rewrite inv_Z. apply existsb_exists. exists (Z + 3 + 0). split; [apply in_seq; lia|].
  destruct (look_cl 0 some_cell) as (B & i & ->). apply cl_cell, i.
Qed.
Lemma cells_car j : j < m -> Generic.has_cells as_multimap G (nth j (car cs) 0) = false.
Proof. intros lt. unfold Generic.has_cells. rewrite inv_car by exact lt. cbn [existsb]. rewrite look_h by exact lt. reflexivity. Qed.
Hypothesis gvalid : Generic.gap_valid n g = true.
Lemma shape_Z : Generic.shape_places as_multimap G Z = Some (Z + 1, [n - Generic.gap_pos n g]).
Proof.
  unfold Generic.shape_places. rewrite rep_Z. cbv zeta. rewrite inv_Z, length_seq. change (2 + q) with (S (S q)). cbn [seq flat_map]. rewrite look_f.
  replace (S (Z + 1)) with (Z + 2) by lia. rewrite look_f'. assert (wh : Generic.wcell Hty = false) by reflexivity. rewrite !wh. cbn [app]. replace (S (Z + 2)) with (Z + 3) by lia.
  rewrite (flat_map_one _ (fun _ => g)).
  2:{ intros x [l1 l2]%in_seq. destruct (look_cl (x - (Z + 3)) ltac:(lia)) as (B & i & e). replace (Z + 3 + (x - (Z + 3))) with x in e by lia.
      rewrite e. destruct (cl_cell B i) as (w & gp & _). now rewrite w, gp. }
  rewrite map_const, length_seq. destruct q as [|q'] eqn:eq; [lia|]. cbn [repeat]. rewrite gvalid, andb_true_r.
  replace (forallb (Nat.eqb g) (g :: repeat g q')) with true; [reflexivity|]. symmetry. apply forallb_forall. intros x [e|e]; [subst x|apply repeat_spec in e; subst x]; apply Nat.eqb_refl.
Qed.

Local Abbreviation value := (Generic.value rule sh as_multimap).
Lemma value_var e B xs y f : lookup G e = Some B -> node_io B = Some (xs, y) -> value (S f) G (var e) = Some (Generic.Nd e (repeat Generic.Lf (length xs))).
Proof. intros l io. cbn [Generic.value]. rewrite l. change (Generic.node_io as_multimap B) with (node_io B). now rewrite io. Qed.
Lemma value_psub f i cur sa Zt ft gt fv gv : length cur = n -> i < n -> value f G ft = Some fv -> value f G gt = Some gv ->
  value (S f) G (psub_at m_mm i n cur sa Zt ft gt) = match nl gv (S i) fv with Some (v, _) => Some v | None => None end.
Proof.
  intros lc lt vf vg. unfold psub_at. cbn [Generic.value as_multimap]. rewrite sub_terms_sb.
  replace (i + (n - S i) + 0 + 3) with (n + 2) by lia. replace (i + (n - S i) + 0 + 4) with (n + 3) by lia.
  assert (lp : length (firstn i cur ++ [nth i cur (var 0)] ++ skipn (S i) cur) = n) by (rewrite !length_app, length_firstn, length_skipn; cbn; lia).
  replace (firstn i cur ++ [nth i cur (var 0)] ++ skipn (S i) cur ++ [nth i sa (var 0); Zt; ft; gt])
    with ((firstn i cur ++ [nth i cur (var 0)] ++ skipn (S i) cur) ++ [nth i sa (var 0); Zt; ft; gt]) by now rewrite <- !app_assoc.
  rewrite !nth_error_app2 by lia. rewrite lp.
  replace (n + 2 - n) with 2 by lia. replace (n + 3 - n) with 3 by lia. cbn [nth_error]. rewrite vf, vg. reflexivity.
Qed.

Definition kids k := map (fun i => if Nat.ltb i k then child i else Generic.Lf) (seq 0 n).
Lemma kids_single k : Forall single (kids k).
Proof.
  apply Forall_forall. unfold kids. intros t (i & <- & _)%in_map_iff. destruct (Nat.ltb i k); [|now left].
  unfold child. destruct (nth i cs false); [right; eexists; reflexivity|now left].
Qed.
Lemma kids_length k : length (kids k) = n.
Proof. unfold kids. now rewrite length_map, length_seq. Qed.
Lemma seq_split k : k < n -> seq 0 n = seq 0 k ++ k :: seq (S k) (n - S k).
Proof. intros lt. replace n with (k + S (n - S k)) at 1 by lia. now rewrite seq_app. Qed.
Lemma kids_nth k : k < n -> nth k (kids k) Generic.Lf = Generic.Lf.
Proof.
  intros lt. unfold kids. rewrite (seq_split k lt), map_app, app_nth2 by (rewrite length_map, length_seq; lia).
  rewrite length_map, length_seq, Nat.sub_diag. cbn [nth map]. now rewrite Nat.ltb_irrefl.
Qed.
Lemma kids_step k : k < n -> firstn k (kids k) ++ child k :: skipn (S k) (kids k) = kids (S k).
Proof.
  intros lt. unfold kids. rewrite (seq_split k lt), !map_app. cbn [map].
  rewrite firstn_app, length_map, length_seq, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 by (rewrite length_map, length_seq; lia).
  rewrite skipn_app, length_map, length_seq, skipn_all2 by (rewrite length_map, length_seq; lia).
  replace (S k - k) with 1 by lia. cbn [skipn app]. rewrite (proj2 (Nat.ltb_lt k (S k))) by lia. f_equal.
  - apply map_ext_in. intros i [_ li]%in_seq. rewrite (proj2 (Nat.ltb_lt i k)), (proj2 (Nat.ltb_lt i (S k))) by lia. reflexivity.
  - f_equal. apply map_ext_in. intros i [li _]%in_seq. rewrite (proj2 (Nat.ltb_ge i k)), (proj2 (Nat.ltb_ge i (S k))) by lia. reflexivity.
Qed.
Lemma kids_skip k : k < n -> nth k cs false = false -> kids k = kids (S k).
Proof.
  intros lt e. unfold kids. apply map_ext_in. intros i [_ li]%in_seq. destruct (Nat.ltb_spec i k), (Nat.ltb_spec i (S k)); try lia; try reflexivity.
  replace i with k by lia. unfold child. now rewrite e.
Qed.

Definition src : list (Tm K) := map (fun i => if nth i cs false then var (n + rk cs i) else var i) (seq 0 n).
Definition hs i : Tm K := var (Z + (3 + q) + rk cs i).
Lemma hs_eq i : hs i = var (Z + 3 + q + rk cs i).
Proof. unfold hs. f_equal. lia. Qed.
Definition lstep (cf : list (Tm K) * Tm K) (i : nat) : list (Tm K) * Tm K := let '(cur, f) := cf in
  if carries (nth i (ps_of cs) p_const) then (firstn i cur ++ [nth i src (var 0)] ++ skipn (S i) cur, psub_at m_mm i n cur src (var Z) f (hs i))
  else (cur, f).
Lemma L_fold t : lpre m_mm (ps_of cs) src (map var (seq 0 n)) hs (var Z) t = snd (fold_left lstep (seq 0 n) (map var (seq 0 n), t)).
Proof. unfold lpre, ps_of. rewrite length_map. reflexivity. Qed.
Lemma value_fold r k : lookup G r = Some Hty -> k <= n -> exists f, value f G (snd (fold_left lstep (seq 0 k) (map var (seq 0 n), var r))) = Some (Generic.Nd r (kids k)) /\
  length (fst (fold_left lstep (seq 0 k) (map var (seq 0 n), var r))) = n.
Proof.
  intros lr. induction k as [|k IH]; intros le.
  - exists 1. cbn [seq fold_left fst snd]. split; [|now rewrite length_map, length_seq].
    rewrite (value_var r Hty (seq 0 n) Z 0 lr io_H). unfold kids. rewrite <- map_const. do 2 f_equal. 
  - destruct (IH ltac:(lia)) as (f & vf & lc). rewrite seq_S, fold_left_app, Nat.add_0_l. cbn [fold_left].
    destruct (fold_left lstep (seq 0 k) (map var (seq 0 n), var r)) as [cur t] eqn:ef. cbn [fst snd] in vf, lc. cbn [lstep].
    rewrite ps_nth. destruct (nth k cs false) eqn:ek. all: cbv beta iota.
    + destruct (car_rk cs k ltac:(lia) ek) as [lt _]. fold m in lt. cbn [fst snd]. exists (S (S (Nat.max f 1))). split; [|rewrite !length_app, length_firstn, length_skipn; cbn; lia].
      assert (vh : value (S (Nat.max f 1)) G (hs k) = Some (child k)).
      { rewrite hs_eq. unfold child. rewrite ek. rewrite (value_var _ _ [n + rk cs k] (nth (rk cs k) (car cs) 0) (Nat.max f 1) (look_h _ lt) (io_h _)). reflexivity. }
      rewrite (value_psub (S (Nat.max f 1)) k cur src (var Z) t (hs k) _ _ lc ltac:(lia) (Generic.value_more rule sh as_multimap f G t _ (S (Nat.max f 1)) vf ltac:(left; lia)) vh).
      rewrite nl_node, ngo_fill by first [exact (kids_single k) | rewrite kids_length; lia | apply kids_nth; lia]. now rewrite kids_step by lia.
    + cbn [fst snd]. exists f. split; [|exact lc]. now rewrite <- (kids_skip k ltac:(lia) ek).
Qed.

Lemma kids_all : kids n = map child (seq 0 n).
Proof. unfold kids. apply map_ext_in. intros i [_ li]%in_seq. now rewrite (proj2 (Nat.ltb_lt i n)) by lia. Qed.
Definition Lf_ (t : Tm K) := lpre m_mm (ps_of cs) src (map var (seq 0 n)) hs (var Z) t.
Lemma vvalue_L r : lookup G r = Some Hty -> Generic.vvalue rule sh as_multimap G (Lf_ (var r)) = Some (Generic.Nd r (map child (seq 0 n))).
Proof.
  intros lr. destruct (value_fold r n lr (le_n n)) as (f & vf & _). rewrite <- kids_all. unfold Lf_. rewrite L_fold.
  exact (Generic.vvalue_of rule sh as_multimap _ _ _ _ vf).
Qed.
Definition A1 : Ty K := arrg (arr star (lgen m_mm n src) (var Z)) (Lf_ (var (Z + 1))) (Lf_ (var (Z + 2))) g.
Lemma src_eq : src = map var pleaves.
Proof. unfold src, pleaves. rewrite map_map. apply map_ext. intros i. now destruct (nth i cs false). Qed.
Lemma io_base : node_io (arr star (lgen m_mm n src) (var Z)) = Some (pleaves, Z).
Proof. cbn [Generic.node_io lgen Generic.objects as_multimap]. rewrite sub_terms_sb, src_eq, all_some_vars. reflexivity. Qed.
Lemma gap_le : Generic.gap_pos n g <= n.
Proof. pose proof gvalid as h. unfold Generic.gap_valid, Generic.gap_pos in *. destruct g as [|[|k]]; try lia. apply orb_true_iff in h as [h|h]; [apply Nat.leb_le in h|apply Nat.ltb_lt in h]; lia. Qed.
Lemma cells_outs : filter (Generic.has_cells as_multimap G) (Z :: car cs) = [Z].
Proof.
  cbn [filter]. rewrite cells_Z. f_equal. rewrite <- (map_nth_seq (car cs)). rewrite filter_none; [reflexivity|].
  intros x (j & <- & [_ lj]%in_seq)%in_map_iff. now apply cells_car.
Qed.
Lemma tmap_ptree r : prep r = Z + 1 -> Generic.tr_map prep (Generic.Nd r (map child (seq 0 n))) = ptree.
Proof.
  intros e. cbn [Generic.tr_map]. rewrite e, map_map. unfold ptree. f_equal. apply map_ext_in. intros i [_ li]%in_seq.
  unfold child. destruct (nth i cs false) eqn:ei; [|reflexivity]. cbn. destruct (car_rk cs i li ei) as [lt _]. now rewrite prep_h.
Qed.

Definition P : Generic.wparts := {| Generic.w_tree := ptree; Generic.w_leaves := pleaves; Generic.w_root := Z; Generic.w_rep := prep; Generic.w_outs := Z :: car cs |}.
Definition env := Generic.make_env as_multimap G P [Z].
Definition Lq := Generic.ws_obj 0 :: Generic.ws_obj 1 :: map Generic.ws_entry (seq (Z + 1) (2 + q)).
Lemma layout_pat : Generic.wlayout as_multimap G [Z] = Lq.
Proof. unfold Generic.wlayout. cbn [length seq flat_map nth_error]. rewrite inv_Z, app_nil_r. reflexivity. Qed.
Lemma index_entry r : forall s k, k < r -> Generic.wslot_index (Generic.ws_entry (s + k)) (map Generic.ws_entry (seq s r)) = Some k.
Proof.
  induction r as [|r IH]; intros s k lt; [lia|]. cbn [seq map Generic.wslot_index Generic.wslot_eqb]. destruct k as [|k].
  - now rewrite Nat.add_0_r, Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq _ _)) by lia. replace (s + S k) with (S s + k) by lia. now rewrite IH by lia.
Qed.
Lemma neq_b a b : a <> b -> Nat.eqb a b = false.
Proof. apply Nat.eqb_neq. Qed.
Lemma env_obj0 : Generic.e_obj env 0 = 0. Proof. unfold env, Generic.make_env. cbn [Generic.e_obj]. rewrite layout_pat. reflexivity. Qed.
Lemma env_obj1 : Generic.e_obj env 1 = 1. Proof. unfold env, Generic.make_env. cbn [Generic.e_obj]. rewrite layout_pat. reflexivity. Qed.
Lemma env_slot k : k < 2 + q -> Generic.e_slot env (Z + 1 + k) = Some (2 + k).
Proof.
  intros lt. unfold env, Generic.make_env. cbn [Generic.e_slot]. rewrite layout_pat. unfold Lq. cbn [Generic.wslot_index Generic.wslot_eqb].
  now rewrite index_entry by exact lt.
Qed.
Lemma env_io : Generic.e_io env = (pleaves, Z). Proof. reflexivity. Qed.
Lemma env_col : Generic.e_col env Z = Some 0. Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma env_m : Generic.e_m env = 1. Proof. reflexivity. Qed.
Lemma pleaves_neq : Generic.list_eqb (seq 0 n) pleaves = false.
Proof.
  destruct (Generic.list_eqb (seq 0 n) pleaves) eqn:e; [|reflexivity]. apply list_eqb_sound in e. exfalso.
  destruct (nth_car cs 0 ltac:(fold m; lia)) as [li ei]. set (i := nth 0 (car cs) 0) in *.
  assert (h := f_equal (fun l => nth_error l i) e). cbn beta in h. unfold pleaves in h.
  rewrite nth_error_map, !nth_error_seq in h. fold n in li. destruct (Nat.ltb_spec i n); [|lia]. cbn in h. rewrite ei in h. injection h. lia.
Qed.

Local Abbreviation wty := (Generic.wty rule sh as_multimap).
Local Abbreviation wtm := (Generic.wtm rule sh as_multimap).
Lemma wty_H f : wty (S f) G env Hty = Some (arr star (var 0) (var 1)).
Proof.
  unfold Hty at 1. cbn [Generic.wty]. fold Hty. rewrite io_H, env_io. unfold Generic.io_eqb. cbn [fst snd]. rewrite pleaves_neq. cbn [andb snd].
  rewrite env_col, env_obj0. change (S 0) with 1. now rewrite env_obj1.
Qed.
Lemma wtm_slot f k : k < 2 + q -> wtm (S f) G env (var (Z + 1 + k)) = Some (var (2 + k)).
Proof. intros lt. cbn [Generic.wtm]. now rewrite env_slot. Qed.
Lemma wty_arrg f C x y k' a b k : wty (S f) G env (arrg (arrg C x y k') a b k) =
  match wty f G env (arrg C x y k'), wtm f G env a, wtm f G env b with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end.
Proof. reflexivity. Qed.
Lemma wty_C f : wty (S (S f)) G env Cty = Some (arr (arr star (var 0) (var 1)) (var 2) (var 3)).
Proof.
  unfold Cty at 1. unfold Hty at 1. rewrite wty_arrg. fold Hty. rewrite wty_H. rewrite <- (Nat.add_0_r (Z + 1)) at 1. replace (Z + 2) with (Z + 1 + 1) by lia. rewrite (wtm_slot _ 0), (wtm_slot _ 1) by lia.
  reflexivity.
Qed.

(* The column of cells at height i + 1: c₀ := c, and c_{i+1} : c_i →_g c_i′ *)
Fixpoint Ck (i : nat) : Ty K := match i with 0 => Cty | S i => arrg (Ck i) (var (Z + 3 + 2 * i)) (var (Z + 4 + 2 * i)) g end.
Fixpoint Bk (i : nat) : Ty K := match i with 0 => arr (arr star (var 0) (var 1)) (var 2) (var 3) | S i => arr (Bk i) (var (4 + 2 * i)) (var (5 + 2 * i)) end.
Lemma Ck_arrg i : exists C x y k, Ck i = arrg C x y k.
Proof. destruct i; cbn [Ck]; [unfold Cty|]; eauto. Qed.
Lemma wty_Ck i : 2 * i <= q -> forall f, i + 1 <= f -> wty (S f) G env (Ck i) = Some (Bk i).
Proof.
  induction i as [|i IH]; intros le f lf.
  - destruct f as [|f]; [lia|]. apply wty_C.
  - destruct f as [|f]; [lia|]. cbn [Ck]. destruct (Ck_arrg i) as (C & x & y & k & e). rewrite e, wty_arrg, <- e, IH by lia.
    replace (Z + 3 + 2 * i) with (Z + 1 + (2 + 2 * i)) by lia. replace (Z + 4 + 2 * i) with (Z + 1 + (3 + 2 * i)) by lia.
    destruct f as [|f]; [lia|]. rewrite !wtm_slot by lia. cbn [Bk]. repeat f_equal; lia.
Qed.
Lemma wtm_nonvar f t : (forall p, t <> var p) -> wtm (S f) G env t =
  match Generic.vvalue rule sh as_multimap G t with
  | Some v =>
      let p := Generic.e_parts env in
      if Generic.tr_eqb (Generic.tr_map (Generic.w_rep p) v) (Generic.w_tree p) then
        match Generic.all_some (map (fun y => match find (fun n => match Generic.vout as_multimap G n with Some y' => Nat.eqb y y' | None => false end) (Generic.tr_nodes v) with
                                 Some n => option_map var (Generic.e_slot env n) | None => None end) (Generic.e_cols env)) with
        | Some ns => Generic.chain_of env ns | None => None end
      else None
  | None => match t with var _ => None | _ => wtm (S f) G env t end end.
Proof. intros h. destruct t as [p| |]; [now destruct (h p)| |]; cbn [Generic.wtm]; destruct (Generic.vvalue _ _ _ _ _); reflexivity. Qed.
Lemma vvalue_var p : Generic.vvalue rule sh as_multimap G (var p) = None \/ exists k, Generic.vvalue rule sh as_multimap G (var p) = Some (Generic.Nd p (repeat Generic.Lf k)).
Proof.
  unfold Generic.vvalue. cbn [Generic.tdepth Generic.value]. destruct (lookup G p); [|now left].
  destruct (Generic.node_io _ t) as [[xs y]|]; [right; eexists; reflexivity|now left].
Qed.
Lemma L_nonvar r : lookup G r = Some Hty -> forall p, Lf_ (var r) <> var p.
Proof.
  intros lr p e. pose proof (vvalue_L r lr) as v. rewrite e in v. destruct (vvalue_var p) as [h|[k h]]; rewrite h in v; [discriminate|].
  injection v as _ v. destruct (nth_car cs 0 ltac:(fold m; lia)) as [li ei]. set (i := nth 0 (car cs) 0) in *.
  assert (hi : In (child i) (repeat Generic.Lf k)) by (rewrite v; apply in_map, in_seq; fold n in li; lia).
  apply repeat_spec in hi. unfold child in hi. now rewrite ei in hi.
Qed.
Lemma wtm_L f k : k < 2 -> wtm (S f) G env (Lf_ (var (Z + 1 + k))) = Some (var (2 + k)).
Proof.
  intros lt. assert (lr : lookup G (Z + 1 + k) = Some Hty) by (destruct k as [|[|]]; try lia; [rewrite Nat.add_0_r; exact look_f|replace (Z + 1 + 1) with (Z + 2) by lia; exact look_f']).
  rewrite wtm_nonvar by (now apply L_nonvar). rewrite (vvalue_L _ lr). cbv zeta. change (Generic.e_parts env) with P. cbn [Generic.w_rep Generic.w_tree P].
  rewrite tmap_ptree by (destruct k as [|[|]]; try lia; [rewrite Nat.add_0_r; exact prep_f|replace (Z + 1 + 1) with (Z + 2) by lia; exact prep_f']).
  rewrite tr_eqb_refl. change (Generic.e_cols env) with [Z]. cbn [map Generic.tr_nodes find].
  rewrite (vout_mid k) by lia. rewrite Nat.eqb_refl, env_slot by lia. reflexivity.
Qed.
Lemma wty_A f : wty (S (S f)) G env A1 = Some (arr (arr star (var 0) (var 1)) (var 2) (var 3)).
Proof.
  unfold A1. rewrite wty_arrg. cbn [Generic.wty]. rewrite io_base, env_io, io_eqb_refl', env_obj0, env_m, env_obj1.
  rewrite <- (Nat.add_0_r (Z + 1)) at 1. replace (Z + 2) with (Z + 1 + 1) by lia. rewrite (wtm_L _ 0), (wtm_L _ 1) by lia. reflexivity.
Qed.

Lemma forall_car : forallb (fun y => Generic.mem y [Z] || Nat.eqb (length (Generic.in_vertex as_multimap G y)) 1) (car cs) = true.
Proof.
  apply forallb_forall. rewrite <- (map_nth_seq (car cs)). intros x (j & <- & [_ lj]%in_seq)%in_map_iff.
  rewrite inv_car by exact lj. apply orb_true_r.
Qed.
Lemma map_cells (F : Ty K -> option (Ty K)) : map (fun sl => match sl with Generic.ws_obj _ => Some star | Generic.ws_entry e => match lookup G e with Some B => F B | None => None end end) (map Generic.ws_entry (seq (Z + 3) q)) = map F cl.
Proof.
  rewrite map_map. transitivity (map (fun k => F (nth k cl star)) (seq 0 q)).
  - rewrite <- (Nat.add_0_r (Z + 3)) at 1. rewrite <- map_add_seq', map_map. apply map_ext_in. intros k [_ lk]%in_seq.
    destruct (nth_error cl k) as [B|] eqn:e; [|apply nth_error_None in e; unfold q in *; lia].
    replace (Z + 3 + k) with (Z + 1 + S (S k)) by lia. rewrite (look_mid (S (S k)) B e). now rewrite (nth_error_nth _ _ _ e).
  - rewrite <- (map_map (fun k => nth k cl star) F). f_equal. unfold q. clear. induction cl as [|B l IH]; [reflexivity|]. cbn [length seq map nth]. f_equal.
    rewrite <- seq_shift, map_map. exact IH.
Qed.
Theorem reading_gen A0 f Tc A' : Generic.wcell A0 = true -> Generic.wbase as_multimap A0 = Some (pleaves, Z) -> Generic.wgap A0 = Some g ->
  Generic.wfuel G A0 = S f -> Generic.all_some (map (wty (S f) G env) cl) = Some Tc -> wty (S f) G env A0 = Some A' ->
  Generic.word_reading rule sh as_multimap G A0 =
  let '(Th, A'', xs) := Generic.sorted_reading (fold_left extend (star :: star :: arr star (var 0) (var 1) :: arr star (var 0) (var 1) :: Tc) empty) A' in
  if globular_accept Th A'' then Some (Th, A'', map (fun x => match nth_error Lq x with Some (Generic.ws_entry e) => Some e | _ => None end) xs) else None.
Proof.
  intros wc wb wg ef tc ta. unfold Generic.word_reading. rewrite wc. cbn [negb]. rewrite wparts_pat, wb.
  cbn [Generic.w_leaves Generic.w_root Generic.w_outs]. rewrite io_eqb_refl'. cbn [negb]. rewrite cells_outs. cbn [map]. rewrite shape_Z.
  cbn [Generic.all_some option_map Generic.assignments flat_map map app Generic.first_some].
  rewrite (wcolumns_pat _ (n - Generic.gap_pos n g)) by (reflexivity || pose proof gap_le; lia).
  cbn [forallb]. rewrite wg, forall_car, gvalid. change (Generic.mem Z [Z]) with (Nat.eqb Z Z || false). rewrite Nat.eqb_refl. replace (n - (n - Generic.gap_pos n g)) with (Generic.gap_pos n g) by (pose proof gap_le; lia).
  rewrite Nat.eqb_refl. cbn [orb andb]. change (Generic.make_env as_multimap G _ [Z]) with env. rewrite layout_pat. unfold Lq. rewrite ef.
  change (2 + q) with (S (S q)). cbn [seq map]. replace (S (Z + 1)) with (Z + 2) by lia. replace (S (Z + 2)) with (Z + 3) by lia.
  rewrite look_f, look_f', !wty_H, (map_cells (wty (S f) G env)). cbn [Generic.all_some]. rewrite tc, ta. cbn [option_map].
  unfold Lq. change (2 + q) with (S (S q)). cbn [seq map]. replace (S (Z + 1)) with (Z + 2) by lia. replace (S (Z + 2)) with (Z + 3) by lia.
  destruct (Generic.sorted_reading _ _) as [[Th A''] xs]. destruct (globular_accept Th A''); reflexivity.
Qed.
Lemma togo_pat : (forall B, In B cl -> match B with eqv _ _ _ => False | _ => True end) -> forall c, Contract.to_go all G (ids (len G)) c = false.
Proof.
  intros h c. unfold Contract.to_go. replace (match lookup G c with Some (eqv _ _ _) => true | _ => false end) with false; [now rewrite !andb_false_r|].
  rewrite lookup_cx. destruct (nth_error pbase c) as [B|] eqn:e; [|reflexivity]. apply nth_error_In in e. unfold pbase in e.
  rewrite !in_app_iff in e. destruct e as [e|[e|[e|[e|e]]]].
  - apply repeat_spec in e. now subst.
  - apply repeat_spec in e. now subst.
  - destruct e as [<-|[<-|[<-|[]]]]; reflexivity.
  - specialize (h B e). destruct B; [reflexivity|reflexivity|contradiction].
  - apply in_map_iff in e as (j & <- & _). reflexivity.
Qed.
Lemma subst_Hty s : (forall i, i <= Z -> sub_lookup s i = var i) -> subst_ty Hty s = Hty.
Proof.
  intros h. unfold Hty, lgen, sb. cbn [subst_ty subst_tm]. rewrite compose_fold, h by lia. cbn [compose]. do 4 f_equal. rewrite map_map.
  apply map_ext_in. intros i [_ li]%in_seq. cbn [subst_tm]. apply h. unfold Z. lia.
Qed.
Lemma subst_hty s j : j < m -> (forall i, i <= Z -> sub_lookup s i = var i) -> subst_ty (hty j) s = hty j.
Proof.
  intros lt h. unfold hty. cbn [subst_ty subst_tm]. pose proof (proj1 (nth_car cs j lt)). rewrite !h by (unfold Z, n, m in *; lia). reflexivity.
Qed.
Lemma wty_hty f j : j < m -> wty (S f) G env (hty j) = None.
Proof.
  intros lt. unfold hty at 1. cbn [Generic.wty]. fold (hty j). rewrite io_h, env_io. unfold Generic.io_eqb. cbn [fst snd].
  pose proof (proj1 (nth_car cs j lt)). rewrite (proj2 (Nat.eqb_neq (nth j (car cs) 0) Z)) by (unfold Z, n in *; lia). rewrite andb_false_r.
  cbn. rewrite (proj2 (Nat.eqb_neq (nth j (car cs) 0) Z)) by (unfold Z, n in *; lia). reflexivity.
Qed.

Lemma pure_pat : pure_ctx G = false.
Proof. unfold cx. rewrite pure_fold. cbn [pure_ctx andb]. unfold pbase. rewrite !forallb_app. cbn [forallb]. replace (pure_ty Hty) with false by reflexivity. now rewrite !andb_false_r. Qed.

End Pat.

(* The reading of a whisker at a lower height, inside the reading of a pattern: the
   inner pattern over the column cl_i is read as in [reading_gen], and its arguments
   through the outer context, over the column cl_o *)
Local Abbreviation wty := (Generic.wty rule sh as_multimap).
Local Abbreviation wtm := (Generic.wtm rule sh as_multimap).
(* The body of [Generic.wtm] at a plain coherence that has no value, read at its
   contraction (D, A, keep): a copy of the source, so that it can be named *)
Definition wbody (F : nat) (G : Ctx K) (env : Generic.wenv) (D : Ctx K) (A : Ty K) (keep s0 : Sub K) : option (Tm K) :=
          match Generic.all_some (map (Generic.kept keep s0) (seq 0 (sub_len keep))) with None => None | Some given =>
          let s := fold_left sub_extend given sub_empty in
          let args := Generic.sub_terms s in
          let objs_here := map (Generic.e_obj env) (seq 0 (S (Generic.e_m env))) in
          match Generic.wparts_of as_multimap D with
          | Some pD =>
              (* the columns from a to b that a vertex of D covers, read off the type of
                 its first node; or none, for a node without cells sent to the rest *)
              let span y := match Generic.rep_of as_multimap D y with
                | Some (n, _) => match lookup D n, nth_error args n with
                    | Some Bn, Some an =>
                        match wty F G env (subst_ty Bn s) with
                        | Some (arrg star (var a) (var b) 0) =>
                            match Generic.index_of a objs_here, Generic.index_of b objs_here with Some ja, Some jb => Some (Some (ja, jb)) | _, _ => None end
                        | _ => match an with
                            | var mm => match Generic.vout as_multimap G mm with
                                | Some ym => match Generic.e_col env ym with
                                    | None => if Generic.has_cells as_multimap D y then None else Some None
                                    | Some _ => None end
                                | None => None end
                            | _ => None end end
                    | _, _ => None end
                | None => None end in
              match Generic.all_some (map (fun y => option_map (fun sp => (y, sp)) (span y)) (Generic.w_outs pD)) with
              | Some sps =>
                  let inside := flat_map (fun '(y, sp) => match sp with Some (a, b) => [(a, b, y)] | None => [] end) sps in
                  (* the vertices of D that cover columns, in the order of the chain, cover it with no gap *)
                  let ordered := flat_map (fun j => match find (fun '(a, _, _) => Nat.eqb a j) inside with Some c => [c] | None => [] end) (seq 0 (Generic.e_m env)) in
                  let fix tiles (j : nat) (xs : list (nat * nat * nat)) : bool := match xs with
                    | [] => Nat.eqb j (Generic.e_m env) | (a, b, _) :: xs => Nat.eqb a j && Nat.ltb a b && tiles b xs end in
                  if tiles 0 ordered && Nat.eqb (length ordered) (length inside) &&
                     (* as in word_reading: a vertex of D outside the columns has one node *)
                     forallb (fun '(y, sp) => match sp with Some _ => true | None => Nat.eqb (length (Generic.in_vertex as_multimap D y)) 1 end) sps then
                    let colsD := map (fun '(_, _, y) => y) ordered in
                    let starts := map (fun '(a, _, _) => a) ordered in
                    let envD := Generic.make_env as_multimap D pD colsD in
                    let lD := Generic.wlayout as_multimap D colsD in
                    match Generic.all_some (map (fun sl => match sl with
                             | Generic.ws_obj _ => Some star
                             | Generic.ws_entry e => match lookup D e with Some Be => wty F D envD Be | None => None end end) lD),
                          wty F D envD A,
                          Generic.all_some (map (fun sl => match sl with
                             | Generic.ws_obj j => Some (var (Generic.e_obj env (match nth_error starts j with Some a => a | None => Generic.e_m env end)))
                             | Generic.ws_entry e => match nth_error args e with Some a => wtm F G env a | None => None end end) lD) with
                    | Some Ts, Some A', Some args' =>
                        let '(Th, A'', xs) := Generic.sorted_reading (fold_left extend Ts empty) A' in
                        if globular_accept Th A'' then
                          Some (coh_ m_rule Th A'' (arguments (map (fun x => match nth_error args' x with Some a => a | None => var 0 end) xs)))
                        else None
                    | _, _, _ => None end
                  else None
              | None => None end
          | None => None end end.
Lemma wtm_former F G env k Dx Ax D A keep s0 :
  Generic.vvalue rule sh as_multimap G (former k (d_ctx Dx [] (d_ty Ax (d_ctx D [] (d_ty A (d_sub keep d_nil))))) s0) = None ->
  Generic.is_plain rule sh k = true ->
  wtm (S F) G env (former k (d_ctx Dx [] (d_ty Ax (d_ctx D [] (d_ty A (d_sub keep d_nil))))) s0) = wbody F G env D A keep s0.
Proof. intros v p. cbn [Generic.wtm]. rewrite v, p. reflexivity. Qed.
Section Whisker.
Variables (cs : list bool) (g : nat) (ci co : list (Ty K)).
Local Abbreviation Z := (length cs + length (car cs)).
Hypothesis ci_cell : forall B, In B ci -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some Z.
Hypothesis co_cell : forall B, In B co -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some Z.
Hypothesis ci_plain : forall B, In B ci -> match B with eqv _ _ _ => False | _ => True end.
Hypothesis some_carry : 1 <= length (car cs).
Hypothesis ci_one : 1 <= length ci.
Hypothesis co_one : 1 <= length co.
Hypothesis gvalid : Generic.gap_valid (length cs) g = true.
Hypothesis below : S (length ci) < 2 + length co.
Lemma wtm_W f A R Tc x x' : match A with arrg star _ _ _ | star => False | _ => True end ->
  wty (S f) (cx (pbase cs ci)) (env cs ci) A = Some R ->
  Generic.all_some (map (wty (S f) (cx (pbase cs ci)) (env cs ci)) ci) = Some Tc ->
  wtm (S f) (cx (pbase cs co)) (env cs co) x = Some x' ->
  wtm (S (S f)) (cx (pbase cs co)) (env cs co) (coh_ m_rule (cx (pbase cs ci)) A (sbs (map var (seq 0 (Z + 2 + length ci)) ++ [x] ++ map (fun j => var (Z + 3 + length co + j)) (seq 0 (length (car cs)))))) =
  let '(Th, A'', xs) := Generic.sorted_reading (fold_left extend (star :: star :: arr star (var 0) (var 1) :: arr star (var 0) (var 1) :: Tc) empty) R in
  if globular_accept Th A'' then
    Some (coh_ m_rule Th A'' (arguments (map (fun y => match nth_error (map var (seq 0 (3 + length ci)) ++ [x']) y with Some a => a | None => var 0 end) xs)))
  else None.
Proof.
  intros hA wa wc wx. set (s := sbs _).
  rewrite coh_exact by first [apply togo_pat; exact ci_plain|apply pure_pat].
  rewrite wtm_former by (exact (vvalue_coh _ _ _ _ _ _ _ hA) || reflexivity). unfold wbody.
  rewrite kept_ids by (unfold s; rewrite sub_terms_sbs, !length_app, !length_map, !length_seq; cbn [length]; rewrite len_cx, pbase_length; lia).
  unfold s. rewrite sub_terms_sbs, sub_terms_fold. cbn [Generic.sub_terms app]. rewrite (wparts_pat cs g ci); try assumption. cbn [Generic.w_outs].
  set (L := map var (seq 0 (Z + 2 + length ci)) ++ [x] ++ map (fun j => var (Z + 3 + length co + j)) (seq 0 (length (car cs)))).
  assert (lL : forall i, i <= Z -> sub_lookup (sbs L) i = var i).
  { intros i li. rewrite sub_lookup_sbs by (unfold L; rewrite !length_app, length_map, length_seq; lia). unfold L. rewrite app_nth1 by (rewrite length_map, length_seq; lia).
    change (var 0) with ((fun i => @var K i) 0). rewrite map_nth, seq_nth by lia. reflexivity. }
  replace (map (Generic.e_obj (env cs co)) (seq 0 (S (Generic.e_m (env cs co))))) with [0; 1].
  2:{ rewrite env_m. cbn [seq map]. rewrite (env_obj0 cs g co), (env_obj1 cs g co) by assumption. reflexivity. }
  assert (nL1 : forall i, i < Z + 2 + length ci -> nth_error L i = Some (var i)).
  { intros i li. unfold L. rewrite nth_error_app1 by (rewrite length_map, length_seq; lia). rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec i (Z + 2 + length ci)); [reflexivity|lia]. }
  assert (nL2 : forall j, j < length (car cs) -> nth_error L (Z + 3 + length ci + j) = Some (var (Z + 3 + length co + j))).
  { intros j lj. unfold L. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq. replace (Z + 3 + length ci + j - (Z + 2 + length ci)) with (S j) by lia.
    cbn [app nth_error]. rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec j (length (car cs))); [reflexivity|lia]. }
  rewrite (all_some_map _ (fun y => (y, if Nat.eqb y Z then Some (0, 1) else None))).
  2:{ intros y [<-|iy].
      - rewrite (rep_Z cs g ci) by assumption. cbv beta iota. rewrite (look_f cs ci), nL1 by lia. rewrite (subst_Hty cs ci) by first [assumption|exact lL].
        rewrite (wty_H cs g co) by assumption. cbn [Generic.index_of option_map Nat.eqb]. rewrite Nat.eqb_refl. reflexivity.
      - rewrite <- (map_nth_seq (car cs)) in iy. apply in_map_iff in iy as (j & <- & [_ lj]%in_seq).
        pose proof (proj1 (nth_car cs j lj)) as bj. assert (nz : Nat.eqb (nth j (car cs) 0) Z = false) by (apply Nat.eqb_neq; lia).
        rewrite (rep_car cs g ci) with (j := j) by (assumption || lia). cbv beta iota. rewrite (look_h cs ci j lj), nL2 by lia.
        rewrite (subst_hty cs ci) by first [assumption|exact lL|lia]. rewrite (wty_hty cs co) with (j := j) by (assumption || lia). cbv beta iota.
        pose proof (vout_h cs co j lj) as vh.  rewrite vh. unfold env at 1, Generic.make_env at 1. cbn [Generic.e_col Generic.index_of]. rewrite nz. cbn [option_map].
        rewrite (cells_car cs g ci) with (j := j) by (assumption || lia). reflexivity. }
  replace (map (fun y => (y, if y =? Z then Some (0, 1) else None)) (length cs + length (car cs) :: car cs)) with ((Z, Some (0, 1)) :: map (fun y => (y, @None (nat * nat))) (car cs)).
  2:{ cbn [map]. rewrite Nat.eqb_refl. f_equal. apply map_ext_in. intros y iy. apply car_in in iy. rewrite (proj2 (Nat.eqb_neq y Z)) by lia. reflexivity. }
  cbn [flat_map]. rewrite (flat_map_none _ (map _ (car cs))) by (intros p ip; apply in_map_iff in ip as (y & <- & _); reflexivity).
  rewrite env_m. cbn [seq flat_map find app length Nat.eqb Nat.ltb andb forallb]. 
  replace (forallb _ (map (fun y => (y, @None (nat * nat))) (car cs))) with true.
  2:{ symmetry. apply forallb_forall. intros p ip. apply in_map_iff in ip as (y & <- & iy). rewrite <- (map_nth_seq (car cs)) in iy.
      apply in_map_iff in iy as (j & <- & [_ lj]%in_seq). rewrite (inv_car cs g ci) with (j := j) by (assumption || lia). reflexivity. }
  cbn [map]. change ((0 <? 1) && true && true && true) with true. cbv beta iota.
  change (Generic.make_env as_multimap (cx (pbase cs ci)) _ [Z]) with (env cs ci). rewrite (layout_pat cs g ci) by assumption. unfold Lq.
  change (2 + length ci) with (S (S (length ci))). cbn [seq map]. replace (S (Z + 1)) with (Z + 2) by lia.
  rewrite (look_f cs ci), (look_f' cs ci), !(wty_H cs g ci) by assumption. replace (S (Z + 2)) with (Z + 3) by lia.
  rewrite (map_cells cs ci) with (F := wty (S f) (cx (pbase cs ci)) (env cs ci)) by assumption. cbn [Generic.all_some]. rewrite wc. cbn [option_map].
  rewrite (proj1 (subst_ids _)), wa. cbn [nth_error]. rewrite (env_obj0 cs g co), (env_obj1 cs g co) by assumption.
  assert (n1 : forall i, i < Z + 2 + length ci -> nth_error (map var (seq 0 (Z + 2 + length ci)) ++ x :: map (fun j => var (Z + 3 + length co + j)) (seq 0 (length (car cs)))) i = Some (var i)).
  { intros i li. rewrite nth_error_app1 by (rewrite length_map, length_seq; lia). rewrite nth_error_map, nth_error_seq. destruct (Nat.ltb_spec i (Z + 2 + length ci)); [reflexivity|lia]. }
  rewrite !n1 by lia. rewrite <- (Nat.add_0_r (Z + 1)) at 1. replace (Z + 2) with (Z + 1 + 1) at 1 by lia.
  rewrite !(wtm_slot cs g co) by (assumption || lia). cbn [option_map Nat.add].
  destruct (length ci) as [|q'] eqn:eqi; [lia|]. rewrite seq_S, !map_app.
  rewrite (all_some_app _ _ (map (fun e => var (e - Z + 1)) (seq (Z + 3) q')) [x']).
  3:{ cbn [map Generic.all_some]. replace (Z + 3 + q') with (Z + 2 + S q') by lia. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq, Nat.sub_diag. cbn [nth_error]. rewrite wx. reflexivity. }
  2:{ rewrite map_map. apply all_some_map. intros e [l1 l2]%in_seq. cbv beta iota. rewrite n1 by lia. replace e with (Z + 1 + (e - Z - 1)) at 1 by lia.
      rewrite (wtm_slot cs g co) by (assumption || lia). f_equal. f_equal. lia. }
  replace (var (Z + 2)) with (@var K (Z + 1 + 1)) by (f_equal; lia). rewrite (wtm_slot cs g co) with (k := 1) by (assumption || lia). cbn [option_map].
  assert (el : map (fun e => @var K (e - Z + 1)) (seq (Z + 3) q') = map var (seq 4 q')).
  { rewrite map_seq_shift, (map_seq_shift _ var). apply map_ext. intros i. f_equal. lia. }
  rewrite el. replace (seq 0 (3 + S q')) with ([0; 1; 2; 3] ++ seq 4 q') by (replace (3 + S q') with (4 + q') by lia; now rewrite seq_app). reflexivity.
Qed.
End Whisker.
(* The pattern at height k + 1: the column [col k] of cells over f, f′ (c₀, c₀′, …,
   c_{k−1}, c_{k−1}′, c_k), and its type [Ak k]: the type at height k over this context
   with, as ends, the whisker at height k ([W]) at c_{k−1} and at c_{k−1}′ *)
Definition col cs g k : list (Ty K) := flat_map (fun i => [Ck cs g i; Ck cs g i]) (seq 0 k) ++ [Ck cs g k].
Fixpoint Ak cs g (k : nat) (cl : list (Ty K)) {struct k} : Ty K :=
  let Z := length cs + length (car cs) in
  match k with
  | 0 => A1 cs g cl
  | S k => let W x := coh_ m_rule (cx (pbase cs (col cs g k))) (Ak cs g k (col cs g k))
                        (sbs (map var (seq 0 (Z + 2 + length (col cs g k))) ++ [x] ++ map (fun j => var (Z + 3 + length cl + j)) (seq 0 (length (car cs))))) in
           arrg (Ak cs g k cl) (W (var (Z + 3 + 2 * k))) (W (var (Z + 4 + 2 * k))) g end.
Definition patk cs g k := (cx (pbase cs (col cs g k)), Ak cs g k (col cs g k)).
Example patk_two : forall cs, In cs [[true; false]; [false; true]; [true; true]; [true; false; true]] -> forall g, g <= 3 -> patk cs g 1 = pat2 cs g.
Proof. intros cs i g lg. destruct i as [<-|[<-|[<-|[<-|[]]]]]; (destruct g as [|[|[|[|g]]]]; [| | | |lia]); vm_compute; reflexivity. Qed.

Section Heights.
Variables (cs : list bool) (g : nat).
Local Abbreviation Z := (length cs + length (car cs)).
Hypothesis some_carry : 1 <= length (car cs).
Hypothesis gvalid : Generic.gap_valid (length cs) g = true.
Lemma Ck_shape i : exists C x y k, Ck cs g i = arrg C x y k /\ match C with star => False | _ => True end.
Proof. destruct i as [|i]; cbn [Ck]; [unfold Cty, Hty; do 4 eexists; split; [reflexivity|exact I]|]. destruct (Ck_arrg cs g i) as (C & x & y & k & ->). do 4 eexists; split; [reflexivity|exact I]. Qed.
Lemma Ck_cell i : Generic.wcell (Ck cs g i) = true /\ Generic.wgap (Ck cs g i) = Some g /\ Generic.node_io as_multimap (Ck cs g i) = None /\ Generic.out_of as_multimap (Ck cs g i) = Some Z.
Proof.
  induction i as [|i IH].
  - cbn [Ck]. split; [reflexivity|split; [reflexivity|split; [reflexivity|apply out_C]]].
  - destruct (Ck_shape i) as (C & x & y & k & e & nC). cbn [Ck]. rewrite e in *. destruct IH as (w & gp & io & o).
    destruct C; [contradiction| |]; cbn [Generic.wcell Generic.wgap Generic.node_io] in *; (split; [reflexivity|split; [exact gp|split; [reflexivity|]]]);
    unfold Generic.out_of in *; cbn [Generic.wbase] in *; exact o.
Qed.
Lemma col_S k : col cs g (S k) = col cs g k ++ [Ck cs g k; Ck cs g (S k)].
Proof. unfold col. rewrite seq_S, flat_map_app. cbn [flat_map app]. rewrite <- !app_assoc. reflexivity. Qed.
Lemma col_length k : length (col cs g k) = 2 * k + 1.
Proof. induction k as [|k IH]; [reflexivity|]. rewrite col_S, length_app, IH. cbn [length]. lia. Qed.
Lemma col_in k B : In B (col cs g k) -> exists i, i <= k /\ B = Ck cs g i.
Proof.
  induction k as [|k IH]; intros h.
  - destruct h as [<-|[]]. now exists 0.
  - rewrite col_S, in_app_iff in h. destruct h as [h|[<-|[<-|[]]]]; [destruct (IH h) as (i & li & ->); exists i; split; [lia|reflexivity]|exists k; split; [lia|reflexivity]|exists (S k); split; [lia|reflexivity]].
Qed.
Lemma col_cell k B : In B (col cs g k) -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some Z.
Proof. intros h. destruct (col_in k B h) as (i & _ & ->). apply Ck_cell. Qed.
Lemma col_plain k B : In B (col cs g k) -> match B with eqv _ _ _ => False | _ => True end.
Proof. intros h. destruct (col_in k B h) as (i & _ & ->). destruct (Ck_arrg cs g i) as (C & x & y & k' & ->). exact I. Qed.
Definition Tck k : list (Ty K) := flat_map (fun i => [Bk i; Bk i]) (seq 0 k) ++ [Bk k].
Lemma Tck_S k : Tck (S k) = Tck k ++ [Bk k; Bk (S k)].
Proof. unfold Tck. rewrite seq_S, flat_map_app. cbn [flat_map app]. rewrite <- !app_assoc. reflexivity. Qed.
Lemma col_read cl k f : (forall B, In B cl -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some Z) ->
  1 <= length cl -> 2 * k <= length cl -> k + 1 <= f ->
  Generic.all_some (map (wty (S f) (cx (pbase cs cl)) (env cs cl)) (col cs g k)) = Some (Tck k).
Proof.
  intros cc c1 lk lf. induction k as [|k IH].
  - cbn [col Tck seq flat_map app map Generic.all_some]. rewrite (wty_Ck cs g cl) by (assumption || lia). reflexivity.
  - rewrite col_S, Tck_S, map_app. apply all_some_app; [apply IH; lia|]. cbn [map Generic.all_some].
    rewrite !(wty_Ck cs g cl) by (assumption || lia). reflexivity.
Qed.
Definition Thk k : Ctx K := fold_left (@extend K) (star :: star :: arr star (var 0) (var 1) :: arr star (var 0) (var 1) :: Tck k) empty.
Fixpoint Rk k : Ty K := match k with
  | 0 => Bk 0
  | S k => arr (Rk k) (coh_ m_rule (Thk k) (Rk k) (arguments (map var (seq 0 (4 + 2 * k)) ++ [var (4 + 2 * k)])))
                      (coh_ m_rule (Thk k) (Rk k) (arguments (map var (seq 0 (4 + 2 * k)) ++ [var (5 + 2 * k)]))) end.
(* What the induction needs of the reading at each height below: in pasting order already, and accepted *)
Definition sorted_ok k := Generic.sorted_reading (Thk k) (Rk k) = (Thk k, Rk k, seq 0 (5 + 2 * k)) /\ globular_accept (Thk k) (Rk k) = true.
Lemma Ak_arrg k cl : exists C x y k', Ak cs g k cl = arrg C x y k' /\ match C with star => False | _ => True end.
Proof.
  induction k as [|k IH]; cbn [Ak]; [unfold A1; do 4 eexists; split; [reflexivity|exact I]|].
  destruct IH as (C & x & y & k' & e & _). cbv zeta. rewrite e. do 4 eexists; split; [reflexivity|exact I].
Qed.

Lemma read_Ak k : (forall j, j < k -> sorted_ok j) -> forall cl f,
  (forall B, In B cl -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some Z) ->
  2 * k + 1 <= length cl -> 2 * k + 2 <= f -> wty (S f) (cx (pbase cs cl)) (env cs cl) (Ak cs g k cl) = Some (Rk k).
Proof.
  induction k as [|k IH]; intros ok cl f cc lc lf.
  - destruct f as [|f]; [lia|]. cbn [Ak Rk]. apply (wty_A cs g cl); assumption || lia.
  - destruct f as [|[|f2]]; [lia|lia|]. cbn [Ak Rk]. cbv zeta.
    destruct (Ak_arrg k cl) as (C & x & y & k' & e & _). rewrite e, wty_arrg, <- e.
    rewrite (IH (fun j lj => ok j ltac:(lia)) cl (S f2) cc ltac:(lia) ltac:(lia)).
    rewrite (wtm_W cs g (col cs g k) cl) with (R := Rk k) (Tc := Tck k) (x' := var (4 + 2 * k)).
    rewrite (wtm_W cs g (col cs g k) cl) with (R := Rk k) (Tc := Tck k) (x' := var (5 + 2 * k)).
    all: cycle 1.
    all: try first [exact (col_cell k) | exact cc | exact (col_plain k) | exact some_carry | exact gvalid | (rewrite col_length; lia) | lia].
    all: try (destruct (Ak_arrg k (col cs g k)) as (C' & ? & ? & ? & -> & h); destruct C'; [contradiction|exact I|exact I]).
    all: try exact (IH (fun j lj => ok j ltac:(lia)) (col cs g k) f2 (col_cell k) ltac:(rewrite col_length; lia) ltac:(lia)).
    all: try (apply col_read; [exact (col_cell k)|rewrite col_length; lia|rewrite col_length; lia|lia]).
    all: try (replace (Z + 3 + 2 * k) with (Z + 1 + (2 + 2 * k)) by lia; rewrite (wtm_slot cs g cl) by (assumption || lia); f_equal; f_equal; lia).
    all: try (replace (Z + 4 + 2 * k) with (Z + 1 + (3 + 2 * k)) by lia; rewrite (wtm_slot cs g cl) by (assumption || lia); f_equal; f_equal; lia).
    fold (Thk k). destruct (ok k (Nat.lt_succ_diag_r k)) as [so ga]. rewrite so. cbv beta iota zeta. rewrite ga.
    rewrite col_length. replace (3 + (2 * k + 1)) with (4 + 2 * k) by lia.
    replace (seq 0 (5 + 2 * k)) with (seq 0 (length (map var (seq 0 (4 + 2 * k)) ++ [@var K (4 + 2 * k)]))) at 1 by (rewrite length_app, length_map, length_seq; f_equal; cbn [length]; lia).
    rewrite map_nth_error_all.
    replace (seq 0 (5 + 2 * k)) with (seq 0 (length (map var (seq 0 (4 + 2 * k)) ++ [@var K (5 + 2 * k)]))) by (rewrite length_app, length_map, length_seq; f_equal; cbn [length]; lia).
    rewrite map_nth_error_all. reflexivity.
Qed.

End Heights.
(* Height 1: the column of cells over f, f′ is c alone *)
Lemma cl_Cty cs g : forall B, In B [Cty cs g] -> Generic.wcell B = true /\ Generic.wgap B = Some g /\ Generic.node_io as_multimap B = None /\ Generic.out_of as_multimap B = Some (length cs + length (car cs)).
Proof. intros B [<-|[]]. split; [reflexivity|split; [reflexivity|split; [reflexivity|apply out_C]]]. Qed.
Lemma pat_eq cs g : pat cs g = (cx (pbase cs [Cty cs g]), A1 cs g [Cty cs g]).
Proof. reflexivity. Qed.
Theorem reading_pat cs g : 1 <= length (car cs) -> Generic.gap_valid (length cs) g = true ->
  Generic.word_reading rule sh as_multimap (fst (pat cs g)) (snd (pat cs g)) =
  Some (fold_left (@extend K) Ts5 empty, arr (arr star (var 0) (var 1)) (var 2) (var 3),
        [None; None; Some (length cs + length (car cs) + 1); Some (length cs + length (car cs) + 2); Some (length cs + length (car cs) + 3)]).
Proof.
  intros m1 gv. rewrite pat_eq. cbn [fst snd]. set (cl := [Cty cs g]).
  assert (h : 2 <= Generic.wfuel (cx (pbase cs cl)) (A1 cs g cl)) by (unfold Generic.wfuel, A1; cbn [Generic.ydepth]; lia).
  destruct (Generic.wfuel (cx (pbase cs cl)) (A1 cs g cl)) as [|[|f]] eqn:ef; try lia.
  rewrite (reading_gen cs g cl (cl_Cty cs g) m1 (le_n 1) gv (A1 cs g cl) (S f) [arr (arr star (var 0) (var 1)) (var 2) (var 3)] (arr (arr star (var 0) (var 1)) (var 2) (var 3))).
  - fold Ts5. rewrite sorted5. cbv beta iota zeta. rewrite accept5. unfold Lq, cl. cbn [length Nat.add seq map nth_error]. repeat f_equal; lia.
  - reflexivity.
  - unfold A1. cbn [Generic.wbase]. apply io_base.
  - reflexivity.
  - exact ef.
  - unfold cl. cbn [map Generic.all_some]. rewrite wty_C by first [exact (cl_Cty cs g)|exact m1|exact (le_n 1)|exact gv]. reflexivity.
  - unfold cl. apply wty_A; first [exact (cl_Cty cs g)|exact m1|exact (le_n 1)|exact gv].
Qed.

(* S141 at height 1: the kernel's coherence rule's test accepts the whiskering of a cell by
   planar substitution at the places that carry, for every list of n places with a
   nonempty set of places that carry, in every gap g ≤ n: the input word reads the
   pattern as the disk of dimension 2 with the type of its top cell. *)
Lemma gap_valid_le n g : g <= n -> Generic.gap_valid n g = true.
Proof. intros le. unfold Generic.gap_valid. destruct g as [|[|g]]; [reflexivity|reflexivity|]. apply orb_true_iff. right. apply Nat.ltb_lt. lia. Qed.
Theorem reads_disk cs g : 1 <= length (car cs) -> g <= length cs ->
  match Generic.word_reading rule sh as_multimap (fst (pat cs g)) (snd (pat cs g)) with
  | Some (Th, R, _) => Th = ContractInduction.disk B2 /\ R = generic B2 | None => False end.
Proof.
  intros m1 le. rewrite (reading_pat cs g m1 (gap_valid_le _ _ le)). split; vm_compute; reflexivity.
Qed.
Theorem accept_pat cs g : 1 <= length (car cs) -> g <= length cs -> Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (pat cs g)) (snd (pat cs g)) = true.
Proof.
  intros m1 le. unfold Kernel.accept, Generic.tree_accept. apply orb_true_iff. right.
  rewrite (pat_eq cs g). cbn [fst snd]. unfold A1. apply andb_true_iff. split.
  - unfold Generic.classic. rewrite andb_comm. destruct g; cbn [ContractStrict.wm_ty negb andb]; [|reflexivity].
    cbn [ContractStrict.wm_tm lgen]. assert (e : Contract.is_plain rule sh (m_mm (mm_list (length cs - 2))) = false) by reflexivity.
    now rewrite e.
  - pose proof (reading_pat cs g m1 (gap_valid_le _ _ le)) as r. rewrite pat_eq in r. cbn [fst snd] in r. unfold A1 in r.
    cbn [Generic.tree_side]. unfold Generic.word_case. rewrite r. apply orb_true_r.
Qed.

(* Every height. The context that the input word reads at height k is the disk of
   dimension k + 2 ([Thk_disk]); it is in pasting order already ([sorted_Thk]). The type
   that it reads, [Rk k], has as ends at each height above 2 unary coherences of the disk
   below, at its top cells; each has the support of that cell ([Rk_sim], by
   WhiskerSide.unary_sim), so the coherence rule's test accepts it ([accept_Thk], by
   WhiskerReading.like_top_accepted). *)
Module OldS := Side.Old.
Definition Pk i : Ctx K := fold_left (@extend K) (star :: star :: arr star (var 0) (var 1) :: arr star (var 0) (var 1) :: flat_map (fun j => [Bk j; Bk j]) (seq 0 i)) empty.
Lemma len_Pk i : len (Pk i) = 4 + 2 * i.
Proof. unfold Pk. rewrite CarrierDataRows.len_fold. cbn [len length]. induction i as [|i IH]; [reflexivity|]. rewrite seq_S, flat_map_app, length_app in *. cbn [flat_map app length] in *. lia. Qed.
Lemma Pk_S i : Pk (S i) = extend (extend (Pk i) (Bk i)) (Bk i).
Proof. unfold Pk. rewrite seq_S, flat_map_app. cbn [flat_map app]. rewrite app_comm_cons, !app_comm_cons, fold_left_app. reflexivity. Qed.
Lemma sphere_Bk i : exists s, sphere (Bk i) = (Pk i, Bk i, s).
Proof.
  induction i as [|i [s IH]]; [eexists; reflexivity|].
  change (Bk (S i)) with (arrg (Bk i) (@var K (4 + 2 * i)) (var (5 + 2 * i)) 0). cbn [sphere_at].
  rewrite IH, len_Pk, Pk_S. eexists. reflexivity.
Qed.
Lemma Thk_disk k : Thk k = ContractInduction.disk (Bk k).
Proof.
  unfold ContractInduction.disk, poles, generic. destruct (sphere_Bk k) as [s ->]. cbn [fst snd].
  unfold Thk, Tck, Pk. rewrite !app_comm_cons, fold_left_app. reflexivity.
Qed.
Lemma arrows_Bk i : CellsTyped.all_arrows (Bk i) = true.
Proof. induction i as [|i IH]; [reflexivity|exact IH]. Qed.
Lemma len_Thk k : len (Thk k) = 5 + 2 * k.
Proof. rewrite Thk_disk. unfold ContractInduction.disk, poles. destruct (sphere_Bk k) as [s ->]. cbn [fst len]. rewrite len_Pk. lia. Qed.
Lemma index_in_seq_at a n i : a <= i < a + n -> PasteOrder.index_in i (seq a n) = i - a.
Proof.
  revert a. induction n as [|n IH]; intros a h; [lia|]. cbn [seq PasteOrder.index_in].
  destruct (Nat.eqb_spec a i) as [->|ne]; [lia|]. rewrite IH by lia. lia.
Qed.
Lemma pasting_Thk k : PastingCheck.check_pasting Side.no_name (Side.plain_ctx (Thk k)) = true.
Proof. rewrite Thk_disk. exact (proj1 (Side.unit_shape _ (arrows_Bk k))). Qed.
Lemma sorted_Thk k : Generic.sorted_reading (Thk k) (Rk k) = (Thk k, Rk k, seq 0 (5 + 2 * k)).
Proof.
  unfold Generic.sorted_reading. rewrite (PasteOrder.canonical_pasting Side.no_name) by (apply pasting_Thk). rewrite len_Thk.
  rewrite ContractRun.plain_length, len_Thk.
  rewrite (Variables.arguments_ids (5 + 2 * k)) by (intros i li; rewrite index_in_seq_at by lia; f_equal; lia).
  rewrite (proj1 (subst_ids _)). rewrite (map_ext _ (entry (Thk k))) by (intros x; apply (proj1 (subst_ids _))).
  rewrite <- (len_Thk k), Variables.context_entries. reflexivity.
Qed.
Lemma togo_Thk k c : Contract.to_go all (Thk k) (ids (len (Thk k))) c = false.
Proof.
  unfold Contract.to_go. replace (match lookup (Thk k) c with Some (eqv _ _ _) => true | _ => false end) with false; [now rewrite !andb_false_r|].
  unfold Thk. change (fold_left (@extend K) ?l empty) with (CarrierData.cxs l). rewrite CarrierDataRows.lookup_cxs.
  destruct (nth_error _ c) as [B|] eqn:e; [|reflexivity]. apply nth_error_In in e.
  assert (nb : forall j, match Bk j with eqv _ _ _ => true | _ => false end = false) by (intros [|j]; reflexivity).
  destruct e as [<-|[<-|[<-|[<-|e]]]]; try reflexivity. unfold Tck in e. apply in_app_iff in e. destruct e as [e|[<-|[]]]; [|symmetry; apply nb].
  apply in_flat_map in e. destruct e as (j & _ & [<-|[<-|[]]]); symmetry; apply nb.
Qed.
Lemma coh_paste (D : Ctx K) A s : (forall c, Contract.to_go all D (ids (len D)) c = false) -> Side.is_pasting D = true ->
  coh_ m_rule D A s = former (m_rule plain_name) (d_ctx D [] (d_ty A (d_ctx D [] (d_ty (subst_ty A (ids (len D))) (d_sub (ids (len D)) d_nil))))) s.
Proof.
  intros h p. unfold coh_, coherence. rewrite contract_nothing by (intros c _; apply h). cbn [option_map]. unfold arranged. rewrite p. reflexivity.
Qed.
Lemma dim_Bk i : dim (Bk i) = i + 2.
Proof. induction i as [|i IH]; [reflexivity|]. cbn [Bk dim]. rewrite IH. reflexivity. Qed.
Lemma read_Thk k : read_ctx (Thk k) = DesArity.disk (k + 2).
Proof.
  rewrite Thk_disk. destruct (ContractInverse.deep_sphere (Bk k) (arrows_Bk k)) as [dc dt].
  assert (dD : Pure.deep_ctx (ContractInduction.disk (Bk k)) = true) by (unfold ContractInduction.disk; cbn [Pure.deep_ctx]; now rewrite dc, dt).
  destruct (ContractInverse.read_plain (K := K)) as [_ [_ [cx _]]]. rewrite (cx _ dD).
  unfold ContractInduction.disk. rewrite (proj1 (Side.plain_sphere _ (arrows_Bk k))), dim_Bk. reflexivity.
Qed.
Lemma tops_pick m s : GraySupport.sub_tops (pick (@ids K m) s) = map (fun i => GraySupport.top_support (OldS.sub_lookup _ s i)) (seq 0 m).
Proof. induction m as [|m IH]; [reflexivity|]. cbn [ids pick GraySupport.sub_tops]. rewrite IH, seq_S, map_app. reflexivity. Qed.
Lemma read_args m (x : nat) : read_sub (arguments (map (@var K) (seq 0 m) ++ [var x])) = OldS.sub_extend (read_sub (arguments (map (@var K) (seq 0 m)))) (OldS.var x).
Proof. unfold arguments. rewrite fold_left_app. reflexivity. Qed.
Lemma read_args_len m : OldS.sub_len _ (read_sub (arguments (map (@var K) (seq 0 m)))) = m.
Proof. induction m as [|m IH]; [reflexivity|]. rewrite seq_S, map_app. cbn [map]. rewrite read_args. cbn [OldS.sub_len]. rewrite IH. lia. Qed.
Lemma is_arr_Rk k : match read_ty (Rk k) with OldS.arr _ _ _ => True | _ => False end.
Proof. destruct k; exact I. Qed.
Lemma sim_arr (B B' : OldS.Ty Empty_set) t u t' u' : match B with OldS.arr _ _ _ => True | _ => False end -> match B' with OldS.arr _ _ _ => True | _ => False end ->
  WhiskerSide.sim B B' -> GraySupport.top_support t = GraySupport.top_support t' -> GraySupport.top_support u = GraySupport.top_support u' ->
  WhiskerSide.sim (OldS.arr B t u) (OldS.arr B' t' u').
Proof. destruct B as [|C a b]; [contradiction|]. destruct B' as [|C' a' b']; [contradiction|]. intros _ _ h e1 e2. cbn [WhiskerSide.sim]. tauto. Qed.
Lemma Rk_sim k : WhiskerSide.sim (read_ty (Rk k)) (DesArity.disk_ty (k + 2)).
Proof.
  induction k as [|k IH]; [cbn; tauto|].
  assert (top : forall x, x = k + 2 + (k + 2) \/ x = S (k + 2 + (k + 2)) -> GraySupport.top_support (read_tm (coh_ m_rule (Thk k) (Rk k) (arguments (map var (seq 0 (4 + 2 * k)) ++ [var x])))) = GraySupport.top_support (OldS.var (K := Empty_set) x)).
  { intros x hx. rewrite coh_paste by (apply togo_Thk || apply pasting_Thk). cbn [read_tm]. rewrite read_Thk, (proj1 (subst_ids _)).
    replace (k + 2) with (S (k + 1)) by lia. rewrite (WhiskerSide.unary_sim (k + 1)) by (replace (S (k + 1)) with (k + 2) by lia; exact IH).
    rewrite tops_pick, len_Thk, read_args. unfold GrayBasis.image_support. cbn [flat_map GrayBasis.image_tuple].
    rewrite nth_indep with (d' := GraySupport.top_support (OldS.sub_lookup _ (OldS.sub_extend (read_sub (arguments (map (@var K) (seq 0 (4 + 2 * k))))) (OldS.var x)) (S (k + 1) + S (k + 1)))) by (rewrite length_map, length_seq; lia).
    rewrite map_nth with (f := fun i => GraySupport.top_support (OldS.sub_lookup _ _ i)). rewrite seq_nth by lia.
    cbn [OldS.sub_lookup]. rewrite read_args_len. replace (Nat.eqb (0 + (S (k + 1) + S (k + 1))) (4 + 2 * k)) with true by (symmetry; apply Nat.eqb_eq; lia).
    cbn. reflexivity. }
  cbn [Rk read_ty]. replace (S k + 2) with (S (k + 2)) by lia. cbn [DesArity.disk_ty].
  replace (k + 2 + (k + 2)) with (4 + 2 * k) by lia.
  apply sim_arr; [apply is_arr_Rk|replace (k + 2) with (S (S k)) by lia; exact I|exact IH|apply top; left; lia|apply top; right; lia].
Qed.
Lemma last_Rk k : last_gaps (Rk k) = true.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [Rk last_gaps]. exact IH. Qed.
Lemma generic_Bk k : generic (Bk k) = Bk k.
Proof. unfold generic. destruct (sphere_Bk k) as [s ->]. reflexivity. Qed.
Lemma accept_Thk k : globular_accept (Thk k) (Rk k) = true.
Proof.
  rewrite Thk_disk. destruct k as [|k].
  - cbn [Rk]. rewrite <- (generic_Bk 0) at 2. apply WhiskerReading.top_accepted; [apply arrows_Bk|rewrite dim_Bk; lia].
  - cbn [Rk]. apply WhiskerReading.like_top_accepted; [apply arrows_Bk|rewrite dim_Bk; lia|apply last_Rk|].
    rewrite (proj1 (proj2 (Side.plain_sphere _ (arrows_Bk (S k))))), dim_Bk. exact (Rk_sim (S k)).
Qed.
Theorem all_sorted_ok k : sorted_ok k.
Proof. split; [apply sorted_Thk|apply accept_Thk]. Qed.

(* S141 at every height k: the input word reads the whiskering pattern at height k as
   the disk of dimension k + 2 with the type [Rk k], and the kernel accepts it, for every
   list of places with a nonempty set of places that carry and every gap g ≤ n. *)
Section Every.
Variables (cs : list bool) (g : nat).
Local Abbreviation Z := (length cs + length (car cs)).
Hypothesis some_carry : 1 <= length (car cs).
Hypothesis gvalid : Generic.gap_valid (length cs) g = true.
Lemma Ak_base k cl : Generic.wbase as_multimap (Ak cs g k cl) = Some (pleaves cs, Z) /\ Generic.wgap (Ak cs g k cl) = Some g /\ Generic.wcell (Ak cs g k cl) = true.
Proof.
  induction k as [|k IH].
  - cbn [Ak]. unfold A1. split; [cbn [Generic.wbase]; apply io_base|split; reflexivity].
  - cbn [Ak]. cbv zeta. destruct (Ak_arrg cs g k cl) as (C & x & y & k' & e & hC). rewrite e in IH |- *.
    destruct IH as (wb & wg & _). rewrite <- wb, <- wg.
    destruct C; [contradiction|split; [reflexivity|split; reflexivity]|split; [reflexivity|split; reflexivity]].
Qed.
Lemma Ak_depth k cl : 2 * k + 3 <= Generic.ydepth (Ak cs g k cl).
Proof.
  revert cl. induction k as [|k IH]; intros cl.
  - cbn [Ak]. unfold A1. cbn [Generic.ydepth Generic.mdepth]. lia.
  - cbn [Ak]. cbv zeta. rewrite (coh_exact (cx (pbase cs (col cs g k)))) by first [apply (togo_pat cs (col cs g k) (col_plain cs g some_carry k)) | apply pure_pat].
    cbn [Generic.ydepth Generic.mdepth Generic.ddepth]. specialize (IH (col cs g k)). lia.
Qed.
Lemma slots_gen a n : map (fun x => match nth_error (map Generic.ws_entry (seq a n)) x with Some (Generic.ws_entry e) => Some e | _ => None end) (seq 0 n) = map Some (seq a n).
Proof.
  revert a. induction n as [|n IH]; intros a; [reflexivity|]. cbn [seq map nth_error]. f_equal. rewrite <- (seq_shift n 0), map_map. cbn [nth_error]. apply IH.
Qed.
Lemma slots_k k : map (fun x => match nth_error (Lq cs (col cs g k)) x with Some (Generic.ws_entry e) => Some e | _ => None end) (seq 0 (5 + 2 * k)) =
  None :: None :: map Some (seq (Z + 1) (3 + 2 * k)).
Proof.
  unfold Lq. rewrite (col_length cs g some_carry k). replace (2 + (2 * k + 1)) with (3 + 2 * k) by lia.
  change (seq 0 (5 + 2 * k)) with (0 :: 1 :: seq 2 (3 + 2 * k)). rewrite <- (seq_shift (3 + 2 * k) 1), <- (seq_shift (3 + 2 * k) 0), !map_map.
  cbn [map nth_error]. f_equal. f_equal. rewrite map_map. cbn [nth_error]. apply slots_gen.
Qed.
Theorem reading_patk k : Generic.word_reading rule sh as_multimap (fst (patk cs g k)) (snd (patk cs g k)) =
  Some (Thk k, Rk k, None :: None :: map Some (seq (Z + 1) (3 + 2 * k))).
Proof.
  unfold patk. cbn [fst snd]. set (cl := col cs g k).
  assert (h : 2 * k + 3 <= Generic.wfuel (cx (pbase cs cl)) (Ak cs g k cl)) by (unfold Generic.wfuel; pose proof (Ak_depth k cl); lia).
  destruct (Generic.wfuel (cx (pbase cs cl)) (Ak cs g k cl)) as [|f] eqn:ef; [lia|].
  destruct (Ak_base k cl) as (wb & wg & wc).
  assert (cc := col_cell cs g some_carry k). assert (lc := col_length cs g some_carry k).
  rewrite (reading_gen cs g cl cc some_carry ltac:(unfold cl; lia) gvalid (Ak cs g k cl) f (Tck k) (Rk k) wc wb wg ef).
  - destruct (all_sorted_ok k) as [so ga]. fold (Thk k). rewrite so. cbv beta iota zeta. rewrite ga. unfold cl. rewrite slots_k. reflexivity.
  - apply (col_read cs g some_carry); [exact cc|unfold cl; lia|unfold cl; lia|lia].
  - apply (read_Ak cs g some_carry k (fun j _ => all_sorted_ok j) cl f cc); unfold cl; lia.
Qed.
Lemma wm_Ak j cl : ContractStrict.wm_ty rule sh true (Ak cs g j cl) = false.
Proof.
  induction j as [|j IH].
  - cbn [Ak]. unfold A1. destruct g; cbn [ContractStrict.wm_ty negb andb]; [|reflexivity].
    cbn [ContractStrict.wm_tm lgen]. assert (e : Contract.is_plain rule sh (m_mm (mm_list (length cs - 2))) = false) by reflexivity.
    now rewrite e.
  - cbn [Ak]. cbv zeta. destruct g; cbn [ContractStrict.wm_ty negb andb]; [rewrite IH; reflexivity|reflexivity].
Qed.
Theorem accept_patk k : Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (patk cs g k)) (snd (patk cs g k)) = true.
Proof.
  unfold Kernel.accept, Generic.tree_accept. apply orb_true_iff. right.
  pose proof (reading_patk k) as r. unfold patk in r |- *. cbn [fst snd] in r |- *. apply andb_true_iff. split.
  - unfold Generic.classic. rewrite andb_comm. rewrite wm_Ak. reflexivity.
  - destruct (Ak_arrg cs g k (col cs g k)) as (C & x & y & k' & e & hC). rewrite e in r |- *.
    destruct C; [contradiction| |]; cbn [Generic.tree_side]; unfold Generic.word_case; rewrite r; apply orb_true_r.
Qed.
End Every.
(* Height 1 is the pattern of PlanarWhiskerExamples.v; height 2 is its pat2 on the lists checked in [patk_two] *)
Example patk_one cs g : patk cs g 0 = pat cs g.
Proof. reflexivity. Qed.
Theorem reads_disk_every cs g k : 1 <= length (car cs) -> g <= length cs ->
  match Generic.word_reading rule sh as_multimap (fst (patk cs g k)) (snd (patk cs g k)) with
  | Some (Th, R, _) => Th = ContractInduction.disk (Bk k) /\ WhiskerSide.sim (read_ty R) (Side.plain_ty (generic (Bk k))) | None => False end.
Proof.
  intros m1 le. rewrite (reading_patk cs g m1 (gap_valid_le _ _ le)). split; [apply Thk_disk|].
  rewrite (proj1 (proj2 (Side.plain_sphere _ (arrows_Bk k)))), dim_Bk. apply Rk_sim.
Qed.
Theorem accept_every cs g k : 1 <= length (car cs) -> g <= length cs ->
  Kernel.accept (fun (e : Empty_set) _ => match e with end) (fst (patk cs g k)) (snd (patk cs g k)) = true.
Proof. intros m1 le. exact (accept_patk cs g m1 (gap_valid_le _ _ le) k). Qed.
(* That [patk] is a type, and that the table's check of the coherence over it passes, is
   checked by computation at heights 3 to 5 (k = 2, 3, 4) for small lists, as
   Core/PlanarWhiskerExamples.v checks heights 1 and 2; for every height it is not proved here. *)
Definition ok_k k (cs : list bool) g := let '(D, A) := patk cs g k in
  andb (check_ty K mtable (check_premises K mtable 60) D A) (checks K mtable 60 D (coh_ m_rule D A (ids (len D))) A).
Definition all_ok_k k n := forallb (fun cs => if existsb (fun b => b) cs then forallb (ok_k k cs) (seq 0 (S n)) else true) (bools n).
Example heights_three_to_five : map (fun k => all_ok_k k 3) [2; 3] = [true; true] /\ all_ok_k 4 2 = true.
Proof. split; vm_compute; reflexivity. Qed.
