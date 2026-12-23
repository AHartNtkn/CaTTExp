(* The chains of cells of Core/PlanarTree.v's cell_case, read backwards.
   A full chain p₀ → p₁ → … → p_f through f cells, with no node the target of
   two cells and p₀ the target of none, visits no node twice; along the
   swapped cells it is read backwards from p_f (chain_back), and p_f is the
   one start there (swapped_starts). This is what makes cell_case its own
   dual (Core/ContractDualPlanarCases.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.PlanarTree.
Import ListNotations.

Definition src (e : nat * (nat * nat)) := fst (snd e).
Definition tgt (e : nat * (nat * nat)) := snd (snd e).
Definition swap_cell (e : nat * (nat * nat)) : nat * (nat * nat) := (fst e, (tgt e, src e)).
Lemma find_src cs n e : find (fun '(_, (a, _)) => Nat.eqb a n) cs = Some e -> In e cs /\ src e = n.
Proof. intros h. pose proof (find_some _ _ h) as [i q]. destruct e as [j [a b]]. split; [exact i|]. now apply Nat.eqb_eq in q. Qed.
Lemma find_src_none cs n : find (fun '(_, (a, _)) => Nat.eqb a n) cs = None -> forall e, In e cs -> src e <> n.
Proof. intros h e i. pose proof (find_none _ _ h e i) as q. destruct e as [j [a b]]. cbn [src fst snd]. now apply Nat.eqb_neq. Qed.
Lemma chain_len f cs n : length (chain f cs n) <= S f.
Proof. revert n. induction f as [|f IH]; intros n; cbn [chain]; [cbn; lia|]. destruct (find _ cs) as [[i [a b]]|]; cbn [length]; [specialize (IH b); lia|lia]. Qed.
Lemma chain_head f cs n : nth 0 (chain f cs n) 0 = n. Proof. destruct f; cbn [chain]; [reflexivity|]. now destruct (find _ cs) as [[i [a b]]|]. Qed.
(* Each step of a full chain is a cell *)
Lemma chain_steps f cs n : length (chain f cs n) = S f -> forall j, j < f -> exists e, In e cs /\ src e = nth j (chain f cs n) 0 /\ tgt e = nth (S j) (chain f cs n) 0.
Proof.
  revert n. induction f as [|f IH]; intros n L j lt; [lia|]. cbn [chain] in *. destruct (find _ cs) as [[i [a b]]|] eqn:e; [|cbn in L; lia].
  apply find_src in e as [ie se]. cbn [length] in L. injection L as L. destruct j as [|j].
  - exists (i, (a, b)). split; [exact ie|]. cbn [nth]. rewrite chain_head. now split.
  - destruct (IH b L j ltac:(lia)) as [e' h]. exists e'. exact h.
Qed.
Lemma count_map_in {A} (g : A -> nat) l x : In x l -> 1 <= count (g x) (map g l).
Proof. induction l as [|y l IH]; [intros []|]. intros [<-|i]; cbn [map count]; [rewrite Nat.eqb_refl; lia|specialize (IH i); lia]. Qed.
Lemma count_one {A} (g : A -> nat) l y e1 e2 : count y (map g l) <= 1 -> In e1 l -> In e2 l -> g e1 = y -> g e2 = y -> e1 = e2.
Proof.
  induction l as [|x l IH]; [intros _ []|]. cbn [map count]. intros c i1 i2 g1 g2.
  destruct i1 as [<-|i1], i2 as [<-|i2]; try reflexivity.
  - rewrite <- g1 in c. rewrite Nat.eqb_refl in c. pose proof (count_map_in g l e2 i2) as h. rewrite g2, <- g1 in h. lia.
  - rewrite <- g2 in c. rewrite Nat.eqb_refl in c. pose proof (count_map_in g l e1 i1) as h. rewrite g1, <- g2 in h. lia.
  - apply IH; auto. destruct (Nat.eqb y (g x)); lia.
Qed.
Lemma firstn_snoc {A} (l : list A) n d : n < length l -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof. revert l. induction n as [|n IH]; intros [|x l] lt; cbn [length] in lt; try lia; [reflexivity|]. change (firstn (S (S n)) (x :: l)) with (x :: firstn (S n) l). rewrite (IH l) by lia. reflexivity. Qed.
Definition srcs cs := map src cs. Definition tgts cs := map tgt cs.
(* Backwards, along the swapped cells, the full chain is read in reverse *)
Lemma chain_back f cs n : length (chain f cs n) = S f -> (forall e, In e cs -> count (tgt e) (tgts cs) <= 1) ->
  forall j, j <= f -> chain j (map swap_cell cs) (nth j (chain f cs n) 0) = rev (firstn (S j) (chain f cs n)).
Proof.
  intros L U2. set (p := chain f cs n) in *. induction j as [|j IH]; intros le.
  - cbn [chain]. destruct p as [|x p']; [discriminate|]. reflexivity.
  - destruct (chain_steps f cs n L j ltac:(lia)) as [e [ie [se te]]]. fold p in se, te. cbn [chain].
    destruct (find (fun '(_, (a, _)) => Nat.eqb a (nth (S j) p 0)) (map swap_cell cs)) as [e'|] eqn:fd.
    + apply find_src in fd as [ie' se']. apply in_map_iff in ie' as [c [<- ic]]. unfold swap_cell in se'. cbn [src fst snd] in se'.
      assert (ce : c = e) by (apply (count_one tgt cs (nth (S j) p 0) c e); auto; rewrite <- te; apply U2, ie). subst c.
      unfold swap_cell. cbn [tgt src fst snd]. change (map (fun e0 : nat * (nat * nat) => (fst e0, (tgt e0, src e0))) cs) with (map swap_cell cs). rewrite se, IH by lia.
      rewrite (firstn_snoc p (S j) 0) by lia. rewrite rev_app_distr. reflexivity.
    + exfalso. apply (find_src_none _ _ fd (swap_cell e)); [now apply in_map|]. unfold swap_cell. cbn [src fst snd]. exact te.
Qed.
Definition starts (cs : list (nat * (nat * nat))) := filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) cs)) cs.
Lemma filter_none {A} (P : A -> bool) (g : A -> nat) l c : (forall y, In y l -> P y = true -> g y = c) -> count c (map g l) = 0 -> filter P l = [].
Proof.
  induction l as [|y l IH]; intros h z; [reflexivity|]. cbn [filter map count] in *. destruct (P y) eqn:py.
  - rewrite (h y (or_introl eq_refl) py), Nat.eqb_refl in z. lia.
  - apply IH; [intros x i q; apply h; [now right|exact q]|destruct (Nat.eqb c (g y)); lia].
Qed.
Lemma filter_one {A} (P : A -> bool) (g : A -> nat) l x0 : In x0 l -> P x0 = true -> (forall x, In x l -> P x = true -> g x = g x0) -> count (g x0) (map g l) <= 1 -> filter P l = [x0].
Proof.
  intros i0 p0 h c. induction l as [|x l IH]; [destruct i0|]. cbn [filter map count] in *. destruct i0 as [->|i0].
  - rewrite p0, Nat.eqb_refl in *. f_equal. apply (filter_none P g l (g x0)); [intros y i q; apply h; [now right|exact q]|lia].
  - destruct (P x) eqn:px.
    + exfalso. pose proof (h x (or_introl eq_refl) px) as e. rewrite e, Nat.eqb_refl in c. pose proof (count_map_in g l x0 i0). lia.
    + apply IH; [exact i0|intros y i q; apply h; [now right|exact q]|destruct (Nat.eqb _ _); lia].
Qed.
Section Path.
Variable cs : list (nat * (nat * nat)).
Variable n0 : nat.
Let f := length cs.
Let p := chain f cs n0.
Hypothesis L : length p = S f.
Hypothesis U2 : forall e, In e cs -> count (tgt e) (tgts cs) <= 1.
Hypothesis first_ : forall e, In e cs -> tgt e <> n0.
Lemma path_nodup i j : i < j <= f -> nth i p 0 <> nth j p 0.
Proof.
  revert j. induction i as [|i IH]; intros j lt eq.
  - destruct j as [|j]; [lia|]. destruct (chain_steps f cs n0 L j ltac:(lia)) as [e [ie [_ te]]]. fold p in te. unfold p in eq. rewrite chain_head in eq. fold p in eq.
    apply (first_ e ie). rewrite te. symmetry. exact eq.
  - destruct j as [|j]; [lia|]. destruct (chain_steps f cs n0 L i ltac:(lia)) as [e1 [i1 [s1 t1]]]. destruct (chain_steps f cs n0 L j ltac:(lia)) as [e2 [i2 [s2 t2]]]. fold p in s1, t1, s2, t2.
    assert (e12 : e1 = e2) by (apply (count_one tgt cs (tgt e1) e1 e2); [apply U2, i1|exact i1|exact i2|reflexivity|rewrite t1, t2; symmetry; exact eq]). subst e2.
    apply (IH j ltac:(lia)). rewrite <- s1, <- s2. reflexivity.
Qed.
Lemma path_at x : In x (firstn f p) -> exists j, j < f /\ x = nth j p 0.
Proof. intros i. destruct (In_nth _ _ 0 i) as [j [lt e]]. rewrite length_firstn in lt. exists j. split; [lia|]. rewrite <- e, nth_firstn. now destruct (Nat.ltb_spec j f); [|lia]. Qed.
Lemma tail_at x : In x (tl p) -> exists j, j < f /\ x = nth (S j) p 0.
Proof. intros i. destruct (In_nth _ _ 0 i) as [j [lt e]]. assert (lt' : j < f) by (destruct p as [|y q]; cbn [tl length] in *; lia). exists j. split; [exact lt'|]. rewrite <- e. destruct p as [|y q]; [discriminate|]. reflexivity. Qed.
Lemma srcs_on e : In e cs -> exists j, j < f /\ src e = nth j p 0.
Proof.
  intros ie. apply path_at. refine (NoDup_length_incl _ _ _ (src e) (in_map src cs e ie)).
  - apply (NoDup_nth (firstn f p) 0). intros i j li lj eq. rewrite length_firstn in li, lj. rewrite !nth_firstn in eq. destruct (Nat.ltb_spec i f), (Nat.ltb_spec j f); try lia.
    destruct (Nat.lt_trichotomy i j) as [lt|[eqij|lt]]; [exfalso; exact (path_nodup i j ltac:(lia) eq)|exact eqij|exfalso; exact (path_nodup j i ltac:(lia) (eq_sym eq))].
  - unfold srcs. rewrite length_map, length_firstn. lia.
  - intros x i. destruct (path_at x i) as [j [lt ->]]. destruct (chain_steps f cs n0 L j lt) as [c [ic [sc _]]]. fold p in sc. rewrite <- sc. now apply in_map.
Qed.
Lemma tgts_on e : In e cs -> exists j, j < f /\ tgt e = nth (S j) p 0.
Proof.
  intros ie. apply tail_at. refine (NoDup_length_incl _ _ _ (tgt e) (in_map tgt cs e ie)).
  - apply (NoDup_nth (tl p) 0). intros i j li lj eq. assert (lp : length (tl p) = f) by (destruct p as [|y q]; cbn [tl length] in *; lia). rewrite lp in li, lj.
    assert (nt : forall k, nth k (tl p) 0 = nth (S k) p 0) by (destruct p; [discriminate|reflexivity]). rewrite !nt in eq.
    destruct (Nat.lt_trichotomy i j) as [lt|[eqij|lt]]; [exfalso; exact (path_nodup (S i) (S j) ltac:(lia) eq)|exact eqij|exfalso; exact (path_nodup (S j) (S i) ltac:(lia) (eq_sym eq))].
  - unfold tgts. rewrite length_map. destruct p as [|y q]; cbn [tl length] in *; lia.
  - intros x i. destruct (tail_at x i) as [j [lt ->]]. destruct (chain_steps f cs n0 L j lt) as [c [ic [_ tc]]]. fold p in tc. rewrite <- tc. now apply in_map.
Qed.
Lemma is_src a : existsb (fun '(_, (_, b)) => Nat.eqb a b) (map swap_cell cs) = true <-> exists c, In c cs /\ src c = a.
Proof.
  rewrite existsb_exists. split.
  - intros [[i [x b]] [ix q]]. apply in_map_iff in ix as [c [ec ic]]. exists c. split; [exact ic|]. unfold swap_cell in ec. injection ec as _ _ <-. symmetry. now apply Nat.eqb_eq.
  - intros [c [ic sc]]. exists (swap_cell c). split; [now apply in_map|]. unfold swap_cell. cbn. apply Nat.eqb_eq. now symmetry.
Qed.
(* Backwards there is one start, the end of the chain *)
Theorem swapped_starts : cs <> [] -> exists i b, starts (map swap_cell cs) = [(i, (nth f p 0, b))].
Proof.
  intros ne. assert (pf : 0 < f) by (unfold f; destruct cs; [contradiction|cbn; lia]).
  destruct (chain_steps f cs n0 L (f - 1) ltac:(lia)) as [e [ie [se te]]]. fold p in se, te. replace (S (f - 1)) with f in te by lia.
  exists (fst e), (src e). unfold starts.
  assert (x0e : (fst e, (nth f p 0, src e)) = swap_cell e) by (unfold swap_cell; now rewrite te). rewrite x0e.
  apply (filter_one _ src).
  - now apply in_map.
  - unfold swap_cell. cbn [src fst snd]. apply negb_true_iff. destruct (existsb _ _) eqn:ex; [|reflexivity]. exfalso. apply is_src in ex as [c [ic sc]].
    destruct (srcs_on c ic) as [j [lt ej]]. apply (path_nodup j f ltac:(lia)). rewrite <- ej, sc, te. reflexivity.
  - intros x ix px. apply in_map_iff in ix as [c [<- ic]]. unfold swap_cell in px |- *. cbn [src fst snd] in *. rewrite te.
    destruct (tgts_on c ic) as [j [lt ej]]. destruct (Nat.eq_dec (S j) f) as [eq|neq]; [now rewrite ej, eq|exfalso].
    apply negb_true_iff in px. destruct (chain_steps f cs n0 L (S j) ltac:(lia)) as [c' [ic' [sc' _]]]. fold p in sc'.
    assert (h : existsb (fun '(_, (_, b)) => Nat.eqb (tgt c) b) (map swap_cell cs) = true) by (apply is_src; exists c'; split; [exact ic'|now rewrite sc', ej]).
    change (map (fun e : nat * (nat * nat) => (fst e, (tgt e, src e))) cs) with (map swap_cell cs) in px. rewrite h in px. discriminate.
  - unfold swap_cell at 1. cbn [src fst snd]. rewrite map_map. change (map (fun x => src (swap_cell x)) cs) with (tgts cs). apply U2, ie.
Qed.
End Path.

(* ---- With sources unique, a node that is the target of two cells makes the
   end of the full chain one of its earlier nodes (end_repeats) ---- *)
Lemma count_le_by {A} (g h : A -> nat) l c : (forall x y, In x l -> In y l -> g x = g y -> h x = h y) -> In c l -> count (g c) (map g l) <= count (h c) (map h l).
Proof.
  intros H ic. assert (gen : forall l', incl l' l -> count (g c) (map g l') <= count (h c) (map h l')).
  { induction l' as [|x l' IH]; intros inc; [cbn; lia|]. cbn [map count]. specialize (IH (fun z i => inc z (or_intror i))).
    destruct (Nat.eqb_spec (g c) (g x)) as [e|ne]; [|destruct (Nat.eqb (h c) (h x)); lia]. pose proof (H c x ic (inc x (or_introl eq_refl)) e) as eh. destruct (Nat.eqb_spec (h c) (h x)); [lia|contradiction]. }
  apply gen. intros z i; exact i.
Qed.
Section Twice.
Variable cs : list (nat * (nat * nat)).
Variable n0 : nat.
Let f := length cs.
Let p := chain f cs n0.
Hypothesis L : length p = S f.
Hypothesis U1 : forall e, In e cs -> count (src e) (srcs cs) <= 1.
Lemma step_det i j : i < f -> j < f -> nth i p 0 = nth j p 0 -> nth (S i) p 0 = nth (S j) p 0.
Proof.
  intros li lj e. destruct (chain_steps f cs n0 L i li) as [ei [ii [si ti]]]. destruct (chain_steps f cs n0 L j lj) as [ej [ij [sj tj]]]. fold p in si, ti, sj, tj.
  assert (ee : ei = ej) by (apply (count_one src cs (src ei) ei ej); [apply U1, ii|exact ii|exact ij|reflexivity|rewrite si, sj; symmetry; exact e]).
  subst ej. rewrite <- ti, <- tj. reflexivity.
Qed.
(* If the end of the chain is new, no node repeats *)
Hypothesis fresh_end : forall j, j < f -> nth f p 0 <> nth j p 0.
Lemma path_distinct i j : i < j <= f -> nth i p 0 <> nth j p 0.
Proof.
  intros lt e. assert (go : forall k, k <= f - j -> nth (i + k) p 0 = nth (j + k) p 0).
  { induction k as [|k IH]; intros le; [rewrite !Nat.add_0_r; exact e|]. rewrite !Nat.add_succ_r. apply step_det; [lia|lia|]. apply IH. lia. }
  specialize (go (f - j) (le_n _)). replace (j + (f - j)) with f in go by lia. apply (fresh_end (i + (f - j))); [lia|]. symmetry. exact go.
Qed.
Lemma srcs_in e : In e cs -> exists j, j < f /\ src e = nth j p 0.
Proof.
  intros ie. apply (path_at cs n0 L). refine (NoDup_length_incl _ _ _ (src e) (in_map src cs e ie)).
  - apply (NoDup_nth (firstn f p) 0). intros i j li lj eq. rewrite length_firstn in li, lj. rewrite !nth_firstn in eq. destruct (Nat.ltb_spec i f), (Nat.ltb_spec j f); try lia.
    destruct (Nat.lt_trichotomy i j) as [lt|[eqij|lt]]; [exfalso; exact (path_distinct i j ltac:(lia) eq)|exact eqij|exfalso; exact (path_distinct j i ltac:(lia) (eq_sym eq))].
  - unfold srcs. rewrite length_map, length_firstn. pose proof L as L0. unfold p, f in *. lia.
  - intros x i. destruct (path_at cs n0 L x i) as [j [lt ->]]. destruct (chain_steps f cs n0 L j lt) as [c [ic [sc _]]]. apply in_map_iff. exists c. split; [exact sc|exact ic].
Qed.
Theorem targets_once : forall e, In e cs -> count (tgt e) (tgts cs) <= 1.
Proof.
  intros e ie. eapply Nat.le_trans; [apply (count_le_by tgt src cs e); [|exact ie]|apply U1, ie].
  intros x y ix iy ex. destruct (srcs_in x ix) as [i [li si]]. destruct (srcs_in y iy) as [j [lj sj]].
  destruct (chain_steps f cs n0 L i li) as [ei [ii [si' ti]]]. destruct (chain_steps f cs n0 L j lj) as [ej [ij [sj' tj]]]. fold p in si', ti, sj', tj.
  assert (xe : x = ei) by (apply (count_one src cs (src x) x ei); [apply U1, ix|exact ix|exact ii|reflexivity|rewrite si, si'; reflexivity]).
  assert (ye : y = ej) by (apply (count_one src cs (src y) y ej); [apply U1, iy|exact iy|exact ij|reflexivity|rewrite sj, sj'; reflexivity]).
  subst x y. rewrite ti, tj in ex. destruct (Nat.lt_trichotomy i j) as [lt|[->|lt]]; [exfalso; exact (path_distinct (S i) (S j) ltac:(lia) ex)|rewrite si, sj; reflexivity|exfalso; exact (path_distinct (S j) (S i) ltac:(lia) (eq_sym ex))].
Qed.
End Twice.
