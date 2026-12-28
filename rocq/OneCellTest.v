(* The test of GrayChain.v is right: [one_chain] finds the chain between two parallel cells
   exactly when there is one and only one ([one_chain_sound], [one_chain_complete]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting Weakening GrayBasis GrayChain GraySupportFacts StrictCell StrictComplex StrictInterpret StrictTypedMap StrictOrder StrictFaces
  StrictClosureReconstruct OneCell OneCellSearch.
Import ListNotations.

Section Correct.
Context {K : Type} (G : Ctx K) (diagram : pasting G).
Local Notation inv := (pasting_context_invariant G diagram).

Lemma ends_grow (D : Ctx K) i A : dangling D i A -> forall v a b, variable_endpoints D v = Some (a, b) -> a < b.
Proof.
  induction 1 as [|D i A d IH|D i A x y d IH]; [| |exact IH].
  - intros v a b. unfold variable_endpoints. cbn [lookup len]. destruct (Nat.eqb v 0); [cbn; discriminate|discriminate].
  - pose proof (pasting_dangling_invariant D i A d) as [valid found]. pose proof (lookup_bound D i A found) as below.
    assert (same : forall a b, endpoints A = Some (var a, var b) -> a < b).
    { intros a b e. apply (IH i). unfold variable_endpoints. now rewrite found, e. }
    intros v a b. unfold variable_endpoints. cbn [lookup len]. destruct (Nat.eqb v (S (len D))).
    + destruct A as [|B t u]; [cbn; intros [= <- <-]; exact below|]. intros h. apply same.
      change (endpoints (arr (arr B t u) (var i) (var (len D)))) with (endpoints (arr B t u)) in h.
      destruct (endpoints (arr B t u)) as [[[p| | |] [q| | |]]|]; try discriminate. now injection h as -> ->.
    + destruct (Nat.eqb v (len D)).
      * destruct (endpoints A) as [[[p| | |] [q| | |]]|] eqn:e; try discriminate. intros h. injection h as h1 h2. subst. exact (same _ _ eq_refl).
      * exact (IH v a b).
Qed.
Lemma ends_grow_in (D : Ctx K) : pasting D -> forall v a b, variable_endpoints D v = Some (a, b) -> a < b.
Proof. intros [E z d]. exact (ends_grow E z star d). Qed.
Lemma end_below v a b : variable_endpoints G v = Some (a, b) -> b < len G.
Proof.
  intros ends. unfold variable_endpoints in ends. destruct (lookup G v) as [A|] eqn:found; [|discriminate].
  destruct (endpoints A) as [[[p| | |] [q| | |]]|] eqn:e; try discriminate. injection ends as -> ->.
  destruct (pasting_object_endpoints G inv v A a b found e) as [_ t]. exact (lookup_bound _ _ _ t).
Qed.
Lemma steps_spec v a b d : In (v, (a, b, d)) (steps G) <-> variable_endpoints G v = Some (a, b) /\ d = hom_degree G v.
Proof.
  unfold steps. rewrite in_flat_map. split.
  - intros (w & _ & h). destruct (variable_endpoints G w) as [[p q]|] eqn:e; [|easy]. destruct h as [[= <- <- <- <-]|[]]. auto.
  - intros [e ->]. exists v. split; [|rewrite e; now left]. apply in_seq. unfold variable_endpoints in e.
    destruct (lookup G v) as [A|] eqn:found; [|discriminate]. pose proof (lookup_bound G v A found). lia.
Qed.
Lemma tuples_spec fuel : forall x y k w, len G < fuel + x -> 0 < fuel -> In w (tuples (steps G) fuel x y k) <-> tensor_basis G x y k w.
Proof.
  pose proof (ends_grow_in G diagram) as grow.
  induction fuel as [|fuel IH]; intros x y k w enough low; [lia|]. cbn [tuples]. rewrite in_app_iff, in_flat_map. split.
  - intros [h|([v [[a b] e]] & here & h)].
    + destruct (Nat.eqb x y) eqn:xy; [|easy]. destruct (Nat.eqb k 0) eqn:k0; [|easy]. apply Nat.eqb_eq in xy, k0. destruct h as [<-|[]]. now split.
    + apply steps_spec in here as [ends ->]. destruct (Nat.eqb a x) eqn:ax; [|easy]. apply Nat.eqb_eq in ax as ->. destruct (Nat.leb _ k) eqn:dk; [|easy]. apply Nat.leb_le in dk.
      apply in_map_iff in h as (w' & <- & h). pose proof (grow v x b ends). pose proof (end_below v x b ends). apply IH in h; [|lia|lia].
      destruct h as [c g]. split; [exists b; now split|]. cbn [degree]. lia.
  - intros [c g]. destruct w as [|v w]; cbn [composable degree] in *.
    + left. subst. rewrite Nat.eqb_refl. now left.
    + right. destruct c as (b & ends & c). exists (v, (x, b, hom_degree G v)). split; [now apply steps_spec|].
      rewrite Nat.eqb_refl. replace (Nat.leb (hom_degree G v) k) with true by (symmetry; apply Nat.leb_le; lia). cbn [andb]. apply in_map.
      pose proof (grow v x b ends). pose proof (end_below v x b ends). apply IH; [lia|lia|split; [exact c|lia]].
Qed.
Lemma steps_nodup : NoDup (map fst (steps G)).
Proof.
  unfold steps. assert (h : forall l, NoDup l -> NoDup (map fst (flat_map (fun v => match variable_endpoints G v with Some (a, b) => [(v, (a, b, hom_degree G v))] | None => [] end) l))); [|apply h, seq_NoDup].
  induction 1 as [|v l out nd IH]; [constructor|]. cbn [flat_map]. destruct (variable_endpoints G v) as [[a b]|]; [|exact IH]. cbn. constructor; [|exact IH].
  intros here. apply out. apply in_map_iff in here as ([w p] & <- & here). apply in_flat_map in here as (z & iz & here). destruct (variable_endpoints G z) as [[p' q]|]; [|easy]. now destruct here as [[= <- _]|[]].
Qed.
Lemma tuples_nodup fuel : forall x y k, NoDup (tuples (steps G) fuel x y k).
Proof.
  induction fuel as [|fuel IH]; intros x y k; [constructor|]. cbn [tuples].
  assert (rest : forall ss, NoDup (map fst ss) -> let l := flat_map (fun '(v, (a, b, d)) => if Nat.eqb a x && Nat.leb d k then map (cons v) (tuples (steps G) fuel b y (k - d)) else []) ss in
    NoDup l /\ forall w, In w l -> exists v w', w = v :: w' /\ In v (map fst ss)).
  { induction ss as [|[v [[a b] d]] ss IHs]; intros nd; cbn; [split; [constructor|easy]|]. inversion nd as [|? ? out nd']; subst. destruct (IHs nd') as [n1 h1].
    assert (hd_ : NoDup (if Nat.eqb a x && Nat.leb d k then map (cons v) (tuples (steps G) fuel b y (k - d)) else []) /\
      forall w, In w (if Nat.eqb a x && Nat.leb d k then map (cons v) (tuples (steps G) fuel b y (k - d)) else []) -> exists w', w = v :: w').
    { destruct (_ && _); [|split; [constructor|easy]]. split; [apply map_cons_nodup; [intros ? ? [= ->]; reflexivity|apply IH]|]. intros w h. apply in_map_iff in h as (w' & <- & _). eauto. }
    destruct hd_ as [n0 h0]. split.
    - apply NoDup_app; [exact n0|exact n1|]. intros w i0 i1. destruct (h0 w i0) as [w' ->]. destruct (h1 _ i1) as (v' & w'' & [= <- _] & here). exact (out here).
    - intros w h. apply in_app_iff in h as [h|h]; [destruct (h0 w h) as [w' ->]; exists v, w'; auto|]. destruct (h1 w h) as (v' & w' & -> & here). exists v', w'. auto. }
  destruct (rest (steps G) steps_nodup) as [n h]. apply NoDup_app; [destruct (_ && _); repeat constructor; easy|exact n|].
  intros w i0 i1. destruct (h w i1) as (v & w' & -> & _). destruct (_ && _); [|easy]. now destruct i0 as [|[]].
Qed.
Lemma sorted_perm (l : list tuple) : Permutation (last_first G l) l.
Proof.
  assert (ins : forall rs w l, Permutation (insert G rs w l) (w :: l)).
  { intros rs w. induction l0 as [|v l0 IH]; [reflexivity|]. cbn. destruct (later G rs true w v); [reflexivity|]. rewrite IH. apply perm_swap. }
  unfold last_first. induction l as [|w l IH]; [reflexivity|]. cbn [fold_right]. rewrite ins. now constructor.
Qed.

(* From lists of generators to chains *)
Section Chains.
Context (x y n : nat).
Local Notation C := (tensor_complex G x y).
Local Notation gs := (map (gen_of G) (last_first G (generators G x y (S n)))).
Local Notation count := (count_occ tuple_eq_dec).
Lemma gen_in g : In g gs <-> g = gen_of G (gen_name g) /\ tensor_basis G x y (S n) (gen_name g).
Proof.
  rewrite in_map_iff. split.
  - intros (w & <- & h). split; [reflexivity|]. apply (Permutation_in _ (sorted_perm _)) in h. apply tuples_spec in h; [exact h|lia|lia].
  - intros [e b]. exists (gen_name g). split; [now symmetry|]. apply (Permutation_in _ (Permutation_sym (sorted_perm _))). apply tuples_spec; [lia|lia|exact b].
Qed.
Lemma gens_nodup : NoDup gs.
Proof.
  assert (nd : NoDup (last_first G (generators G x y (S n)))) by (apply (Permutation_NoDup (Permutation_sym (sorted_perm _))), tuples_nodup).
  revert nd. generalize (last_first G (generators G x y (S n))) as l. induction 1 as [|w l out nd IH]; cbn; constructor; auto.
  intros h. apply in_map_iff in h as (v & [= e _ _] & h). now subst.
Qed.
Lemma part_nodup c l : part c l -> NoDup l -> NoDup c.
Proof. induction 1 as [|g c l p IH|g c l p IH]; intros nd; inversion nd; subst; auto. constructor; auto. intros h. now apply (part_in _ _ p) in h. Qed.
Lemma part_same c d l : NoDup l -> part c l -> part d l -> (forall g, In g c <-> In g d) -> c = d.
Proof.
  intros nd p. revert d. induction p as [|g c l p IH|g c l p IH]; intros d q same; inversion nd as [|? ? out nd']; subst.
  - now inversion q.
  - inversion q as [|? ? ? q'|? e ? q']; subst; [now apply IH|]. exfalso. apply out, (part_in _ _ p), same. now left.
  - inversion q as [|? ? ? q'|? e ? q']; subst; [exfalso; apply out, (part_in _ _ q'), same; now left|]. f_equal. apply IH; auto.
    intros h. split; intros ih.
    + destruct (proj1 (same h) (or_intror ih)) as [->|]; [|assumption]. now apply (part_in _ _ p) in ih.
    + destruct (proj2 (same h) (or_intror ih)) as [->|]; [|assumption]. now apply (part_in _ _ q') in ih.
Qed.
Lemma part_filter f (l : list gen) : part (filter f l) l.
Proof. induction l as [|g l IH]; cbn; [constructor|]. destruct (f g); now constructor. Qed.
Lemma part_names c : part c gs -> Forall (tensor_basis G x y (S n)) (map gen_name c) /\ NoDup (map gen_name c).
Proof.
  intros p. split.
  - apply Forall_forall. intros w h. apply in_map_iff in h as (g & <- & h). apply (part_in _ _ p) in h. now apply gen_in in h.
  - pose proof (part_nodup _ _ p gens_nodup) as nd. assert (all : forall g, In g c -> g = gen_of G (gen_name g)) by (intros g h; now apply (part_in _ _ p), gen_in in h).
    clear p. induction nd as [|g c out nd IH]; cbn; constructor; [|apply IH; intros; apply all; now right].
    intros h. apply in_map_iff in h as (k & e & h). apply out. rewrite (all g (or_introl eq_refl)), <- e, <- (all k (or_intror h)). exact h.
Qed.
Lemma dedup_same (u : bag) : NoDup u -> dedup u = u.
Proof.
  induction 1 as [|w u out nd IH]; [reflexivity|]. cbn [dedup]. destruct (tuple_member w u) eqn:e; [now apply member_in in e|now rewrite IH].
Qed.
Lemma part_solves c s u : NoDup s -> NoDup u -> part c gs -> solves c (difference u s) <-> chain_equation C (map gen_name c) s u.
Proof.
  intros ns nu p. assert (faces : flat_map targets c = boundary_bag C true (map gen_name c) /\ flat_map sources c = boundary_bag C false (map gen_name c)).
  { assert (all : forall g, In g c -> g = gen_of G (gen_name g)) by (intros g h; now apply (part_in _ _ p), gen_in in h). clear p.
    unfold boundary_bag. induction c as [|g c IH]; [split; reflexivity|]. cbn [map flat_map]. destruct IH as [-> ->]; [intros; apply all; now right|].
    pose proof (all g (or_introl eq_refl)) as e. split; f_equal; now rewrite e at 1. }
  destruct faces as [t s']. unfold solves, tgt_count, src_count, difference, chain_equation. rewrite !dedup_same by assumption. rewrite t, s'. unfold bag_eq. rewrite bag_counts. split; intros h a; specialize (h a);
    rewrite ?count_occ_app, ?coef_add_all in *; cbn [coef] in *; lia.
Qed.
Lemma part_of (d : bag) : Forall (tensor_basis G x y (S n)) d -> NoDup d -> exists c, part c gs /\ bag_eq (map gen_name c) d.
Proof.
  intros graded nd. exists (filter (fun g => tuple_member (gen_name g) d) gs). split; [apply part_filter|].
  apply NoDup_Permutation; [apply part_names, part_filter|exact nd|]. intros w. rewrite in_map_iff. split.
  - intros (g & <- & h). apply filter_In in h as [_ h]. now apply member_in.
  - intros h. exists (gen_of G w). split; [reflexivity|]. apply filter_In. split; [|now apply member_in]. apply gen_in. split; [reflexivity|]. exact (proj1 (Forall_forall _ _) graded w h).
Qed.
Lemma moved e d s u : bag_eq (map gen_name e) d -> chain_equation C d s u -> chain_equation C (map gen_name e) s u.
Proof.
  intros same eq. unfold chain_equation, boundary_bag in *. transitivity (flat_map (boundary_piece C true) d ++ s); [now apply Permutation_app_tail, bag_map_congr|].
  transitivity (flat_map (boundary_piece C false) d ++ u); [exact eq|]. apply Permutation_app_tail, bag_map_congr. now symmetry.
Qed.
Lemma difference_names u s : NoDup (names (difference u s)).
Proof. unfold difference. apply add_all_nodup, add_all_nodup. constructor. Qed.
Lemma parts_agree c d : part c gs -> part d gs -> bag_eq (map gen_name c) (map gen_name d) -> c = d.
Proof.
  intros p q e. apply (part_same c d gs gens_nodup p q). assert (one : forall c d, part c gs -> part d gs -> bag_eq (map gen_name c) (map gen_name d) -> forall g, In g c -> In g d); [|intros g; split; apply one; auto; now symmetry].
  clear - diagram. intros c d p q e g h. pose proof (part_in _ _ p _ h) as ig. apply gen_in in ig as [eg _]. apply (in_map gen_name) in h. apply (Permutation_in _ e) in h.
  apply in_map_iff in h as (k & ek & h). pose proof (part_in _ _ q _ h) as ik. apply gen_in in ik as [ek' _]. rewrite eg, <- ek, <- ek'. exact h.
Qed.

(* ** The test says that there is exactly one cell from X to Y *)
Context (X Y : tower) (cX : is_cell C n X) (cY : is_cell C n Y) (par : parallel X Y).
Lemma cell_nodup k Z : is_cell C k Z -> NoDup (top Z).
Proof.
  intros cell. destruct (pasting_order G diagram) as [r oriented]. pose proof (tensor_radical G inv x y r oriented k _ cell) as h.
  now apply (NoDup_count_occ tuple_eq_dec).
Qed.
Local Notation nX := (cell_nodup n X cX). Local Notation nY := (cell_nodup n Y cY).
Lemma chain_nodup d : is_cell C (S n) (cell_step X Y d) -> NoDup d.
Proof. exact (cell_nodup (S n) _). Qed.
Theorem one_chain_sound c : one_chain G x y n (top X) (top Y) = Some c ->
  is_cell C (S n) (cell_step X Y c) /\ forall d, is_cell C (S n) (cell_step X Y d) -> bag_eq d c.
Proof.
  unfold one_chain. destruct (search gs (difference (top Y) (top X))) as [|c' [|? ?]] eqn:found; try discriminate. intros [= <-].
  apply (search_one gs _ c' gens_nodup (difference_names _ _)) in found as [[p s] only]. split.
  - destruct (part_names c' p) as [graded _]. cbn [is_cell]. repeat (split; [assumption|]). split; [now apply (part_solves _ _ _ nX nY)|exact graded].
  - intros d cell. pose proof (chain_nodup d cell) as nd. destruct cell as (_ & _ & _ & eq & graded). destruct (part_of d graded nd) as (e & q & same).
    assert (h : solves e (difference (top Y) (top X))) by (apply (part_solves e _ _ nX nY q); exact (moved e d _ _ same eq)).
    now rewrite <- same, (only e q h).
Qed.
Theorem one_chain_complete c : is_cell C (S n) (cell_step X Y c) -> (forall d, is_cell C (S n) (cell_step X Y d) -> bag_eq d c) ->
  exists d, one_chain G x y n (top X) (top Y) = Some d /\ bag_eq d c.
Proof.
  intros cell only. pose proof (chain_nodup c cell) as nd. destruct cell as (_ & _ & _ & eq & graded). destruct (part_of c graded nd) as (e & q & same).
  exists (map gen_name e). split; [|exact same]. unfold one_chain.
  replace (search gs (difference (top Y) (top X))) with [e]; [reflexivity|]. symmetry. apply (search_one gs _ e gens_nodup (difference_names _ _)). split.
  - split; [exact q|]. apply (part_solves e _ _ nX nY q). exact (moved e c _ _ same eq).
  - intros d p s. apply (parts_agree d e p q). rewrite same. apply only. cbn [is_cell]. repeat (split; [assumption|]). split; [now apply (part_solves _ _ _ nX nY)|now apply part_names].
Qed.

Lemma dedup_nodup (u : support) : NoDup (dedup u).
Proof.
  induction u as [|w u IH]; [constructor|]. cbn [dedup]. destruct (tuple_member w u) eqn:e; [exact IH|]. constructor; [|exact IH].
  intros h. enough (tuple_member w u = true) by congruence. apply member_in. clear - h. induction u as [|v u IH]; [easy|]. cbn [dedup] in h. destruct (tuple_member v u); [right; auto|destruct h; [now left|right; auto]].
Qed.
Lemma one_chain_congr s u s' u' : (forall w, In w s <-> In w s') -> (forall w, In w u <-> In w u') -> one_chain G x y n s u = one_chain G x y n s' u'.
Proof.
  intros hs hu. unfold one_chain. replace (search gs (difference u' s')) with (search gs (difference u s)); [reflexivity|]. apply search_ext; [apply difference_names..|].
  assert (same : forall p q : support, (forall w, In w p <-> In w q) -> forall a, count (dedup p) a = count (dedup q) a).
  { intros p q h. apply Permutation_count_occ, NoDup_Permutation; [apply dedup_nodup..|]. intros w. now rewrite !dedup_in. }
  intros a. unfold difference. rewrite !coef_add_all. now rewrite (same _ _ hs a), (same _ _ hu a).
Qed.
(* The same without a cell: the test for any two supports, read as sets *)
Definition solution (s u : support) (d : bag) := NoDup d /\ Forall (tensor_basis G x y (S n)) d /\ chain_equation C d (dedup s) (dedup u).
Lemma part_solution c s u : part c gs -> solves c (difference u s) <-> solution s u (map gen_name c).
Proof.
  intros p. assert (e : difference u s = difference (dedup u) (dedup s)) by (unfold difference; now rewrite !(dedup_same (dedup _)) by apply dedup_nodup).
  rewrite e, (part_solves c _ _ (dedup_nodup s) (dedup_nodup u) p). destruct (part_names c p) as [graded nd]. unfold solution. tauto.
Qed.
Theorem one_chain_solution s u c : one_chain G x y n s u = Some c -> solution s u c /\ forall d, solution s u d -> bag_eq d c.
Proof.
  unfold one_chain. destruct (search gs (difference u s)) as [|c' [|? ?]] eqn:found; try discriminate. intros [= <-].
  apply (search_one gs _ c' gens_nodup (difference_names _ _)) in found as [[p e] only]. split; [now apply part_solution|].
  intros d (nd & graded & eq). destruct (part_of d graded nd) as (c & q & same). rewrite <- same, (only c q); [reflexivity|]. apply (part_solution c s u q).
  split; [now apply part_names|]. split; [now apply part_names|exact (moved c d _ _ same eq)].
Qed.
Theorem solution_one_chain s u c : solution s u c -> (forall d, solution s u d -> bag_eq d c) -> exists d, one_chain G x y n s u = Some d /\ bag_eq d c.
Proof.
  intros (nd & graded & eq) only. destruct (part_of c graded nd) as (e & q & same). exists (map gen_name e). split; [|exact same]. unfold one_chain.
  replace (search gs (difference u s)) with [e]; [reflexivity|]. symmetry. apply (search_one gs _ e gens_nodup (difference_names _ _)). split.
  - split; [exact q|]. apply (part_solution e s u q). split; [now apply part_names|]. split; [now apply part_names|exact (moved e c _ _ same eq)].
  - intros d p h. apply (parts_agree d e p q). rewrite same. now apply only, part_solution.
Qed.
End Chains.
End Correct.
