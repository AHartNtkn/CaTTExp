(* The search of GrayChain.v is right, for generators in any order: [search_one]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith Lia.
From CaTTExp Require Import GrayBasis GrayChain StrictCell.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation count := (count_occ tuple_eq_dec).

Lemma tuple_eqb_spec a b : tuple_eqb a b = true <-> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; cbn; split; try congruence; intros h.
  - apply andb_true_iff in h as [e h]. apply Nat.eqb_eq in e. apply IH in h. congruence.
  - injection h as -> ->. rewrite Nat.eqb_refl. now apply IH.
Qed.
Lemma coef_add z a r b : coef (add z a r) b = (if tuple_eqb b a then z else 0) + coef r b.
Proof.
  induction r as [|[c y] r IH]; cbn [add coef]; [destruct (tuple_eqb b a); lia|].
  destruct (tuple_eqb a c) eqn:ac; cbn [coef].
  - apply tuple_eqb_spec in ac as ->. destruct (tuple_eqb b c); lia.
  - rewrite IH. destruct (tuple_eqb b c) eqn:bc; [|reflexivity]. destruct (tuple_eqb b a) eqn:ba; [|lia].
    apply tuple_eqb_spec in bc, ba. assert (tuple_eqb a c = true) by (apply tuple_eqb_spec; congruence). congruence.
Qed.
Lemma coef_add_all z xs r b : coef (add_all z xs r) b = z * Z.of_nat (count xs b) + coef r b.
Proof.
  induction xs as [|x xs IH]; cbn [add_all fold_right count_occ]; [lia|]. rewrite coef_add. unfold add_all in IH. rewrite IH.
  destruct (tuple_eq_dec x b) as [->|ne].
  - assert (e : tuple_eqb b b = true) by now apply tuple_eqb_spec. rewrite e. lia.
  - destruct (tuple_eqb b x) eqn:e; [apply tuple_eqb_spec in e; congruence|lia].
Qed.
(* r has one entry for each tuple *)
Definition names (r : signed_chain) := map fst r.
Lemma add_names z a r : forall b, In b (names (add z a r)) <-> b = a \/ In b (names r).
Proof.
  induction r as [|[c y] r IH]; intros b; cbn; [intuition|]. destruct (tuple_eqb a c) eqn:e; cbn; [apply tuple_eqb_spec in e as ->; intuition|]. rewrite IH. intuition.
Qed.
Lemma add_nodup z a r : NoDup (names r) -> NoDup (names (add z a r)).
Proof.
  induction r as [|[c y] r IH]; cbn; [repeat constructor; easy|]. intros nd. inversion nd as [|? ? out nd']; subst.
  destruct (tuple_eqb a c) eqn:e; cbn; constructor; auto. change (~ In c (names (add z a r))). rewrite add_names. intros [->|here]; [|contradiction].
  assert (tuple_eqb a a = true) by now apply tuple_eqb_spec. congruence.
Qed.
Lemma add_all_nodup z xs r : NoDup (names r) -> NoDup (names (add_all z xs r)).
Proof. intros nd. induction xs; cbn; auto using add_nodup. Qed.
Lemma zero_spec r : NoDup (names r) -> is_zero r = true <-> forall a, coef r a = 0.
Proof.
  induction r as [|[c y] r IH]; cbn; [easy|]. intros nd. inversion nd as [|? ? out nd']; subst. specialize (IH nd'). rewrite andb_true_iff, Z.eqb_eq, IH. split.
  - intros [-> h] a. destruct (tuple_eqb a c); auto.
  - intros h. pose proof (h c) as hc. assert (e : tuple_eqb c c = true) by now apply tuple_eqb_spec. rewrite e in hc. split; [exact hc|].
    intros a. destruct (tuple_eqb a c) eqn:ac; [|specialize (h a); now rewrite ac in h]. apply tuple_eqb_spec in ac as ->.
    clear - out. induction r as [|[d z] r IH]; [reflexivity|]. cbn in *. destruct (tuple_eqb c d) eqn:cd; [apply tuple_eqb_spec in cd as ->; tauto|]. apply IH. tauto.
Qed.

(* [part c gs]: c is a sublist of gs *)
Inductive part : list gen -> list gen -> Prop :=
| part_nil : part [] [] | part_skip g c gs : part c gs -> part c (g :: gs) | part_take g c gs : part c gs -> part (g :: c) (g :: gs).
(* c has the boundary r *)
Definition tgt_count c a := count (flat_map targets c) a.
Definition src_count c a := count (flat_map sources c) a.
Definition solves c r := forall a, Z.of_nat (tgt_count c a) - Z.of_nat (src_count c a) = coef r a.

Lemma part_in c gs : part c gs -> forall g, In g c -> In g gs.
Proof. induction 1; cbn; intros; intuition (subst; auto). Qed.
Lemma member_in a xs : tuple_member a xs = true <-> In a xs.
Proof. unfold tuple_member. rewrite existsb_exists. split; [intros (b & here & e); apply tuple_eqb_spec in e; now subst|intros here; exists a; split; auto; now apply tuple_eqb_spec]. Qed.
Lemma solves_minus g c r : solves (g :: c) r <-> solves c (minus g r).
Proof.
  unfold solves, minus, tgt_count, src_count. cbn [flat_map]. split; intros h a; specialize (h a); rewrite !count_occ_app, ?coef_add_all in *; lia.
Qed.
Lemma solves_reach c gs r a : part c gs -> solves c r -> reaches gs (coef r a) a = true.
Proof.
  intros p s. specialize (s a). unfold tgt_count, src_count in s. destruct (coef r a) as [|z|z] eqn:e; [reflexivity|..]; cbn [reaches]; apply existsb_exists.
  - assert (here : In a (flat_map targets c)) by (apply (count_occ_In tuple_eq_dec); lia). apply in_flat_map in here as (g & ig & h).
    exists g. split; [exact (part_in _ _ p _ ig)|now apply member_in].
  - assert (here : In a (flat_map sources c)) by (apply (count_occ_In tuple_eq_dec); lia). apply in_flat_map in here as (g & ig & h).
    exists g. split; [exact (part_in _ _ p _ ig)|now apply member_in].
Qed.
Lemma solves_open c gs g r : part c gs -> solves c r -> open_ gs g r = true.
Proof. intros p s. apply forallb_forall. intros a _. now apply (solves_reach c). Qed.
Lemma minus_nodup g r : NoDup (names r) -> NoDup (names (minus g r)).
Proof. intros. now apply add_all_nodup, add_all_nodup. Qed.

Lemma search_sound gs : forall r c, NoDup (names r) -> In c (search gs r) -> part c gs /\ solves c r.
Proof.
  induction gs as [|g gs IH]; intros r c nd.
  - cbn. destruct (is_zero r) eqn:z; [|easy]. intros [<-|[]]. split; [constructor|]. intros a. now rewrite (proj1 (zero_spec r nd) z a).
  - cbn [search]. set (w := if open_ gs g r then search gs r else []).
    assert (hw : In c w -> part c (g :: gs) /\ solves c r).
    { unfold w. destruct (open_ gs g r); [|easy]. intros h. apply IH in h as [p s]; [|exact nd]. split; [now constructor|exact s]. }
    assert (hr : In c (if open_ gs g (minus g r) then map (cons g) (search gs (minus g r)) else []) -> part c (g :: gs) /\ solves c r).
    { destruct (open_ gs g (minus g r)); [|easy]. intros h. apply in_map_iff in h as (d & <- & h). apply IH in h as [p s]; [|now apply minus_nodup]. split; [now constructor|now apply solves_minus]. }
    destruct w as [|? [|? ?]]; intros h; [apply hr, h|apply in_app_iff in h as [h|h]; [now apply hw|now apply hr]|now apply hw].
Qed.
Lemma search_complete gs : forall r c, NoDup (names r) -> part c gs -> solves c r -> In c (search gs r) \/ (2 <= length (search gs r))%nat.
Proof.
  induction gs as [|g gs IH]; intros r c nd p s.
  - inversion p; subst. left. cbn. replace (is_zero r) with true; [now left|]. symmetry. apply (zero_spec r nd). intros a. now rewrite <- (s a).
  - cbn [search]. set (w := if open_ gs g r then search gs r else []). set (t := if open_ gs g (minus g r) then map (cons g) (search gs (minus g r)) else []).
    assert (goal : In c (w ++ t) \/ (2 <= length (w ++ t))%nat).
    { inversion p as [|? ? ? q|? d ? q]; subst.
      - unfold w. rewrite (solves_open c gs g r q s). destruct (IH r c nd q s) as [h|h]; [left; apply in_app_iff; now left|right; rewrite length_app; lia].
      - apply solves_minus in s. unfold t. rewrite (solves_open d gs g _ q s). destruct (IH _ d (minus_nodup g r nd) q s) as [h|h];
          [left; apply in_app_iff; right; now apply in_map|right; rewrite length_app, length_map; lia]. }
    destruct w as [|? [|? ?]]; auto. right. cbn. lia.
Qed.
Lemma map_cons_nodup {A} (g : A) l : (forall x y : list A, g :: x = g :: y -> x = y) -> NoDup l -> NoDup (map (cons g) l).
Proof. intros inj. induction 1 as [|x l out nd IH]; cbn; constructor; auto. intros h. apply in_map_iff in h as (y & e & h). apply inj in e as ->. contradiction. Qed.
Lemma search_nodup gs : forall r, NoDup gs -> NoDup (names r) -> NoDup (search gs r).
Proof.
  induction gs as [|g gs IH]; intros r ng nd; cbn [search]; [destruct (is_zero r); repeat constructor; easy|]. inversion ng as [|? ? out ng']; subst.
  set (w := if open_ gs g r then search gs r else []). set (t := if open_ gs g (minus g r) then map (cons g) (search gs (minus g r)) else []).
  assert (nw : NoDup w) by (unfold w; destruct (open_ gs g r); [now apply IH|constructor]).
  assert (goal : NoDup (w ++ t)).
  { apply NoDup_app; [exact nw| |].
    - unfold t. destruct (open_ gs g (minus g r)); [|constructor]. apply map_cons_nodup; [intros ? ? [= ->]; reflexivity|]. apply IH; [exact ng'|now apply minus_nodup].
    - intros c hw ht. unfold t in ht. destruct (open_ gs g (minus g r)); [|easy]. apply in_map_iff in ht as (d & <- & _).
      unfold w in hw. destruct (open_ gs g r); [|easy]. apply search_sound in hw as [p _]; [|exact nd]. apply out. apply (part_in _ _ p). now left. }
  destruct w as [|? [|? ?]]; auto.
Qed.

(* Exactly one sublist has the boundary r, and it is c *)
Theorem search_one gs r c : NoDup gs -> NoDup (names r) ->
  search gs r = [c] <-> (part c gs /\ solves c r) /\ forall d, part d gs -> solves d r -> d = c.
Proof.
  intros ng nd. split.
  - intros e. split; [apply search_sound; [exact nd|rewrite e; now left]|]. intros d p s. destruct (search_complete gs r d nd p s) as [h|h]; rewrite e in h; cbn in h; [now destruct h as [->|[]]|lia].
  - intros [[p s] only]. assert (all : forall d, In d (search gs r) -> d = c) by (intros d h; apply search_sound in h as [q t]; auto).
    pose proof (search_nodup gs r ng nd) as nr. destruct (search_complete gs r c nd p s) as [h|h]; destruct (search gs r) as [|a [|b l]]; cbn in h; try lia; try easy.
    + now rewrite (all a) by now left.
    + rewrite (all a), (all b) in nr by (cbn; auto). inversion nr as [|? ? out _]; subst. exfalso. apply out. now left.
    + rewrite (all a), (all b) in nr by (cbn; auto). inversion nr as [|? ? out _]; subst. exfalso. apply out. now left.
Qed.

(* The search reads a boundary only through its coefficients *)
Lemma search_ext gs : forall r r', NoDup (names r) -> NoDup (names r') -> (forall a, coef r a = coef r' a) -> search gs r = search gs r'.
Proof.
  induction gs as [|g gs IH]; intros r r' nd nd' same; cbn [search].
  - replace (is_zero r') with (is_zero r); [reflexivity|]. apply eq_true_iff_eq. rewrite !zero_spec by assumption. split; intros h a; specialize (h a); [rewrite <- same|rewrite same]; exact h.
  - assert (step : forall a, coef (minus g r) a = coef (minus g r') a) by (intros a; unfold minus; now rewrite !coef_add_all, same).
    assert (open : forall q q', (forall a, coef q a = coef q' a) -> open_ gs g q = open_ gs g q') by (intros q q' h; unfold open_; apply eq_true_iff_eq; rewrite !forallb_forall; split; intros f a i; specialize (f a i); [rewrite <- h|rewrite h]; exact f).
    rewrite (open r r' same), (open _ _ step), (IH r r' nd nd' same), (IH _ _ (minus_nodup g r nd) (minus_nodup g r' nd') step). reflexivity.
Qed.
