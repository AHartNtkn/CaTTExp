(* Words with cells of type ≡ (notes/surface-faithfulness.md §1), and their normal form.

   A word of cells of type ≡ is built like a word of arrows, from atoms, refl,
   composites, and whiskers by arrows. An arrow |c| is made from a cell c : u ≡ v. The
   laws are (A), (U) and (D₀) for both sorts, (u) |refl_t| = 1_t, and (i≡): |·| commutes
   with composites and whiskers.

   The normal form of a word is the normal form of NormalForm.v of the word of arrows
   that is left when |·| is erased, and refl is read as 1. The theorem ([equal_iff]): two
   typed words of one sort are equal exactly when these normal forms agree. So the two
   sorts need no second normal form, as in §2 of notes/surface-decision-procedure.md.

   *Sorts.* The type of an n-cell is a tower of n types, each → or ≡, and above an ≡
   there are only ≡. The sort is the first level that is ≡. It is n + 1 for an arrow,
   and n for a cell of type u ≡ v between arrows. A lower sort is that of a cell between
   cells of type ≡. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Surface.NormalForm Surface.NormalFormSound.

Section TwoSorts.
Context {Atom : Type} (adim asort : Atom -> nat).
Inductive word := WLeaf (x : Atom) | WOne (e : word) | WRefl (e : word) | WComp (a b : word) | WBar (e : word).
Fixpoint erase e : @expr Atom := match e with
  | WLeaf x => Leaf x | WOne e | WRefl e => One (erase e) | WComp a b => Comp (erase a) (erase b) | WBar e => erase e end.
Local Abbreviation dim := (edim adim).
Local Abbreviation nf := (nf adim).
Definition wdim e := dim (erase e).

(* e has the sort m. In a composite the factor of lower dimension p is a cell of the
   level p + 1 of the type of the other one, so its sort is the same up to there. *)
Fixpoint sorted m e : Prop := match e with
  | WLeaf x => m = asort x
  | WOne e => m = S (S (wdim e)) /\ sorted (S (wdim e)) e
  | WRefl e => sorted m e
  | WComp a b => m <= S (Nat.max (wdim a) (wdim b)) /\ sorted (Nat.min m (S (wdim a))) a /\ sorted (Nat.min m (S (wdim b))) b
  | WBar e => m = S (wdim e) /\ sorted (wdim e) e end.
Hypothesis asort_bounds : forall x, 1 <= asort x <= S (adim x).

Context (aface : bool -> Atom -> word).
Definition eface l x := erase (aface l x).
(* Composites meet up to equality of the erased faces. Then the faces have one sort and are
   equal as words of that sort ([composites_meet]). *)
Definition typed m e := sorted m e /\ NormalFormSound.typed adim eface (erase e).
Hypothesis aface_sorted : forall l x, 1 <= adim x -> sorted (Nat.min (asort x) (adim x)) (aface l x).
Hypothesis eface_dim : forall l x, dim (eface l x) = pred (adim x).
Hypothesis eface_typed : forall l x, 1 <= adim x -> NormalFormSound.typed adim eface (eface l x).
Hypothesis eface_globular : forall l x, 2 <= adim x -> nf (face adim eface l (eface true x)) = nf (face adim eface l (eface false x)).

(* The identity of a cell, of either sort *)
Definition unit_ (arrow : bool) e := if arrow then WOne e else WRefl e.
Local Abbreviation three a b c := (NormalForm.three adim (erase a) (erase b) (erase c)).

(* Equality of words of the sort m. A unit may be removed whenever the composite is
   typed: then the unit is on a cell equal to a face of the other factor. *)
Inductive equal : nat -> word -> word -> Prop :=
| w_refl m a : typed m a -> equal m a a
| w_sym m a b : equal m a b -> equal m b a
| w_trans m a b c : equal m a b -> equal m b c -> equal m a c
| w_law m a b : typed m a -> typed m b -> law a b -> equal m a b
| w_one a b : equal (S (wdim a)) a b -> equal (S (S (wdim a))) (WOne a) (WOne b)
| w_refl_ m a b : equal m a b -> equal m (WRefl a) (WRefl b)
| w_bar a b : equal (wdim a) a b -> equal (S (wdim a)) (WBar a) (WBar b)
| w_comp m a b a' b' : typed m (WComp a b) -> typed m (WComp a' b') ->
    equal (Nat.min m (S (wdim a))) a a' -> equal (Nat.min m (S (wdim b))) b b' -> equal m (WComp a b) (WComp a' b')
with law : word -> word -> Prop :=
| l_assoc a b c : three a b c -> law (WComp (WComp a b) c) (WComp a (WComp b c))
| l_unit_left u e c : S (wdim e) <= wdim c -> law (WComp (unit_ u e) c) c
| l_unit_right u e c : S (wdim e) <= wdim c -> law (WComp c (unit_ u e)) c
| l_whisker_right u c d : wdim d <= wdim c -> law (WComp (unit_ u c) d) (unit_ u (WComp c d))
| l_whisker_left u c d : wdim c <= wdim d -> law (WComp c (unit_ u d)) (unit_ u (WComp c d))
| l_distribute_left f a b : wdim f = 1 -> 2 <= wdim a -> 2 <= wdim b -> law (WComp f (WComp a b)) (WComp (WComp f a) (WComp f b))
| l_distribute_right f a b : wdim f = 1 -> 2 <= wdim a -> 2 <= wdim b -> law (WComp (WComp a b) f) (WComp (WComp a f) (WComp b f))
(* (u) *)
| l_bar_refl e : law (WBar (WRefl e)) (WOne e)
(* (i≡) *)
| l_bar_comp a b : wdim a = wdim b -> law (WBar (WComp a b)) (WComp (WBar a) (WBar b))
| l_bar_left a b : wdim a < wdim b -> law (WBar (WComp a b)) (WComp a (WBar b))
| l_bar_right a b : wdim b < wdim a -> law (WBar (WComp a b)) (WComp (WBar a) b).

(* ** An erased word, read at a sort *)
Fixpoint sortable m (e : @expr Atom) : Prop := match e with
  | Leaf x => m = asort x \/ (asort x = adim x /\ m = S (adim x))
  | One e => (m = S (S (dim e)) /\ sortable (S (dim e)) e) \/ (m <= S (dim e) /\ sortable m e)
  | Comp a b => m <= S (Nat.max (dim a) (dim b)) /\ sortable (Nat.min m (S (dim a))) a /\ sortable (Nat.min m (S (dim b))) b end.
Fixpoint reify m (e : @expr Atom) : word := match e with
  | Leaf x => if Nat.eqb m (asort x) then WLeaf x else WBar (WLeaf x)
  | One e => if Nat.eqb m (S (S (dim e))) then WOne (reify (S (dim e)) e) else WRefl (reify m e)
  | Comp a b => WComp (reify (Nat.min m (S (dim a))) a) (reify (Nat.min m (S (dim b))) b) end.
Lemma erase_reify m e : erase (reify m e) = e.
Proof.
  revert m. induction e as [x|e IH|a IHa b IHb]; intros m; cbn [reify]; [destruct (Nat.eqb _ _); reflexivity| |cbn; now rewrite IHa, IHb].
  destruct (Nat.eqb _ _); cbn; now rewrite IH.
Qed.
Lemma wdim_reify m e : wdim (reify m e) = dim e. Proof. unfold wdim. now rewrite erase_reify. Qed.
Lemma sortable_bounds m e : sortable m e -> 1 <= m <= S (dim e).
Proof.
  revert m. induction e as [x|e IH|a IHa b IHb]; intros m; cbn [sortable edim].
  - pose proof (asort_bounds x). lia.
  - intros [[-> h]|[le h]]; [lia|]. apply IH in h. lia.
  - intros (le & ha & hb). apply IHa in ha. lia.
Qed.
Lemma reify_sorted m e : sortable m e -> sorted m (reify m e).
Proof.
  revert m. induction e as [x|e IH|a IHa b IHb]; intros m; cbn [sortable reify].
  - intros h. destruct (Nat.eqb_spec m (asort x)) as [->|ne]; [reflexivity|]. cbn [sorted]. unfold wdim. cbn. lia.
  - intros [[-> h]|[le h]].
    + rewrite Nat.eqb_refl. cbn [sorted]. rewrite wdim_reify. auto.
    + destruct (Nat.eqb_spec m (S (S (dim e)))); [lia|]. cbn [sorted]. auto.
  - intros (le & ha & hb). cbn [sorted]. rewrite !wdim_reify. auto.
Qed.
Lemma sortable_up e : sortable (dim e) e -> sortable (S (dim e)) e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [sortable edim].
  - lia.
  - intros [[eq h]|[le h]]; [lia|]. left. auto.
  - intros (le & ha & hb). split; [lia|]. split.
    + destruct (Nat.le_gt_cases (dim b) (dim a)); [|now replace (Nat.min (S (Nat.max (dim a) (dim b))) (S (dim a))) with (Nat.min (Nat.max (dim a) (dim b)) (S (dim a))) by lia].
      replace (Nat.min _ _) with (S (dim a)) by lia. apply IHa. now replace (dim a) with (Nat.min (Nat.max (dim a) (dim b)) (S (dim a))) at 1 by lia.
    + destruct (Nat.le_gt_cases (dim a) (dim b)); [|now replace (Nat.min (S (Nat.max (dim a) (dim b))) (S (dim b))) with (Nat.min (Nat.max (dim a) (dim b)) (S (dim b))) by lia].
      replace (Nat.min _ _) with (S (dim b)) by lia. apply IHb. now replace (dim b) with (Nat.min (Nat.max (dim a) (dim b)) (S (dim b))) at 1 by lia.
Qed.
Lemma sorted_sortable m e : sorted m e -> sortable m (erase e).
Proof.
  revert m. induction e as [x|e IH|e IH|a IHa b IHb|e IH]; intros m; cbn [sorted erase sortable].
  - auto.
  - intros [-> h]. left. auto.
  - intros h. apply IH in h. pose proof (sortable_bounds _ _ h). right. split; [lia|exact h].
  - intros (le & ha & hb). auto.
  - intros [-> h]. apply sortable_up. auto.
Qed.
Lemma reify_typed m e : sortable m e -> NormalFormSound.typed adim eface e -> typed m (reify m e).
Proof. intros s t. split; [now apply reify_sorted|now rewrite erase_reify]. Qed.

Lemma sorted_comp m a b p q : wdim a = p -> wdim b = q -> m <= S (Nat.max p q) -> sorted (Nat.min m (S p)) a -> sorted (Nat.min m (S q)) b -> sorted m (WComp a b).
Proof. intros <- <-. now repeat split. Qed.

(* ** Pushing |·| to the atoms, by (u) and (i≡) *)
Local Ltac fits := match goal with H : sortable ?m ?e |- sortable ?n ?e => replace n with m by lia; exact H end.
Lemma bar_reify e : sortable (dim e) e -> NormalFormSound.typed adim eface e -> equal (S (dim e)) (WBar (reify (dim e) e)) (reify (S (dim e)) e).
Proof.
  assert (barred : forall e, sortable (dim e) e -> NormalFormSound.typed adim eface e -> typed (S (dim e)) (WBar (reify (dim e) e))).
  { intros e0 s t. split; [|cbn; now rewrite erase_reify]. cbn [sorted]. rewrite wdim_reify. split; [reflexivity|now apply reify_sorted]. }
  induction e as [x|e IH|a IHa b IHb]; intros s t; pose proof (barred _ s t) as left; pose proof (reify_typed _ _ (sortable_up _ s) t) as right.
  - cbn [reify edim sortable] in *. replace (Nat.eqb (adim x) (asort x)) with true in * by (symmetry; apply Nat.eqb_eq; lia).
    destruct (Nat.eqb_spec (S (adim x)) (asort x)); [lia|]. now apply w_refl.
  - cbn [reify edim] in *. destruct (Nat.eqb_spec (S (dim e)) (S (S (dim e)))); [lia|]. rewrite Nat.eqb_refl in *.
    now apply w_law; [| |apply l_bar_refl].
  - cbn [sortable edim] in s. destruct s as (_ & sa & sb). destruct t as (ta & tb & t'). cbn [reify edim] in *.
    set (n := Nat.max (dim a) (dim b)) in *.
    destruct (Nat.lt_trichotomy (dim a) (dim b)) as [lt|[eq|lt]].
    + replace (Nat.min (S n) (S (dim a))) with (Nat.min n (S (dim a))) in * by lia. replace (Nat.min (S n) (S (dim b))) with (S (dim b)) in * by lia.
      replace (Nat.min n (S (dim b))) with (dim b) in * by lia.
      assert (mid : typed (S n) (WComp (reify (Nat.min n (S (dim a))) a) (WBar (reify (dim b) b)))).
      { destruct (barred b sb tb) as [sb' _]. split; [|cbn; now rewrite !erase_reify].
        apply (sorted_comp _ _ _ (dim a) (dim b)); [unfold wdim; cbn [erase]; now rewrite erase_reify..|lia| |].
        - replace (Nat.min (S n) (S (dim a))) with (Nat.min n (S (dim a))) by lia. now apply reify_sorted.
        - replace (Nat.min (S n) (S (dim b))) with (S (dim b)) by lia. exact sb'. }
      apply w_trans with (WComp (reify (Nat.min n (S (dim a))) a) (WBar (reify (dim b) b))).
      * apply w_law; [exact left|exact mid|]. apply l_bar_left. now rewrite !wdim_reify.
      * apply w_comp; [exact mid|exact right|..].
        -- rewrite wdim_reify. replace (Nat.min (S n) (S (dim a))) with (Nat.min n (S (dim a))) by lia. apply w_refl. now apply reify_typed.
        -- unfold wdim. cbn [erase]. rewrite erase_reify. replace (Nat.min (S n) (S (dim b))) with (S (dim b)) by lia. now apply IHb.
    + replace (Nat.min (S n) (S (dim a))) with (S (dim a)) in * by lia. replace (Nat.min (S n) (S (dim b))) with (S (dim b)) in * by lia.
      replace (Nat.min n (S (dim a))) with (dim a) in * by lia. replace (Nat.min n (S (dim b))) with (dim b) in * by lia.
      assert (mid : typed (S n) (WComp (WBar (reify (dim a) a)) (WBar (reify (dim b) b)))).
      { destruct (barred a sa ta) as [sa' _], (barred b sb tb) as [sb' _]. split; [|cbn; now rewrite !erase_reify].
        apply (sorted_comp _ _ _ (dim a) (dim b)); [unfold wdim; cbn [erase]; now rewrite erase_reify..|lia| |].
        - replace (Nat.min (S n) (S (dim a))) with (S (dim a)) by lia. exact sa'.
        - replace (Nat.min (S n) (S (dim b))) with (S (dim b)) by lia. exact sb'. }
      apply w_trans with (WComp (WBar (reify (dim a) a)) (WBar (reify (dim b) b))).
      * apply w_law; [exact left|exact mid|]. apply l_bar_comp. now rewrite !wdim_reify.
      * apply w_comp; [exact mid|exact right|..]; unfold wdim; cbn [erase]; rewrite erase_reify.
        -- replace (Nat.min (S n) (S (dim a))) with (S (dim a)) by lia. now apply IHa.
        -- replace (Nat.min (S n) (S (dim b))) with (S (dim b)) by lia. now apply IHb.
    + replace (Nat.min (S n) (S (dim b))) with (Nat.min n (S (dim b))) in * by lia. replace (Nat.min (S n) (S (dim a))) with (S (dim a)) in * by lia.
      replace (Nat.min n (S (dim a))) with (dim a) in * by lia.
      assert (mid : typed (S n) (WComp (WBar (reify (dim a) a)) (reify (Nat.min n (S (dim b))) b))).
      { destruct (barred a sa ta) as [sa' _]. split; [|cbn; now rewrite !erase_reify].
        apply (sorted_comp _ _ _ (dim a) (dim b)); [unfold wdim; cbn [erase]; now rewrite erase_reify..|lia| |].
        - replace (Nat.min (S n) (S (dim a))) with (S (dim a)) by lia. exact sa'.
        - replace (Nat.min (S n) (S (dim b))) with (Nat.min n (S (dim b))) by lia. now apply reify_sorted. }
      apply w_trans with (WComp (WBar (reify (dim a) a)) (reify (Nat.min n (S (dim b))) b)).
      * apply w_law; [exact left|exact mid|]. apply l_bar_right. now rewrite !wdim_reify.
      * apply w_comp; [exact mid|exact right|..].
        -- unfold wdim. cbn [erase]. rewrite erase_reify. replace (Nat.min (S n) (S (dim a))) with (S (dim a)) by lia. now apply IHa.
        -- rewrite wdim_reify. replace (Nat.min (S n) (S (dim b))) with (Nat.min n (S (dim b))) by lia. apply w_refl. now apply reify_typed.
Qed.
Theorem reify_equal m e : typed m e -> equal m e (reify m (erase e)).
Proof.
  revert m. induction e as [x|e IH|e IH|a IHa b IHb|e IH]; intros m [s t]; pose proof (reify_typed _ _ (sorted_sortable _ _ s) t) as right.
  - cbn [sorted erase reify] in *. subst m. rewrite Nat.eqb_refl. apply w_refl. now split.
  - destruct s as [-> s]. cbn [erase reify]. fold (wdim e). rewrite Nat.eqb_refl. apply w_one. apply IH. now split.
  - cbn [sorted] in s. pose proof (sortable_bounds _ _ (sorted_sortable _ _ s)). cbn [erase reify].
    destruct (Nat.eqb_spec m (S (S (dim (erase e))))); [lia|]. apply w_refl_. apply IH. now split.
  - pose proof s as (le & sa & sb). pose proof t as (ta & tb & _). cbn [erase reify] in *. apply w_comp; [now split|exact right|apply IHa; now split|apply IHb; now split].
  - destruct s as [-> s]. cbn [erase] in *. apply w_trans with (WBar (reify (wdim e) (erase e))); [apply w_bar, IH; now split|].
    apply bar_reify; [now apply sorted_sortable|exact t].
Qed.

(* ** An equality of erased words is one at each sort *)
Lemma aface_sortable l x : 1 <= adim x -> sortable (Nat.min (asort x) (adim x)) (eface l x).
Proof. intros pos. now apply sorted_sortable, aface_sorted. Qed.
Local Abbreviation face := (NormalForm.face adim eface).
Local Abbreviation faces := (NormalForm.faces adim eface).
Lemma face_sortable l e : NormalFormSound.typed adim eface e -> 1 <= dim e -> forall m, sortable m e -> sortable (Nat.min m (dim e)) (face l e).
Proof.
  induction e as [x|e _|a IHa b IHb]; intros t pos m; cbn [sortable edim NormalForm.face] in *.
  - pose proof (asort_bounds x). intros [->|[e ->]]; [now apply aface_sortable|].
    pose proof (aface_sortable l x pos) as here. replace (Nat.min (S (adim x)) (adim x)) with (Nat.min (asort x) (adim x)) by lia. exact here.
  - intros [[-> h]|[le h]]; [now replace (Nat.min _ _) with (S (dim e)) by lia|now replace (Nat.min _ _) with m by lia].
  - destruct t as (ta & tb & pa & pb & _). intros (le & ha & hb).
    assert (da : forall l, dim (face l a) = pred (dim a)) by (intros l'; now apply (face_dim adim eface eface_dim)).
    assert (db : forall l, dim (face l b) = pred (dim b)) by (intros l'; now apply (face_dim adim eface eface_dim)).
    destruct (Nat.eqb_spec (dim a) (dim b)) as [eq|ne]; [|destruct (Nat.ltb_spec (dim a) (dim b)) as [lt|ge]].
    + destruct l; [specialize (IHb tb pb _ hb)|specialize (IHa ta pa _ ha)]; fits.
    + cbn [sortable]. rewrite db. repeat split; [lia|fits|]. specialize (IHb tb pb _ hb). fits.
    + cbn [sortable]. rewrite da. repeat split; [lia| |fits]. specialize (IHa ta pa _ ha). fits.
Qed.
Lemma faces_sortable l n e : NormalFormSound.typed adim eface e -> n <= dim e -> forall m, sortable m e -> sortable (Nat.min m (S (dim e - n))) (faces l n e).
Proof.
  revert e. induction n as [|n IH]; intros e t le m s; cbn [NormalForm.faces].
  - pose proof (sortable_bounds _ _ s). fits.
  - assert (d : dim (face l e) = pred (dim e)) by (now apply (face_dim adim eface eface_dim)).
    assert (t' : NormalFormSound.typed adim eface (face l e)) by (apply (faces_of_typed adim eface eface_dim eface_typed eface_globular); auto; lia).
    pose proof (IH _ t' ltac:(lia) _ (face_sortable l e t ltac:(lia) m s)) as h. rewrite d in h. fits.
Qed.

Lemma unit_dim l n c : NormalFormSound.typed adim eface c -> S n <= dim c -> (forall i, i <= n -> NormalForm.fits adim eface (faces l i c)) -> dim (faces l (S n) c) = dim c - S n.
Proof. intros t le ok. apply (edim_faces adim eface eface_dim). intros i lt. apply ok. lia. Qed.
Local Ltac sort_cases := repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end.
Lemma sortable_law a b : NormalFormSound.typed adim eface a -> NormalFormSound.typed adim eface b -> NormalForm.law adim eface a b -> forall m, sortable m a <-> sortable m b.
Proof.
  intros ta tb l. destruct l as [a b c (k & dims)|n c le ok|n c le ok|c d le|c d le|f a b df da db|f a b df da db]; intros m; cbn [sortable edim] in *.
  - unfold along in dims. split; intros h; decompose [and] h; repeat split; try lia; fits.
  - pose proof (unit_dim false n c tb le ok) as df. split.
    + intros (h & _ & s). pose proof (sortable_bounds _ _ s). fits.
    + intros s. pose proof (sortable_bounds _ _ s) as bounds. pose proof (faces_sortable false (S n) c tb le m s) as h.
      repeat split; [lia| |fits]. destruct (Nat.le_gt_cases (S (S (dim (faces false (S n) c)))) m); [left|right]; (split; [lia|fits]).
  - pose proof (unit_dim true n c tb le ok) as df. split.
    + intros (h & s & _). pose proof (sortable_bounds _ _ s). fits.
    + intros s. pose proof (sortable_bounds _ _ s) as bounds. pose proof (faces_sortable true (S n) c tb le m s) as h.
      repeat split; [lia|fits|]. destruct (Nat.le_gt_cases (S (S (dim (faces true (S n) c)))) m); [left|right]; (split; [lia|fits]).
  - split.
    + intros (h & [[e s]|[e s]] & sd); [left|right]; repeat split; try lia; fits.
    + intros [[-> (h & sc & sd)]|[h (h' & sc & sd)]]; repeat split; try lia; try fits; [left|right]; (split; [lia|fits]).
  - split.
    + intros (h & sd & [[e s]|[e s]]); [left|right]; repeat split; try lia; fits.
    + intros [[-> (h & sc & sd)]|[h (h' & sc & sd)]]; repeat split; try lia; try fits; [left|right]; (split; [lia|fits]).
  - split; intros h; decompose [and] h; repeat split; try lia; fits.
  - split; intros h; decompose [and] h; repeat split; try lia; fits.
Qed.
Local Ltac sorts := repeat match goal with
  | |- context [Nat.min (Nat.min ?m (S (Nat.max ?p ?q))) (S ?p)] => replace (Nat.min (Nat.min m (S (Nat.max p q))) (S p)) with (Nat.min m (S p)) by lia
  | |- context [Nat.min (Nat.min ?m (S (Nat.max ?p ?q))) (S ?q)] => replace (Nat.min (Nat.min m (S (Nat.max p q))) (S q)) with (Nat.min m (S q)) by lia end.
Lemma reify_law a b : NormalFormSound.typed adim eface a -> NormalFormSound.typed adim eface b -> NormalForm.law adim eface a b -> forall m, sortable m a -> law (reify m a) (reify m b).
Proof.
  intros ta tb l. destruct l as [a b c dims|n c le ok|n c le ok|c d le|c d le|f a b df da db|f a b df da db]; intros m s; cbn [reify edim].
  - sorts. apply l_assoc. now rewrite !erase_reify.
  - pose proof (unit_dim false n c tb le ok) as df. pose proof (proj1 (sortable_law _ _ ta tb (NormalForm.unit_left _ _ n c le ok) m) s) as sc. apply sortable_bounds in sc.
    replace (Nat.min m (S (dim c))) with m by lia.
    destruct (Nat.eqb _ _); [apply (l_unit_left true)|apply (l_unit_left false)]; rewrite !wdim_reify; lia.
  - pose proof (unit_dim true n c tb le ok) as df. pose proof (proj1 (sortable_law _ _ ta tb (NormalForm.unit_right _ _ n c le ok) m) s) as sc. apply sortable_bounds in sc.
    replace (Nat.min m (S (dim c))) with m by lia.
    destruct (Nat.eqb _ _); [apply (l_unit_right true)|apply (l_unit_right false)]; rewrite !wdim_reify; lia.
  - apply sortable_bounds in s. cbn [edim] in s.
    destruct (Nat.eqb_spec (Nat.min m (S (S (dim c)))) (S (S (dim c)))) as [e|e], (Nat.eqb_spec m (S (S (Nat.max (dim c) (dim d))))) as [e'|e']; try lia.
    + replace (Nat.min (S (Nat.max (dim c) (dim d))) (S (dim c))) with (S (dim c)) by lia.
      replace (Nat.min (S (Nat.max (dim c) (dim d))) (S (dim d))) with (Nat.min m (S (dim d))) by lia. apply (l_whisker_right true). now rewrite !wdim_reify.
    + replace (Nat.min m (S (S (dim c)))) with (Nat.min m (S (dim c))) by lia. apply (l_whisker_right false). now rewrite !wdim_reify.
  - apply sortable_bounds in s. cbn [edim] in s.
    destruct (Nat.eqb_spec (Nat.min m (S (S (dim d)))) (S (S (dim d)))) as [e|e], (Nat.eqb_spec m (S (S (Nat.max (dim c) (dim d))))) as [e'|e']; try lia.
    + replace (Nat.min (S (Nat.max (dim c) (dim d))) (S (dim d))) with (S (dim d)) by lia.
      replace (Nat.min (S (Nat.max (dim c) (dim d))) (S (dim c))) with (Nat.min m (S (dim c))) by lia. apply (l_whisker_left true). now rewrite !wdim_reify.
    + replace (Nat.min m (S (S (dim d)))) with (Nat.min m (S (dim d))) by lia. apply (l_whisker_left false). now rewrite !wdim_reify.
  - sorts. apply l_distribute_left; now rewrite wdim_reify.
  - sorts. apply l_distribute_right; now rewrite wdim_reify.
Qed.
Lemma equal_dims a b : NormalFormSound.equal adim eface a b -> dim a = dim b.
Proof.
  intros e. destruct (equal_typed adim eface a b e) as [ta tb]. apply (equal_iff_nf adim eface eface_dim eface_typed eface_globular a b ta tb) in e.
  rewrite <- (nf_dim adim eface a ta), <- (nf_dim adim eface b tb). now rewrite e.
Qed.
Theorem reify_lift a b : NormalFormSound.equal adim eface a b -> forall m, (sortable m a <-> sortable m b) /\ (sortable m a -> equal m (reify m a) (reify m b)).
Proof.
  intros e. induction e as [a t|a b e IH|a b c e IH e' IH'|a b ta tb l|a b e IH|a b a' b' t t' e IH e' IH']; intros m.
  - split; [reflexivity|]. intros s. apply w_refl. now apply reify_typed.
  - destruct (IH m) as [i h]. split; [now symmetry|]. intros s. apply w_sym. now apply h, i.
  - destruct (IH m) as [i h], (IH' m) as [i' h']. split; [now transitivity (sortable m b)|]. intros s. apply w_trans with (reify m b); auto. now apply h', i.
  - pose proof (sortable_law a b ta tb l m) as i. split; [exact i|]. intros s.
    apply w_law; [now apply reify_typed|apply reify_typed; [now apply i|exact tb]|now apply reify_law].
  - pose proof (equal_dims a b e) as d. split.
    + cbn [sortable]. rewrite d. destruct (IH m) as [i _], (IH (S (dim b))) as [i' _]. tauto.
    + cbn [sortable reify]. rewrite <- d. intros s. destruct (Nat.eqb_spec m (S (S (dim a)))) as [->|ne].
      * destruct (IH (S (dim a))) as [_ h]. pose proof (w_one (reify (S (dim a)) a) (reify (S (dim a)) b)) as w. rewrite wdim_reify in w. apply w, h. destruct s as [[_ s]|[le _]]; [exact s|lia].
      * destruct (IH m) as [_ h]. apply w_refl_, h. destruct s as [[eq _]|[_ s]]; [lia|exact s].
  - pose proof (equal_dims a a' e) as d. pose proof (equal_dims b b' e') as d'.
    destruct (IH (Nat.min m (S (dim a)))) as [i h], (IH' (Nat.min m (S (dim b)))) as [i' h'].
    assert (all : sortable m (Comp a b) <-> sortable m (Comp a' b')) by (cbn [sortable]; rewrite <- d, <- d'; tauto).
    split; [exact all|]. intros s. pose proof (reify_typed _ _ s t) as w. pose proof (reify_typed _ _ (proj1 all s) t') as w'.
    destruct s as (_ & sa & sb). cbn [reify] in *. rewrite <- d, <- d' in *. apply w_comp; [exact w|exact w'|..]; rewrite wdim_reify.
    + replace (Nat.min m (S (dim a))) with (Nat.min m (S (dim a))) in * by lia. now apply h.
    + now apply h'.
Qed.

(* ** The theorem *)
Lemma faces_ok l n x : NormalFormSound.typed adim eface x -> n <= dim x -> NormalFormSound.typed adim eface (faces l n x).
Proof.
  revert x. induction n as [|n IH]; intros x tx small; [exact tx|]. cbn [NormalForm.faces]. apply IH.
  - apply (faces_of_typed adim eface eface_dim eface_typed eface_globular); [exact tx|lia].
  - rewrite (face_dim adim eface eface_dim) by exact tx. lia.
Qed.
Lemma law_nf a b : law a b -> NormalFormSound.typed adim eface (erase a) -> NormalFormSound.typed adim eface (erase b) -> nf (erase a) = nf (erase b).
Proof.
  intros l ta tb.
  assert (old : NormalForm.law adim eface (erase a) (erase b) -> nf (erase a) = nf (erase b))
    by (intros h; apply (nf_law adim eface eface_dim); auto; now apply (typed_fits adim eface)).
  destruct l as [a b c dims|u e c le|u e c le|u c d le|u c d le|f a b df da db|f a b df da db|e|a b eq|a b lt|a b lt]; try reflexivity.
  - apply old. now apply NormalForm.assoc.
  - destruct ta as (te & tc & _). replace (nf (erase (WComp (unit_ u e) c))) with (cmp (Unit (nf (erase e))) (nf (erase c))) by (now destruct u).
    apply cmp_left_small. cbn [vdim]. replace (NormalFormSound.typed adim eface (erase (unit_ u e))) with (NormalFormSound.typed adim eface (erase e)) in te by (now destruct u).
    rewrite !(nf_dim adim eface) by assumption. exact le.
  - destruct ta as (tc & te & _ & _ & meet). replace (nf (erase (WComp c (unit_ u e)))) with (cmp (nf (erase c)) (Unit (nf (erase e)))) by (now destruct u).
    replace (NormalFormSound.typed adim eface (erase (unit_ u e))) with (NormalFormSound.typed adim eface (erase e)) in te by (now destruct u).
    replace (nf (faces false _ (erase (unit_ u e)))) with (nf (erase e)) in meet
      by (replace (erase (unit_ u e)) with (One (erase e)) by (now destruct u); cbn [edim]; unfold wdim in le; now replace (S (dim (erase e)) - dim (erase c)) with 0 by lia).
    replace (dim (erase (unit_ u e))) with (S (wdim e)) in meet by (now destruct u). rewrite <- meet. unfold wdim in *.
    apply (cmp_target adim eface eface_dim); [lia|intros i small|]; apply (typed_fits adim eface), faces_ok; auto; lia.
  - replace (erase (WComp (unit_ u c) d)) with (Comp (One (erase c)) (erase d)) in * by (now destruct u).
    replace (erase (unit_ u (WComp c d))) with (One (Comp (erase c) (erase d))) in * by (now destruct u). apply old. now apply NormalForm.whisker_right.
  - replace (erase (WComp c (unit_ u d))) with (Comp (erase c) (One (erase d))) in * by (now destruct u).
    replace (erase (unit_ u (WComp c d))) with (One (Comp (erase c) (erase d))) in * by (now destruct u). apply old. now apply NormalForm.whisker_left.
  - apply old. now apply NormalForm.distribute_left.
  - apply old. now apply NormalForm.distribute_right.
Qed.
Lemma equal_nf m a b : equal m a b -> typed m a /\ typed m b /\ nf (erase a) = nf (erase b).
Proof.
  induction 1 as [m a t|m a b _ (ta & tb & e)|m a b c _ (ta & tb & e) _ (_ & tc & e')|m a b ta tb l|a b _ (ta & tb & e)|m a b _ (ta & tb & e)|a b _ (ta & tb & e)|m a b a' b' t t' _ (_ & _ & e) _ (_ & _ & e')].
  - auto.
  - auto.
  - repeat split; try apply ta; try apply tc. congruence.
  - split; [exact ta|]. split; [exact tb|]. apply law_nf; [exact l|apply ta|apply tb].
  - assert (d : wdim a = wdim b) by (unfold wdim; rewrite <- !(nf_dim adim eface) by (apply ta || apply tb); now rewrite e).
    destruct ta as [sa ta], tb as [sb tb]. repeat split; auto; cbn [sorted erase NormalForm.nf]; rewrite <- ?d; first [reflexivity|assumption|now rewrite e].
  - destruct ta as [sa ta], tb as [sb tb]. repeat split; auto. cbn [erase NormalForm.nf]. now rewrite e.
  - assert (d : wdim a = wdim b) by (unfold wdim; rewrite <- !(nf_dim adim eface) by (apply ta || apply tb); now rewrite e).
    destruct ta as [sa ta], tb as [sb tb]. repeat split; auto; cbn [sorted erase NormalForm.nf]; rewrite <- ?d; first [reflexivity|assumption|now rewrite e].
  - split; [exact t|]. split; [exact t'|]. cbn [erase NormalForm.nf]. now rewrite e, e'.
Qed.
Theorem equal_iff m a b : typed m a -> typed m b -> equal m a b <-> nf (erase a) = nf (erase b).
Proof.
  intros ta tb. split; [apply equal_nf|]. intros same.
  pose proof (equal_of_nf adim eface eface_dim eface_typed eface_globular _ _ (proj2 ta) (proj2 tb) same) as e.
  apply w_trans with (reify m (erase a)); [now apply reify_equal|].
  apply w_trans with (reify m (erase b)); [|now apply w_sym, reify_equal].
  apply (reify_lift _ _ e). now apply sorted_sortable, ta.
Qed.
(* The faces that a composite is glued along, read at the sort they share, are equal *)
Corollary composites_meet m a b : typed m (WComp a b) -> let n := Nat.min m (Nat.min (wdim a) (wdim b)) in
  equal n (reify n (faces true (S (wdim a - wdim b)) (erase a))) (reify n (faces false (S (wdim b - wdim a)) (erase b))).
Proof.
  intros [(le & sa & sb) (ta & tb & pa & pb & meet)] n. unfold wdim in *.
  assert (at_ : forall l i e k, sorted k e -> NormalFormSound.typed adim eface (erase e) -> i <= dim (erase e) -> n = Nat.min k (S (dim (erase e) - i)) ->
    typed n (reify n (faces l i (erase e)))).
  { intros l i e k s t small ->. apply reify_typed; [|now apply faces_ok]. apply faces_sortable; auto. now apply sorted_sortable. }
  pose proof (sortable_bounds _ _ (sorted_sortable _ _ sa)). pose proof (sortable_bounds _ _ (sorted_sortable _ _ sb)).
  apply equal_iff; [apply (at_ _ _ _ _ sa ta)|apply (at_ _ _ _ _ sb tb)|now rewrite !erase_reify]; unfold n, wdim; lia.
Qed.
(* "Two cells with one arrow": cells of type ≡ are equal exactly when their arrows are *)
Corollary equal_iff_bar a b : wdim a = wdim b -> typed (wdim a) a -> typed (wdim b) b -> equal (wdim a) a b <-> equal (S (wdim a)) (WBar a) (WBar b).
Proof.
  intros d ta tb.
  assert (bar : forall e, typed (wdim e) e -> typed (S (wdim e)) (WBar e)) by (intros e [se te]; now repeat split).
  rewrite (equal_iff (wdim a) a b ta) by now rewrite d. rewrite (equal_iff (S (wdim a)) (WBar a) (WBar b)) by (try (rewrite d; now apply bar); now apply bar). reflexivity.
Qed.
End TwoSorts.
