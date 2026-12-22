(** * The unifier step of the collapse lemma

    This file proves Proposition U1 of
    [notes/reviews/collapse-lemma-check-2026-12-22.md] §3.2, for first-order
    terms over an arbitrary signature.

    A signature gives, for each head [h] and each argument position [i],
    a Boolean [nfk h i]. It says whether argument [i] contributes to the
    normal form. The normal form [nf t] is the list of variables reached
    from the root through nf-positions only, read from left to right.

    Two instances matter for the collapse lemma.
    - Dimension 1. Composites [comp(o1,o2,o3,a,b)] have nf-positions 3 and 4,
      identities have none, so [nf] is the list of 1-cell letters.
    - The top dimension n of any word. Composites at the top cut have both
      cell arguments as nf-positions, whiskers have only their n-cell
      argument, and identities have none. Then [nf] is the list of
      top-dimensional generators of the strict normal form.

    The main theorem, [U1], says the following. Suppose [w] and [w'] have
    the same duplicate-free normal form. Suppose [pi] is any unifier of [w]
    and [w']. Suppose that at an nf-position [p], [w] has a variable [x]
    and [w'] has a term [t <> V x]. Then [pi x] has an empty normal form,
    and so does [pi g] for every [g] in [nf t]. In words: every variable
    met at a disagreement goes to a unit word, and so does every variable
    of the term facing it.

    Nothing is assumed beyond Rocq's standard library. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Signature.

Variable H : Type.
Variable nfk : H -> nat -> bool.

Inductive tm : Type :=
| V : nat -> tm
| N : H -> list tm -> tm.

(** A nested induction principle. *)
Section TmInd.
  Variable P : tm -> Prop.
  Hypothesis HV : forall x, P (V x).
  Hypothesis HN : forall h ts, Forall P ts -> P (N h ts).
  Fixpoint tm_ind' (t : tm) : P t :=
    match t with
    | V x => HV x
    | N h ts =>
        HN h ts
          ((fix go (l : list tm) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | u :: r => Forall_cons u (tm_ind' u) (go r)
              end) ts)
    end.
End TmInd.

Fixpoint subst (s : nat -> tm) (t : tm) : tm :=
  match t with
  | V x => s x
  | N h ts => N h (map (subst s) ts)
  end.

(** The contribution of the arguments from position [i] onwards. *)
Fixpoint nf (t : tm) : list nat :=
  match t with
  | V x => [x]
  | N h ts =>
      (fix go (i : nat) (l : list tm) : list nat :=
         match l with
         | [] => []
         | u :: r => (if nfk h i then nf u else []) ++ go (S i) r
         end) 0 ts
  end.

Fixpoint args_nf (h : H) (i : nat) (l : list tm) : list nat :=
  match l with
  | [] => []
  | u :: r => (if nfk h i then nf u else []) ++ args_nf h (S i) r
  end.

Lemma nf_N : forall h ts, nf (N h ts) = args_nf h 0 ts.
Proof.
  intros h ts. simpl. generalize 0.
  induction ts as [|u r IH]; intro i; simpl; [reflexivity|].
  f_equal. apply IH.
Qed.

Fixpoint size (t : tm) : nat :=
  match t with
  | V _ => 1
  | N _ ts => S (list_sum (map size ts))
  end.

(** ** (L0): the normal form commutes with substitution *)

Lemma nf_subst : forall s t,
  nf (subst s t) = flat_map (fun x => nf (s x)) (nf t).
Proof.
  intros s t. induction t as [x | h ts IH] using tm_ind'.
  - simpl. rewrite app_nil_r. reflexivity.
  - simpl subst. rewrite !nf_N. generalize 0.
    induction IH as [|u r Hu Hr IHr]; intro i; simpl; [reflexivity|].
    rewrite flat_map_app. f_equal.
    + destruct (nfk h i); [exact Hu | reflexivity].
    + apply IHr.
Qed.

(** ** Positions and the decomposition at an nf-position *)

(** [dec t p] follows the path [p], which must go through nf-positions
    only. It returns the normal forms strictly left of [p], the subterm at
    [p], and the normal forms strictly right of [p]. *)

Fixpoint pre (h : H) (i : nat) (l : list tm) (k : nat) : list nat :=
  match k, l with
  | 0, _ => []
  | S k', u :: r => (if nfk h i then nf u else []) ++ pre h (S i) r k'
  | S _, [] => []
  end.

Fixpoint post (h : H) (i : nat) (l : list tm) (k : nat) : list nat :=
  match k, l with
  | 0, [] => []
  | 0, _ :: r => args_nf h (S i) r
  | S k', _ :: r => post h (S i) r k'
  | S _, [] => []
  end.

Fixpoint dec (t : tm) (p : list nat) : option (list nat * tm * list nat) :=
  match p with
  | [] => Some ([], t, [])
  | k :: p' =>
      match t with
      | V _ => None
      | N h ts =>
          if nfk h k then
            match nth_error ts k with
            | None => None
            | Some u =>
                match dec u p' with
                | None => None
                | Some (L, v, R) => Some (pre h 0 ts k ++ L, v, R ++ post h 0 ts k)
                end
            end
          else None
      end
  end.

Fixpoint subterm (t : tm) (p : list nat) : option tm :=
  match p with
  | [] => Some t
  | k :: p' =>
      match t with
      | V _ => None
      | N _ ts => match nth_error ts k with None => None | Some u => subterm u p' end
      end
  end.

Lemma args_split : forall h l i k u,
  nth_error l k = Some u ->
  args_nf h i l = pre h i l k ++ (if nfk h (i + k) then nf u else []) ++ post h i l k.
Proof.
  intros h l. induction l as [|a r IH]; intros i k u Hk.
  - destruct k; discriminate.
  - destruct k as [|k]; simpl in Hk.
    + inversion Hk; subst. simpl. rewrite Nat.add_0_r. reflexivity.
    + simpl. rewrite <- app_assoc. f_equal.
      rewrite (IH (S i) k u Hk). f_equal. f_equal.
      rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma dec_nf : forall p t L u R,
  dec t p = Some (L, u, R) -> nf t = L ++ nf u ++ R.
Proof.
  induction p as [|k p IH]; intros t L u R Hd.
  - simpl in Hd. inversion Hd; subst. simpl. rewrite app_nil_r. reflexivity.
  - simpl in Hd. destruct t as [x | h ts]; [discriminate|].
    destruct (nfk h k) eqn:Ek; [|discriminate].
    destruct (nth_error ts k) as [c|] eqn:Ec; [|discriminate].
    destruct (dec c p) as [[[L0 v] R0]|] eqn:Ed; [|discriminate].
    inversion Hd; subst.
    rewrite nf_N. rewrite (args_split h ts 0 k c Ec). simpl. rewrite Ek.
    rewrite (IH c L0 u R0 Ed).
    rewrite !app_assoc. reflexivity.
Qed.

Lemma pre_subst : forall s h l i k,
  pre h i (map (subst s) l) k = flat_map (fun x => nf (s x)) (pre h i l k).
Proof.
  intros s h l. induction l as [|a r IH]; intros i k; destruct k; simpl; try reflexivity.
  rewrite flat_map_app. f_equal.
  - destruct (nfk h i); [apply nf_subst | reflexivity].
  - apply IH.
Qed.

Lemma args_subst : forall s h l i,
  args_nf h i (map (subst s) l) = flat_map (fun x => nf (s x)) (args_nf h i l).
Proof.
  intros s h l. induction l as [|a r IH]; intro i; simpl; [reflexivity|].
  rewrite flat_map_app. f_equal.
  - destruct (nfk h i); [apply nf_subst | reflexivity].
  - apply IH.
Qed.

Lemma post_subst : forall s h l i k,
  post h i (map (subst s) l) k = flat_map (fun x => nf (s x)) (post h i l k).
Proof.
  intros s h l. induction l as [|a r IH]; intros i k; destruct k; simpl; try reflexivity.
  - apply args_subst.
  - apply IH.
Qed.

Lemma dec_subst : forall s p t L u R,
  dec t p = Some (L, u, R) ->
  dec (subst s t) p =
    Some (flat_map (fun x => nf (s x)) L, subst s u, flat_map (fun x => nf (s x)) R).
Proof.
  intros s. induction p as [|k p IH]; intros t L u R Hd.
  - simpl in Hd. inversion Hd; subst. reflexivity.
  - simpl in Hd. destruct t as [x | h ts]; [discriminate|].
    destruct (nfk h k) eqn:Ek; [|discriminate].
    destruct (nth_error ts k) as [c|] eqn:Ec; [|discriminate].
    destruct (dec c p) as [[[L0 v] R0]|] eqn:Ed; [|discriminate].
    inversion Hd; subst.
    simpl. rewrite Ek. rewrite nth_error_map, Ec. simpl.
    rewrite (IH c L0 u R0 Ed).
    rewrite pre_subst, post_subst, !flat_map_app. reflexivity.
Qed.

(** If [w] has an nf-path to [p], [w'] has a subterm at [p], and [w], [w']
    are unified by [s], then [p] is an nf-path of [w'] too. *)
Lemma dec_other : forall s p w w' L u t,
  dec w p = Some (L, u, nil) \/ (exists R, dec w p = Some (L, u, R)) ->
  subst s w = subst s w' ->
  subterm w' p = Some t ->
  exists L' R', dec w' p = Some (L', t, R').
Proof.
  intros s p. induction p as [|k p IH]; intros w w' L u t Hd Hs Ht.
  - simpl in Ht. inversion Ht; subst. simpl. eauto.
  - assert (Hd' : exists L0 R0, dec w (k :: p) = Some (L0, u, R0)).
    { destruct Hd as [Hd | [R Hd]]; eauto. }
    clear Hd. destruct Hd' as [L0 [R0 Hd]].
    simpl in Hd. destruct w as [x | h ts]; [discriminate|].
    destruct (nfk h k) eqn:Ek; [|discriminate].
    destruct (nth_error ts k) as [c|] eqn:Ec; [|discriminate].
    destruct (dec c p) as [[[L1 v] R1]|] eqn:Ed; [|discriminate].
    inversion Hd; subst.
    simpl in Ht. destruct w' as [y | h' ts']; [discriminate|].
    destruct (nth_error ts' k) as [c'|] eqn:Ec'; [|discriminate].
    simpl in Hs. inversion Hs as [[Hh Hts]]. subst h'.
    assert (Hcc : subst s c = subst s c').
    { assert (E1 : nth_error (map (subst s) ts) k = Some (subst s c))
        by (rewrite nth_error_map, Ec; reflexivity).
      assert (E2 : nth_error (map (subst s) ts') k = Some (subst s c'))
        by (rewrite nth_error_map, Ec'; reflexivity).
      rewrite Hts in E1. rewrite E1 in E2. inversion E2. reflexivity. }
    destruct (IH c c' L1 u t (or_intror (ex_intro _ R1 Ed)) Hcc Ht) as [L' [R' Hd']].
    simpl. rewrite Ek, Ec', Hd'. eauto.
Qed.

Lemma subterm_dec : forall p t L u R, dec t p = Some (L, u, R) -> subterm t p = Some u.
Proof.
  induction p as [|k p IH]; intros t L u R Hd.
  - simpl in Hd. inversion Hd. reflexivity.
  - simpl in Hd. destruct t as [x | h ts]; [discriminate|].
    destruct (nfk h k); [|discriminate].
    destruct (nth_error ts k) as [c|] eqn:Ec; [|discriminate].
    destruct (dec c p) as [[[L1 v] R1]|] eqn:Ed; [|discriminate].
    inversion Hd; subst. simpl. rewrite Ec. eapply IH. exact Ed.
Qed.

Lemma subterm_subst : forall s p t u,
  subterm t p = Some u -> subterm (subst s t) p = Some (subst s u).
Proof.
  intros s. induction p as [|k p IH]; intros t u Ht.
  - simpl in Ht. inversion Ht. reflexivity.
  - simpl in Ht. destruct t as [x | h ts]; [discriminate|].
    destruct (nth_error ts k) as [c|] eqn:Ec; [|discriminate].
    simpl. rewrite nth_error_map, Ec. simpl. apply IH. exact Ht.
Qed.

(** ** The occurs check, by size *)

Lemma size_subst_ge : forall s t x,
  In x (nf t) -> size (s x) <= size (subst s t).
Proof.
  intros s t. induction t as [y | h ts IH] using tm_ind'; intros x Hx.
  - simpl in Hx. destruct Hx as [<- | []]. simpl. lia.
  - rewrite nf_N in Hx. simpl.
    assert (Hgen : forall i, In x (args_nf h i ts) ->
              size (s x) <= list_sum (map size (map (subst s) ts))).
    { clear Hx. induction IH as [|u r Hu Hr IHr]; intros i Hi; simpl in Hi; [contradiction|].
      simpl. apply in_app_or in Hi. destruct Hi as [Hi | Hi].
      - destruct (nfk h i); [|contradiction]. specialize (Hu x Hi). lia.
      - specialize (IHr (S i) Hi). lia. }
    specialize (Hgen 0 Hx). lia.
Qed.

Lemma occurs_check : forall s t x,
  In x (nf t) -> t <> V x -> s x <> subst s t.
Proof.
  intros s t x Hx Hne Heq.
  destruct t as [y | h ts].
  - simpl in Hx. destruct Hx as [<- | []]. apply Hne. reflexivity.
  - rewrite nf_N in Hx.
    assert (Hlt : size (s x) < size (subst s (N h ts))).
    { simpl.
      assert (Hgen : forall i, In x (args_nf h i ts) ->
                size (s x) <= list_sum (map size (map (subst s) ts))).
      { clear Hx Heq Hne. induction ts as [|u r IHr]; intros i Hi; simpl in Hi; [contradiction|].
        simpl. apply in_app_or in Hi. destruct Hi as [Hi | Hi].
        - destruct (nfk h i); [|contradiction].
          pose proof (size_subst_ge s u x Hi). lia.
        - specialize (IHr (S i) Hi). lia. }
      specialize (Hgen 0 Hx). lia. }
    rewrite Heq in Hlt. lia.
Qed.

(** ** The list lemma *)

Definition sumw (l : nat -> nat) (xs : list nat) : nat := list_sum (map l xs).

Lemma sumw_app : forall l a b, sumw l (a ++ b) = sumw l a + sumw l b.
Proof. intros. unfold sumw. rewrite map_app, list_sum_app. reflexivity. Qed.

Lemma sumw_in : forall l xs g, In g xs -> l g <= sumw l xs.
Proof.
  intros l xs g. induction xs as [|a r IH]; intro Hg; simpl in Hg; [contradiction|].
  unfold sumw in *. simpl. destruct Hg as [<- | Hg]; [lia|]. specialize (IH Hg). lia.
Qed.

Lemma length_flat_map : forall (f : nat -> list nat) xs,
  length (flat_map f xs) = sumw (fun x => length (f x)) xs.
Proof.
  intros f xs. induction xs as [|a r IH]; [reflexivity|].
  simpl. rewrite length_app, IH. reflexivity.
Qed.

Lemma nodup_split_unique : forall (x : nat) l1 r1 l2 r2,
  NoDup (l1 ++ x :: r1) -> l1 ++ x :: r1 = l2 ++ x :: r2 -> l1 = l2 /\ r1 = r2.
Proof.
  intros x l1. induction l1 as [|a l1 IH]; intros r1 l2 r2 Hnd Heq.
  - destruct l2 as [|b l2].
    + simpl in Heq. inversion Heq. auto.
    + simpl in Heq. injection Heq as Hb Hr. subst b.
      exfalso. simpl in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hni _].
      apply Hni. rewrite Hr. apply in_or_app. right. left. reflexivity.
  - destruct l2 as [|b l2].
    + simpl in Heq. injection Heq as Ha Hr. subst a.
      exfalso. simpl in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hni _].
      apply Hni. apply in_or_app. right. left. reflexivity.
    + simpl in Heq. injection Heq as Hab Hr. subst b.
      simpl in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [_ Hnd].
      destruct (IH r1 l2 r2 Hnd Hr) as [-> ->]. auto.
Qed.

Lemma core_list : forall (l : nat -> nat) (x : nat) A B A' T B',
  NoDup (A ++ x :: B) ->
  A ++ x :: B = A' ++ T ++ B' ->
  ~ In x T ->
  sumw l A = sumw l A' ->
  l x = sumw l T ->
  sumw l B = sumw l B' ->
  l x = 0 /\ (forall g, In g T -> l g = 0).
Proof.
  intros l x A B A' T B' Hnd Heq HnT HA Hx HB.
  assert (Hin : In x (A' ++ T ++ B')).
  { rewrite <- Heq. apply in_or_app. right. left. reflexivity. }
  assert (HT0 : sumw l T = 0).
  { apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - apply in_split in Hin. destruct Hin as [C [D ->]].
      rewrite <- app_assoc in Heq. simpl in Heq.
      destruct (nodup_split_unique x A B C (D ++ T ++ B') Hnd Heq) as [-> ->].
      rewrite !sumw_app in HB. lia.
    - apply in_app_or in Hin. destruct Hin as [Hin | Hin]; [contradiction|].
      apply in_split in Hin. destruct Hin as [C [D ->]].
      replace (A' ++ T ++ C ++ x :: D) with ((A' ++ T ++ C) ++ x :: D) in Heq
        by (rewrite !app_assoc; reflexivity).
      destruct (nodup_split_unique x A B (A' ++ T ++ C) D Hnd Heq) as [-> ->].
      rewrite !sumw_app in HA. lia. }
  split; [lia|].
  intros g Hg. pose proof (sumw_in l T g Hg). lia.
Qed.

(** ** Proposition U1 *)

Definition ell (pi : nat -> tm) (x : nat) : nat := length (nf (pi x)).

Theorem U1 : forall (pi : nat -> tm) (w w' t : tm) (p : list nat) (x : nat) (L R : list nat),
  dec w p = Some (L, V x, R) ->
  subterm w' p = Some t ->
  t <> V x ->
  nf w = nf w' ->
  NoDup (nf w) ->
  subst pi w = subst pi w' ->
  ell pi x = 0 /\ (forall g, In g (nf t) -> ell pi g = 0).
Proof.
  intros pi w w' t p x L R Hd Ht Hne Hnf Hnd Hs.
  destruct (dec_other pi p w w' L (V x) t (or_intror (ex_intro _ R Hd)) Hs Ht)
    as [L' [R' Hd']].
  pose proof (dec_nf p w L (V x) R Hd) as E.
  pose proof (dec_nf p w' L' t R' Hd') as E'.
  simpl in E.
  (* the three parts agree after substitution *)
  pose proof (dec_subst pi p w L (V x) R Hd) as S1.
  pose proof (dec_subst pi p w' L' t R' Hd') as S2.
  rewrite Hs in S1. rewrite S1 in S2. inversion S2 as [[HL Hx HR]].
  assert (HA : sumw (ell pi) L = sumw (ell pi) L').
  { unfold ell. rewrite <- !length_flat_map. rewrite HL. reflexivity. }
  assert (HB : sumw (ell pi) R = sumw (ell pi) R').
  { unfold ell. rewrite <- !length_flat_map. rewrite HR. reflexivity. }
  assert (HX : ell pi x = sumw (ell pi) (nf t)).
  { unfold ell. rewrite <- length_flat_map. rewrite <- nf_subst.
    simpl in Hx. rewrite Hx. reflexivity. }
  assert (HnT : ~ In x (nf t)).
  { intro Hin. apply (occurs_check pi t x Hin Hne). simpl in Hx. exact Hx. }
  rewrite E in Hnd.
  apply (core_list (ell pi) x L R L' (nf t) R'); auto.
  rewrite <- E, Hnf, E'. reflexivity.
Qed.

End Signature.

(** ** Instances *)

(** Dimension 1: heads are identities [Id] (one object argument) and
    composites [Comp] (three object arguments, then two 1-cell arguments). *)
Inductive H1 := Id1 | Comp1.
Definition nfk1 (h : H1) (i : nat) : bool :=
  match h, i with
  | Comp1, 3 | Comp1, 4 => true
  | _, _ => false
  end.

Definition U1_dim1 := U1 H1 nfk1.

(** Top dimension of 2-words: identities on 1-words, vertical composites
    (two objects, three 1-cell boundaries, then two 2-cells), left and right
    whiskers (three objects, the 1-cell whisker and two 1-cell boundaries,
    then the 2-cell, in the order of the enumeration script), and 1-dimensional
    heads, which contribute nothing at the top dimension. *)
Inductive H2 := Id0 | C1 | Id2 | C2 | WL | WR.
Definition nfk2 (h : H2) (i : nat) : bool :=
  match h, i with
  | C2, 5 | C2, 6 => true
  | WL, 6 => true
  | WR, 5 => true
  | _, _ => false
  end.

Definition U1_top2 := U1 H2 nfk2.

(** Sanity check of the dimension-1 instance on the example of §3.1:
    (1 ; 1) ; f against f ; (1 ; 1). The unifier f := 1 ; 1 makes the two
    sides equal, and f has an empty normal form, as U1 predicts. *)
Section Example.
  Definition a := V H1 0. Definition b := V H1 1. Definition f := V H1 2.
  Definition id (o : tm H1) := N H1 Id1 [o].
  Definition comp o1 o2 o3 u v := N H1 Comp1 [o1; o2; o3; u; v].
  Definition unit_aa := comp a a a (id a) (id a).
  Definition lhs := comp a a b unit_aa f.
  Definition rhs := comp a b b f (comp b b b (id b) (id b)).
  Example nf_lhs : nf H1 nfk1 lhs = [2]. Proof. reflexivity. Qed.
  Example nf_rhs : nf H1 nfk1 rhs = [2]. Proof. reflexivity. Qed.
  Definition pi (n : nat) : tm H1 :=
    match n with 1 => a | 2 => unit_aa | k => V H1 k end.
  Example unifies : subst H1 pi lhs = subst H1 pi rhs. Proof. reflexivity. Qed.
  Example collapsed : ell H1 nfk1 pi 2 = 0. Proof. reflexivity. Qed.
End Example.

(** Sanity check of the top-dimensional instance on the dimension-2 case of
    §3.1: 1_f ; α against α ; 1_{f2}, for α : f ⇒ f2. The unifier
    α := 1_f, f2 := f makes the sides equal, and α has an empty normal form
    at the top dimension. *)
Section Example2.
  Definition x := V H2 0. Definition y := V H2 1.
  Definition f1 := V H2 2. Definition f2 := V H2 3. Definition al := V H2 4.
  Definition id2 (o1 o2 g : tm H2) := N H2 Id2 [o1; o2; g].
  Definition c2 o1 o2 g1 g2 g3 u v := N H2 C2 [o1; o2; g1; g2; g3; u; v].
  Definition lhs2 := c2 x y f1 f1 f2 (id2 x y f1) al.
  Definition rhs2 := c2 x y f1 f2 f2 al (id2 x y f2).
  Example nf_lhs2 : nf H2 nfk2 lhs2 = [4]. Proof. reflexivity. Qed.
  Example nf_rhs2 : nf H2 nfk2 rhs2 = [4]. Proof. reflexivity. Qed.
  Definition pi2 (n : nat) : tm H2 :=
    match n with 3 => f1 | 4 => id2 x y f1 | k => V H2 k end.
  Example unifies2 : subst H2 pi2 lhs2 = subst H2 pi2 rhs2. Proof. reflexivity. Qed.
  Example collapsed2 : ell H2 nfk2 pi2 4 = 0. Proof. reflexivity. Qed.
  (** U1 applied at the position of α's facing: argument 6 of the root. *)
  Example U1_applies :
    ell H2 nfk2 pi2 4 = 0 /\ (forall g, In g (nf H2 nfk2 (id2 x y f2)) -> ell H2 nfk2 pi2 g = 0).
  Proof.
    apply (U1 H2 nfk2 pi2 lhs2 rhs2 (id2 x y f2) [6] 4 [] []).
    - reflexivity.
    - reflexivity.
    - discriminate.
    - reflexivity.
    - simpl. constructor; [intros []|constructor].
    - reflexivity.
  Qed.
End Example2.
