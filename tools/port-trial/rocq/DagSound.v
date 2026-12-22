(* Soundness of the sharing-aware checker: Dag/{Lemmas,Sound}.agda *)
From Stdlib Require Import Uint63 PArray NArith ZArith List Bool Btauto Lia Arith.
From CaTT Require Import Syntax Typing Check Dag Decode.
Import ListNotations.
Open Scope uint63_scope.
Abbreviation wftm := (wftm none cattSide). Abbreviation wfty := (wfty none cattSide).
Abbreviation wfctx := (wfctx none cattSide). Abbreviation wfsub := (wfsub none cattSide).

Definition idn (i : int) : nat := N.to_nat (nid i).
Lemma eqb_eq x y : (x =? y) = true -> x = y. Proof. apply Uint63.eqb_spec. Qed.
Lemma nid_inj x y : nid x = nid y -> x = y.
Proof. unfold nid. intro e. apply to_Z_inj. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia. Qed.
Lemma ltb_nid x y : (x <? y) = true <-> (nid x < nid y)%N.
Proof. rewrite Uint63.ltb_spec. unfold nid. pose proof (to_Z_bounded x). pose proof (to_Z_bounded y). lia. Qed.
Lemma ltb_idn x y : (x <? y) = true <-> (idn x < idn y)%nat.
Proof. rewrite ltb_nid. unfold idn. lia. Qed.
Lemma nid_succ L y : (nid L < nid y)%N -> nid (L + 1) = N.succ (nid L).
Proof.
  unfold nid. pose proof (to_Z_bounded L). pose proof (to_Z_bounded y). intro.
  rewrite Uint63.add_spec, to_Z_1, Z.mod_small; lia.
Qed.
Lemma ltb_succ L : (L <? L + 1) = true -> nid (L + 1) = N.succ (nid L).
Proof. intro e. apply ltb_nid in e. now apply nid_succ in e. Qed.

Ltac inv H := inversion H; subst; clear H.
Ltac dm := repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
  | H : Some _ = Some _ |- _ => inv H
  | H : (_, _) = (_, _) |- _ => inv H
  | H : (if ?b then _ else _) = Some _ |- _ => destruct b eqn:?; [|discriminate]
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : match ?x with _ => _ end = true |- _ => destruct x eqn:?; try discriminate
  | H : (_ =? _) = true |- _ => apply eqb_eq in H; subst
  | H : _ /\ _ |- _ => destruct H end.

Lemma eqR_eq A : forall B, eqR A B = true -> A = B.
Proof. induction A; intros [|] e; simpl in e; dm; try easy. f_equal; auto. Qed.

(* Memo tables *)
Fixpoint All (P : int -> int -> Prop) t := match t with Lf => True | Nd k v l r => P k v /\ All P l /\ All P r end.
Lemma tget_All P t : forall k p v, All P t -> tget t k p = Some v -> P k v.
Proof. induction t; simpl; intros k0 p v0 h e; [discriminate|]. dm; eauto. Qed.
Lemma tset_All P t : forall k v p, All P t -> P k v -> All P (tset t k v p).
Proof. induction t; simpl; intros; dm; auto. destruct (k0 =? k); [|destruct (is_even p)]; simpl; auto. Qed.
Lemma All_impl (P Q : int -> int -> Prop) t : (forall k v, P k v -> Q k v) -> All P t -> All Q t.
Proof. intro h. induction t; simpl; intuition. Qed.

(* Unfolding does not depend on the fuel *)
Section Unf.
Variables (R : int -> option item) (FU : nat).
Hypothesis hD : forall k it, R k = Some it -> dec k it = true.
Hypothesis hFU : forall k it, R k = Some it -> (idn k < FU)%nat.

Lemma tyof_ext k g g' A : (forall a, (a <? k) = true -> g a = g' a) -> belowR k A = true -> tyof g A = tyof g' A.
Proof. intro h. induction A; simpl; intro e; dm; auto. f_equal; auto. Qed.
Lemma subof_ext k g g' l : (forall a, (a <? k) = true -> g a = g' a) -> forallb (fun a => a <? k) l = true -> subof g l = subof g' l.
Proof. intro h. induction l; simpl; intro e; dm; auto. f_equal; auto. Qed.
Lemma irr : forall f n f', (idn n < f)%nat -> (idn n < f')%nat -> tmU R f n = tmU R f' n /\ ctxU R f n = ctxU R f' n.
Proof.
  induction f as [|f IH]; intros n [|f'] a b; try lia. simpl.
  assert (IHt : forall k, (k <? n) = true -> tmU R f k = tmU R f' k) by (intros k h; apply ltb_idn in h; apply IH; lia).
  assert (IHc : forall k, (k <? n) = true -> ctxU R f k = ctxU R f' k) by (intros k h; apply ltb_idn in h; apply IH; lia).
  destruct (R n) as [[i|h l| |c A|c A]|] eqn:e; auto; apply hD in e; simpl in e; dm; split; auto.
  - destruct (R h) as [[| | | |c A]|] eqn:eh; auto. apply hD in eh. simpl in eh. dm.
    assert (lt : forall k, (k <? h) = true -> (k <? n) = true) by (intros k; rewrite !ltb_idn in *; lia).
    f_equal; eauto using tyof_ext, subof_ext.
  - f_equal; eauto using tyof_ext.
Qed.
Definition Tm := tmU R FU. Definition Cx := ctxU R FU. Definition Ty := tyof Tm. Definition Sb := subof Tm.
Ltac unf e := pose proof (hFU _ _ e); unfold Ty, Sb, Cx, Tm;
  destruct FU as [|f] eqn:EF; [lia|]; cbn [tmU ctxU]; rewrite e.
Lemma Tm_V n i : R n = Some (V i) -> Tm n = var (nid i). Proof. intro e. now unf e. Qed.
Lemma Cx_E n : R n = Some E -> Cx n = emp. Proof. intro e. now unf e. Qed.
Lemma Tm_C n h l c A : R n = Some (C h l) -> R h = Some (H c A) -> Tm n = coh (Cx c) (Ty A) (Sb l).
Proof.
  intros e eh. pose proof (hD _ _ e) as d. pose proof (hD _ _ eh) as d'. simpl in d, d'. dm. unf e. rewrite eh.
  assert (lt : forall k, (k <? n) = true -> tmU R f k = tmU R (S f) k /\ ctxU R f k = ctxU R (S f) k)
    by (intros k; rewrite ltb_idn; intro; apply irr; lia).
  assert (lt' : forall k, (k <? h) = true -> (k <? n) = true) by (intros k; rewrite !ltb_idn in *; lia).
  f_equal; [now apply lt, lt'|eapply tyof_ext|eapply subof_ext]; eauto; intros; now apply lt; auto.
Qed.
Lemma Cx_X n c A : R n = Some (X c A) -> Cx n = ext (Cx c) (Ty A).
Proof.
  intros e. pose proof (hD _ _ e) as d. simpl in d. dm. unf e.
  assert (lt : forall k, (k <? n) = true -> tmU R f k = tmU R (S f) k /\ ctxU R f k = ctxU R (S f) k)
    by (intros k; rewrite ltb_idn; intro; apply irr; lia).
  f_equal; [now apply lt|eapply tyof_ext]; eauto; intros; now apply lt.
Qed.
End Unf.

(* Free-variable lists *)
Lemma elem_app x l r : elem x (l ++ r) = elem x l || elem x r. Proof. apply existsb_app. Qed.
Lemma elem_merge x : forall l r, elem x (merge l r) = elem x l || elem x r.
Proof.
  unfold elem. induction l as [|a l IH]; [reflexivity|]. induction r as [|b r IHr]; [simpl; now rewrite orb_false_r|].
  cbn [merge]. destruct (N.compare_spec a b); cbn [existsb].
  - subst. rewrite IH. btauto.
  - rewrite IH. cbn [existsb]. btauto.
  - cbn [merge] in IHr. rewrite IHr. cbn [existsb]. btauto.
Qed.
Lemma eql_eq l : forall r, eql l r = true -> l = r.
Proof. induction l; intros [|] e; simpl in e; try easy. dm. apply N.eqb_eq in H. f_equal; auto. Qed.
Lemma subl_iff l r : subl l r = true <-> forall x, elem x l = true -> elem x r = true.
Proof.
  unfold subl. rewrite forallb_forall. unfold elem at 2. split; intros h x hx.
  - apply existsb_exists in hx. destruct hx as (y & i & e). apply N.eqb_eq in e. subst. auto.
  - apply h, existsb_exists. exists x. now rewrite N.eqb_refl.
Qed.
Lemma seteq_ext l l' r : (forall x, elem x l = elem x l') -> seteq l r = seteq l' r.
Proof.
  intro h. unfold seteq. apply eq_true_iff_eq. rewrite !andb_true_iff, !subl_iff.
  split; intros [a b]; split; intros x hx; specialize (h x); [rewrite <- h in hx|rewrite <- h|rewrite h in hx|rewrite h]; auto.
Qed.

Section Sound.
Variables (R : int -> option item) (J : int -> int -> option rty) (F : int -> option (list N)) (FU : nat).
Hypothesis hR : forall k it, R k = Some it -> itemOK R J F FU k it = true.
Hypothesis hJ : forall c n A, J c n = Some A -> claimOK R J FU c n A = true.
Hypothesis hF : forall n xs, F n = Some xs -> fOK R F n xs = true.
Hypothesis hFU : forall k it, R k = Some it -> (idn k < FU)%nat.
Lemma hD k it : R k = Some it -> dec k it = true.
Proof. intro e. apply hR in e. unfold itemOK in e. now dm. Qed.
Local Abbreviation T := (Tm R FU). Local Abbreviation Cx := (Cx R FU).
Local Abbreviation Ty := (Ty R FU). Local Abbreviation Sb := (Sb R FU).
Lemma head n h l : R n = Some (C h l) -> exists c A, R h = Some (H c A).
Proof. intro e. apply hR in e. unfold itemOK, isHead in e. dm. eauto. Qed.
Lemma T_C n h l : R n = Some (C h l) -> exists c A, R h = Some (H c A) /\ T n = coh (Cx c) (Ty A) (Sb l).
Proof. intro e. destruct (head _ _ _ e) as (c & A & eh). exists c, A. split; [exact eh|]. exact (Tm_C _ _ hD hFU _ _ _ _ _ e eh). Qed.

Section Inst.
Variables (sg : trie) (s0 : sub).
Hypothesis hs : All (fun i a => lookups s0 (nid i) = T a) sg.
Let Mem s m := sbtm (T s) s0 = T m.
Definition good g := forall a b M M', All Mem M -> g a b M = Some M' -> All Mem M' /\ Mem a b.
Lemma instL_ok g : good g -> forall l l' M M', All Mem M -> instL g l l' M = Some M' ->
  All Mem M' /\ comp (Sb l) s0 = Sb l'.
Proof.
  intro G. induction l as [|a l IH]; intros [|b l'] M M' h e; simpl in e; try discriminate; dm; auto.
  destruct (G _ _ _ _ h Heqo). destruct (IH _ _ _ H e). split; auto. simpl. now f_equal.
Qed.
Lemma instR_ok g : good g -> forall A A' M M', All Mem M -> instR g A A' M = Some M' ->
  All Mem M' /\ sbty (Ty A) s0 = Ty A'.
Proof.
  intro G. induction A as [|A IH s t]; intros [|B u v] M M' h e; simpl in e; try discriminate; dm; auto.
  destruct (IH _ _ _ h Heqo). destruct (G _ _ _ _ H Heqo0). destruct (G _ _ _ _ H1 e). split; auto. simpl. now f_equal.
Qed.
Lemma inst_ok f : good (inst R sg f).
Proof.
  induction f as [|f IH]; intros s m M M' h e; simpl in e; [discriminate|].
  destruct (R s) as [[i|hd l| | |]|] eqn:es; try discriminate.
  - dm. split; auto. unfold Mem. rewrite (Tm_V _ _ hFU _ _ es). simpl. exact (tget_All _ _ _ _ _ hs Heqo).
  - destruct (tget M s s) eqn:et; [dm; split; auto; exact (tget_All _ _ _ _ _ h et)|].
    destruct (R m) as [[|hd' l'| | |]|] eqn:em; try discriminate. dm.
    destruct (instL_ok _ IH _ _ _ _ h Heqo) as [h' el].
    assert (Mem s m). { unfold Mem. destruct (T_C _ _ _ es) as (c & A & eh & ->).
      rewrite (Tm_C _ _ hD hFU _ _ _ _ _ em eh). simpl. now f_equal. }
    auto using tset_All.
Qed.
Lemma instOK_ok B A : instOK R FU sg B A = true -> sbty (Ty B) s0 = Ty A.
Proof. unfold instOK. intro e. dm. eapply instR_ok; [apply inst_ok| |eassumption]. exact I. Qed.
End Inst.

(* Free variables *)
Definition FS n := forall xs, F n = Some xs -> forall x, elem x xs = elem x (fvtm (T n)).
Lemma mergeF_ok x l : (forall a, In a l -> FS a) -> forall ys, mergeF F l = Some ys -> elem x ys = elem x (fvsub (Sb l)).
Proof.
  induction l; intros h ys e; simpl in e; dm; auto.
  simpl. rewrite elem_merge, elem_app, orb_comm. f_equal; [apply IHl|apply (h a)]; auto using in_eq, in_cons.
Qed.
Lemma F_ok : forall n, FS n.
Proof.
  intro n. remember (idn n) as k. revert n Heqk. induction k as [k IH] using lt_wf_ind. intros n -> xs e x.
  apply hF in e. unfold fOK in e. destruct (R n) as [[i|h l| | |]|] eqn:en; try discriminate.
  - apply eql_eq in e. subst. now rewrite (Tm_V _ _ hFU _ _ en).
  - destruct (mergeF F l) eqn:em; try discriminate. apply eql_eq in e. subst.
    destruct (T_C _ _ _ en) as (c & A & eh & ->). simpl. apply mergeF_ok; auto.
    intros a ia. eapply IH; [|reflexivity]. apply hD in en. simpl in en. dm.
    rewrite forallb_forall in H0. now apply ltb_idn, H0.
Qed.
Lemma fvR_ok x A : forall a, fvR F A = Some a -> elem x a = elem x (fvty (Ty A)).
Proof.
  induction A; simpl; intros a e; dm; auto.
  rewrite !elem_merge, !elem_app. f_equal; [auto|f_equal; now apply F_ok].
Qed.
Lemma sideD_ok D A s t : sideD F D A s t = true -> cattSide D (Ty A) (T s) (T t) = true.
Proof.
  unfold sideD. intro e. dm. rewrite <- e. unfold sideF, cattSide, fvtt.
  assert (q : forall u xu r, F u = Some xu -> seteq (fvtm (T u) ++ fvty (Ty A)) r = seteq (merge xu l) r).
  { intros u xu r eu. symmetry. apply seteq_ext. intro x. rewrite elem_merge, elem_app. f_equal; [now apply F_ok|now apply fvR_ok]. }
  now rewrite !(q s _ _ Heqo0), !(q t _ _ Heqo1).
Qed.

(* The main induction, on ids *)
Definition HG c A := match A with rstar => False | rarr A s t =>
  ps none (Cx c) /\ wfctx (Cx c) /\ wfty (Cx c) (Ty (rarr A s t)) /\ cattSide (Cx c) (Ty A) (T s) (T t) = true end.
Definition SemJ n := forall c A, J c n = Some A -> wfctx (Cx c) -> wftm (Cx c) (T n) (Ty A).
Definition Sem k := SemJ k /\ (isCtx R k = true -> wfctx (Cx k)) /\ (forall c A, R k = Some (H c A) -> HG c A).

Lemma tyOK_ok k c A : (forall a, (a <? k) = true -> SemJ a) -> belowR k A = true -> wfctx (Cx c) ->
  tyOK J c A = true -> wfty (Cx c) (Ty A).
Proof.
  intros h b w. induction A; simpl in *; intro e; [now constructor|]. unfold claimed in e. dm.
  apply eqR_eq in H0, H1. subst. constructor; apply h; auto.
Qed.
Lemma args_ok c : wfctx (Cx c) -> forall l ch L sg, (forall a, In a l -> SemJ a) ->
  args R J FU c ch l = Some (L, sg) ->
  nid L = lens (Sb l) /\ All (fun i a => (nid i < lens (Sb l))%N /\ lookups (Sb l) (nid i) = T a) sg /\
  wfsub (Cx c) (Sb l) (Cx ch).
Proof.
  intro w. induction l as [|a l IH]; intros ch L sg h e; simpl in e.
  - unfold isE in e. destruct (R ch) as [[| | | |]|] eqn:ec; try discriminate. dm. repeat split. rewrite (Cx_E _ _ hFU _ ec). now constructor.
  - destruct (R ch) as [[| | |ch' B|]|] eqn:ec; try discriminate.
    destruct (args R J FU c ch' l) as [[L0 s0]|] eqn:ea; [|discriminate]. dm.
    destruct (IH _ _ _ (fun a i => h a (in_cons _ _ _ i)) ea) as (eL & hs & ws).
    apply ltb_succ in H. change (Sb (a :: l)) with (scons (Sb l) (T a)). cbn [lens lookups]. repeat split.
    + now rewrite H, eL.
    + apply tset_All.
      * revert hs. apply All_impl. intros i b [lt e]. split; [lia|].
        destruct (N.eqb_spec (nid i) (lens (Sb l))); [lia|exact e].
      * rewrite eL. split; [lia|]. now rewrite N.eqb_refl.
    + rewrite (Cx_X _ _ hD hFU _ _ _ ec). constructor; auto.
      rewrite (instOK_ok s0 (Sb l)) with (A := r); [|revert hs; now apply All_impl|assumption].
      apply h; auto using in_eq.
Qed.
Lemma vty_ok i f : forall c L r, vty R f c i = Some (L, r) -> nid L = len (Cx c) /\
  forall B, r = Some B -> lookup (Cx c) (nid i) = Some (Ty B).
Proof.
  induction f; simpl; intros c L r e; [discriminate|].
  destruct (R c) as [[| | |c' B|]|] eqn:ec; try discriminate; dm.
  - rewrite (Cx_E _ _ hFU _ ec). now split.
  - rewrite (Cx_X _ _ hD hFU _ _ _ ec). destruct (IHf _ _ _ Heqo) as [eL el]. apply ltb_succ in Heqb. cbn [len lookup].
    split; [rewrite Heqb; f_equal; exact eL|]. intros B' e.
    match goal with |- (if _ =? ?x then _ else _)%N = _ => replace x with (nid i0) by exact eL end.
    destruct (N.eqb_spec (nid i) (nid i0)) as [q|q].
    + apply nid_inj in q. subst. rewrite Uint63.eqb_refl in e. now inv e.
    + destruct (i =? i0) eqn:q'; [apply eqb_eq in q'; congruence|auto].
Qed.
Lemma sem : forall n, Sem n.
Proof.
  intro n. remember (idn n) as k. revert n Heqk. induction k as [k IH] using lt_wf_ind. intros n ->.
  assert (ih : forall a, (a <? n) = true -> Sem a) by (intros a h; refine (IH (idn a) _ a eq_refl); now apply ltb_idn).
  clear IH. assert (ihJ : forall a, (a <? n) = true -> SemJ a) by (intros; now apply ih). split; [|split].
  - intros c A e w. apply hJ in e. unfold claimOK in e. destruct (R n) as [[i|h l| | |]|] eqn:en; try discriminate.
    + dm. apply eqR_eq in e. subst. rewrite (Tm_V _ _ hFU _ _ en). constructor; auto. eapply vty_ok; eauto.
    + pose proof (hD _ _ en) as d. simpl in d. dm.
      destruct (ih h H) as (_ & _ & hh). specialize (hh _ _ Heqo). destruct A0 as [|B u v]; [easy|].
      destruct hh as (pp & wD & wB & sd). rewrite (Tm_C _ _ hD hFU _ _ _ _ _ en Heqo).
      destruct (args_ok c w _ _ _ _ (fun a i => ihJ a (proj1 (forallb_forall _ _) H0 a i)) Heqo0) as (_ & hs & ws).
      rewrite <- (instOK_ok t (Sb l)) with (B := rarr B u v) (A := A); [|revert hs; now apply All_impl|assumption].
      now constructor.
  - intro e. unfold isCtx in e. destruct (R n) as [[| | |c B|]|] eqn:en; try discriminate.
    + rewrite (Cx_E _ _ hFU _ en). constructor.
    + rewrite (Cx_X _ _ hD hFU _ _ _ en). apply hR in en. unfold itemOK, dec in en. dm.
      assert (wfctx (Cx c)) by now apply ih. constructor; auto. eapply tyOK_ok; eauto.
  - intros c A en. apply hR in en. unfold itemOK, dec in en. destruct A as [|A s t]; dm; [discriminate|].
    assert (w : wfctx (Cx c)) by now apply ih. repeat split; auto.
    + now apply checkPs_sound.
    + eapply tyOK_ok; eauto.
    + now apply sideD_ok.
Qed.
End Sound.

(* Comparison by ids *)
Section Q.
Variables (Q R : int -> option item) (FQ FR : nat).
Hypotheses (dQ : forall k it, Q k = Some it -> dec k it = true) (dR : forall k it, R k = Some it -> dec k it = true).
Hypotheses (fQ : forall k it, Q k = Some it -> (idn k < FQ)%nat) (fR : forall k it, R k = Some it -> (idn k < FR)%nat).
Let Mt q c := Tm Q FQ q = Tm R FR c. Let Mc q c := Cx Q FQ q = Cx R FR c.
Definition MI (M : memo) := All Mt (fst M) /\ All Mc (snd M).
Definition goodE g := forall a b M M', MI M -> g a b M = Some M' -> MI M' /\ Mt a b.
Lemma eqs_ok g : goodE g -> forall l l' M M', MI M -> eqs g l l' M = Some M' -> MI M' /\ Sb Q FQ l = Sb R FR l'.
Proof.
  intro G. induction l as [|a l IH]; intros [|b l'] M M' h e; simpl in e; try discriminate; [now inv e|].
  destruct (g a b M) eqn:eg; [|discriminate]. destruct (G _ _ _ _ h eg). destruct (IH _ _ _ H e). split; auto. simpl. now f_equal.
Qed.
Lemma eqRT_ok g : goodE g -> forall A A' M M', MI M -> eqRT g A A' M = Some M' -> MI M' /\ Ty Q FQ A = Ty R FR A'.
Proof.
  intro G. induction A as [|A IH s t]; intros [|B u v] M M' h e; simpl in e; try discriminate; [now inv e|].
  destruct (eqRT g A B M) eqn:e1; [|discriminate]. destruct (g s u m) eqn:e2; [|discriminate].
  destruct (IH _ _ _ h e1). destruct (G _ _ _ _ H e2). destruct (G _ _ _ _ H1 e). split; auto. simpl. now f_equal.
Qed.
Lemma qeq_ok f : goodE (eqT Q R f) /\ forall a b M M', MI M -> eqC Q R f a b M = Some M' -> MI M' /\ Mc a b.
Proof.
  induction f as [|f [IHt IHc]]; [split; [intros ? *|intros *]; discriminate|].
  split; [intros q c M M' h e|intros q c M M' h e]; simpl in e.
  - destruct (tget (fst M) q q) eqn:et; [dm; split; auto; exact (tget_All _ _ _ _ _ (proj1 h) et)|].
    destruct (Q q) as [[i|hd l| | |]|] eqn:eq; try discriminate; destruct (R c) as [[j|hd' l'| | |]|] eqn:ec; try discriminate.
    + dm. assert (Mt q c) by (unfold Mt; now rewrite (Tm_V _ _ fQ _ _ eq), (Tm_V _ _ fR _ _ ec)).
      split; auto. destruct h. split; simpl; auto using tset_All.
    + destruct (Q hd) as [[| | | |k A]|] eqn:e1; try discriminate. destruct (R hd') as [[| | | |k' B]|] eqn:e2; try discriminate.
      destruct (eqC Q R f k k' M) eqn:h1; [|discriminate]. destruct (eqRT _ A B m) eqn:h2; [|discriminate].
      destruct (eqs _ l l' m0) eqn:h3; [|discriminate]. inv e.
      destruct (IHc _ _ _ _ h h1) as [i1 q1]. destruct (eqRT_ok _ IHt _ _ _ _ i1 h2) as [i2 q2]. destruct (eqs_ok _ IHt _ _ _ _ i2 h3) as [i3 q3].
      assert (Mt q c) by (unfold Mt; rewrite (Tm_C _ _ dQ fQ _ _ _ _ _ eq e1), (Tm_C _ _ dR fR _ _ _ _ _ ec e2); now f_equal).
      split; auto. destruct i3. split; simpl; auto using tset_All.
  - destruct (tget (snd M) q q) eqn:et; [dm; split; auto; exact (tget_All _ _ _ _ _ (proj2 h) et)|].
    destruct (Q q) as [[| | |k A|]|] eqn:eq; try discriminate; destruct (R c) as [[| | |k' B|]|] eqn:ec; try discriminate.
    + inv e. assert (Mc q c) by (unfold Mc; now rewrite (Cx_E _ _ fQ _ eq), (Cx_E _ _ fR _ ec)).
      split; auto. destruct h. split; simpl; auto using tset_All.
    + destruct (eqC Q R f k k' M) eqn:h1; [|discriminate]. destruct (eqRT _ A B m) eqn:h2; [|discriminate]. inv e.
      destruct (IHc _ _ _ _ h h1) as [i1 q1]. destruct (eqRT_ok _ IHt _ _ _ _ i1 h2) as [i2 q2].
      assert (Mc q c) by (unfold Mc; rewrite (Cx_X _ _ dQ fQ _ _ _ eq), (Cx_X _ _ dR fR _ _ _ ec); now f_equal).
      split; auto. destruct i2. split; simpl; auto using tset_All.
Qed.
Lemma qeqOK_ok f qg g qA A : qeqOK Q R f qg g qA A = true -> Cx Q FQ qg = Cx R FR g /\ Ty Q FQ qA = Ty R FR A.
Proof.
  unfold qeqOK. intro e. destruct (eqC Q R f qg g (Lf, Lf)) eqn:h1; [|discriminate]. destruct (eqRT _ qA A m) eqn:h2; [|discriminate].
  destruct (proj2 (qeq_ok f) _ _ _ _ (conj I I : MI (Lf, Lf)) h1) as [i1 q1].
  split; [exact q1|]. now destruct (eqRT_ok _ (proj1 (qeq_ok f)) _ _ _ _ i1 h2).
Qed.
End Q.

(* Arrays *)
Lemma upto_ok p f : forall i, upto p f i = true -> forall k, (nid i <= nid k)%N -> (nid k < nid i + N.of_nat f)%N -> p k = true.
Proof.
  induction f; intros i e k a b; [lia|]. simpl in e. destruct (p i) eqn:pi; [|discriminate].
  destruct (N.eq_dec (nid i) (nid k)) as [q|q]; [apply nid_inj in q; now subst|].
  assert (nid (i + 1) = N.succ (nid i)) by (apply (nid_succ i k); lia). apply (IHf _ e); lia.
Qed.
Lemma upto_size p size : upto p (fuel size) 0 = true -> forall k, (k <? size) = true -> p k = true.
Proof. intros e k h. apply ltb_nid in h. eapply upto_ok; eauto; unfold fuel; change (nid 0) with 0%N; lia. Qed.
Lemma at_size {A} size (a : array (option A)) k x : at_ size a k = Some x -> (k <? size) = true.
Proof. unfold at_. now destruct (k <? size). Qed.
Lemma tR_fuel t k it : tR t k = Some it -> (idn k < fuel (tsize t))%nat.
Proof. intro e. apply at_size, ltb_idn in e. unfold fuel, idn in *. lia. Qed.
Lemma assoc_in c l A : assoc c l = Some A -> In (c, A) l.
Proof. induction l as [|[c' B] l IH]; simpl; intro e; [discriminate|]. destruct (c' =? c) eqn:q; [dm; auto|auto]. Qed.

Theorem certOK_sound t q g n A qg qA : certOK t q g n A qg qA = true ->
  wftm (tctx q qg) (tmU (tR t) (fuel (tsize t)) n) (tty q qA).
Proof.
  unfold certOK. intro e. rewrite !andb_true_iff in e. destruct e as [[[[e1 e2] e3] e4] e5].
  unfold tabOK in e5. pose proof (upto_size _ _ e5) as h. cbv beta in h. clear e5.
  assert (hR : forall k it, tR t k = Some it -> itemOK (tR t) (atJ (tsize t) (tJ t)) (at_ (tsize t) (tF t)) (fuel (tsize t)) k it = true).
  { intros k it e. pose proof (h k (at_size _ _ _ _ e)) as r. rewrite e in r. now dm. }
  assert (hJ : forall c k A, atJ (tsize t) (tJ t) c k = Some A -> claimOK (tR t) (atJ (tsize t) (tJ t)) (fuel (tsize t)) c k A = true).
  { intros c k B e. unfold atJ in e at 1. destruct (k <? tsize t) eqn:lt; [|discriminate]. pose proof (h k lt) as r.
    rewrite !andb_true_iff in r. destruct r as [[_ r] _]. rewrite forallb_forall in r. exact (r _ (assoc_in _ _ _ e)). }
  assert (hF : forall k xs, at_ (tsize t) (tF t) k = Some xs -> fOK (tR t) (at_ (tsize t) (tF t)) k xs = true).
  { intros k xs e. pose proof (h k (at_size _ _ _ _ e)) as r. rewrite e, !andb_true_iff in r. apply r. }
  assert (dQ : forall k it, tR q k = Some it -> dec k it = true).
  { intros k it e. pose proof (upto_size _ _ e3 k (at_size _ _ _ _ e)) as r. cbv beta in r. now rewrite e in r. }
  destruct (qeqOK_ok _ _ _ _ dQ (hD _ _ _ _ hR) (tR_fuel q) (tR_fuel t) _ _ _ _ _ e4) as [qc qt].
  unfold tctx, tty. unfold Cx in qc. unfold Ty, Tm in qt. rewrite qc, qt.
  destruct (atJ (tsize t) (tJ t) g n) eqn:ej; [|discriminate]. apply eqR_eq in e2. subst.
  eapply (sem _ _ _ _ hR hJ hF (tR_fuel t) n); [exact ej|]. now apply (sem _ _ _ _ hR hJ hF (tR_fuel t) g).
Qed.
Theorem certifiedQ size its js fs qsize qs g n A qg qA : runCertQ size its js fs qsize qs g n A qg qA = true ->
  exists w, wftm (tctx (qtable_ qsize qs) qg) w (tty (qtable_ qsize qs) (rty_ qA)).
Proof. intro e. eexists. exact (certOK_sound _ _ _ _ _ _ _ e). Qed.
Print Assumptions certifiedQ.
