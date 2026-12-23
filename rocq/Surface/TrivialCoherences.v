From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Surface.NormalForm Surface.NormalFormSound.

(* Clause (ii) of notes/surface-faithfulness.md §1, for words over atoms: a
   coherence between equal words is an identity.

   Some atoms are marked trivial. A trivial atom has dimension ≥ 1, and its two
   faces are equal. The new law replaces it by the identity on its source. The
   normal form is that of NormalForm.v, taken after every trivial atom has been
   replaced ([clean]). Two typed words are equal exactly when these normal forms
   agree ([equal_iff_clean]).

   The atoms are compared literally here. In the note a coherence is also compared
   up to ≈ in its arguments. *)
Section Trivial.
Context {Atom : Type} (adim : Atom -> nat).
Local Abbreviation expr := (@expr Atom).
Local Abbreviation edim := (edim adim).
Local Abbreviation nf := (nf adim).
Context (aface : bool -> Atom -> expr) (trivial : Atom -> bool).
Hypothesis aface_dim : forall l x, edim (aface l x) = pred (adim x).
Hypothesis trivial_dim : forall x, trivial x = true -> 1 <= adim x.

(* ** Replacing the trivial atoms *)
Fixpoint subst (s : Atom -> expr) e := match e with
  | Leaf x => s x | One e => One (subst s e) | Comp a b => Comp (subst s a) (subst s b) end.
(* n bounds the dimension of the atom *)
Fixpoint clean_atom n x := if trivial x
  then match n with 0 => Leaf x | S n => One (subst (clean_atom n) (aface false x)) end
  else Leaf x.
Definition clean := subst (fun x => clean_atom (adim x) x).

Lemma subst_ext s t e : (forall x, adim x <= edim e -> s x = t x) -> subst s e = subst t e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn; intros same; [apply same; lia| |].
  - f_equal. apply IH. intros x le. apply same. lia.
  - f_equal; [apply IHa|apply IHb]; intros x le; apply same; lia.
Qed.
Lemma clean_atom_bound n x : adim x <= n -> clean_atom n x = clean_atom (adim x) x.
Proof.
  revert x. induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros x le.
  destruct n as [|n]; [now replace (adim x) with 0 by lia|].
  destruct (adim x) as [|k] eqn:dx.
  - cbn. destruct (trivial x) eqn:tx; [|reflexivity]. pose proof (trivial_dim x tx). lia.
  - cbn. destruct (trivial x); [|reflexivity]. f_equal. apply subst_ext. intros y small.
    rewrite aface_dim, dx in small. cbn in small. rewrite (IH n) by lia. symmetry. apply IH; lia.
Qed.
Lemma clean_leaf x : clean (Leaf x) = if trivial x then One (clean (aface false x)) else Leaf x.
Proof.
  unfold clean at 1. cbn [subst]. destruct (adim x) as [|n] eqn:dx; cbn; destruct (trivial x) eqn:tx; try reflexivity.
  - pose proof (trivial_dim x tx). lia.
  - f_equal. apply subst_ext. intros y small. apply clean_atom_bound. rewrite aface_dim, dx in small. exact small.
Qed.
Lemma clean_dim e : edim (clean e) = edim e.
Proof.
  remember (edim e) as n eqn:size. revert e size.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros e ->.
  assert (atoms : forall x, adim x <= edim e -> edim (clean (Leaf x)) = adim x).
  { intros x le. rewrite clean_leaf. destruct (trivial x) eqn:tx; [|reflexivity]. pose proof (trivial_dim x tx).
    cbn [NormalForm.edim]. rewrite (IH (edim (aface false x))); rewrite ?aface_dim; lia. }
  clear IH. induction e as [x|e IH|a IHa b IHb].
  - now apply atoms.
  - cbn. f_equal. apply IH. intros x le. apply atoms. cbn. lia.
  - cbn. f_equal; [apply IHa|apply IHb]; intros x le; apply atoms; cbn; lia.
Qed.
Lemma clean_clean e : clean (clean e) = clean e.
Proof.
  remember (edim e) as n eqn:size. revert e size.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros e ->.
  assert (atoms : forall x, adim x <= edim e -> clean (clean (Leaf x)) = clean (Leaf x)).
  { intros x le. rewrite clean_leaf. destruct (trivial x) eqn:tx; [|now rewrite clean_leaf, tx].
    pose proof (trivial_dim x tx). change (One (clean (clean (aface false x))) = One (clean (aface false x))).
    f_equal. apply (IH (edim (aface false x))); rewrite ?aface_dim; lia. }
  clear IH. induction e as [x|e IH|a IHa b IHb].
  - now apply atoms.
  - change (One (clean (clean e)) = One (clean e)). f_equal. apply IH. intros x le. apply atoms. cbn. lia.
  - change (Comp (clean (clean a)) (clean (clean b)) = Comp (clean a) (clean b)).
    f_equal; [apply IHa|apply IHb]; intros x le; apply atoms; cbn; lia.
Qed.

(* ** Typed words

   The faces of atoms after replacement. [good] is the notion of typed word of
   NormalFormSound.v for them. *)
Definition clean_face l x := clean (aface l x).
Local Abbreviation face := (face adim aface).
Local Abbreviation faces := (faces adim aface).
Local Abbreviation cface := (NormalForm.face adim clean_face).
Local Abbreviation cfaces := (NormalForm.faces adim clean_face).
Local Abbreviation good := (NormalFormSound.typed adim clean_face).
Local Abbreviation same a b := (nf (clean a) = nf (clean b)).

(* A composite is typed when the faces it is glued along are equal after replacement *)
Fixpoint typed (e : expr) : Prop := match e with
  | Leaf _ => True
  | One e => typed e
  | Comp a b => typed a /\ typed b /\ 1 <= edim a /\ 1 <= edim b /\
      same (faces true (S (edim a - edim b)) a) (faces false (S (edim b - edim a)) b)
  end.

(* The signature is typed and globular, and trivial atoms go from a word to an equal
   word. By [typed_clean] below, the first hypothesis says that faces are [typed]. That lemma uses this
   hypothesis, so the version with [typed] as the hypothesis is not proved. *)
Hypothesis aface_typed : forall l x, 1 <= adim x -> good (clean (aface l x)).
Hypothesis aface_globular : forall l x, 2 <= adim x ->
  nf (cface l (clean (aface true x))) = nf (cface l (clean (aface false x))).
Hypothesis trivial_faces : forall x, trivial x = true -> same (aface true x) (aface false x).

Lemma cface_dim l x : edim (clean_face l x) = pred (adim x).
Proof. unfold clean_face. now rewrite clean_dim. Qed.

(* Shorter names for the results of NormalFormSound.v on the replaced signature *)
Definition g_iff := equal_iff_nf adim clean_face cface_dim aface_typed aface_globular.
Definition g_face := faces_of_typed adim clean_face cface_dim aface_typed aface_globular.
Definition g_equal_face := equal_face adim clean_face cface_dim aface_typed aface_globular.
Definition g_dim := NormalFormSound.face_dim adim clean_face cface_dim.
Definition g_same_dim := same_dim adim clean_face.

Lemma good_faces l i e : good e -> i <= edim e -> good (cfaces l i e).
Proof.
  revert e. induction i as [|i IH]; intros e t le; [exact t|]. cbn [NormalForm.faces].
  apply IH; [apply g_face; auto; lia|]. rewrite g_dim by exact t. lia.
Qed.
Lemma same_cfaces l i a b : good a -> good b -> nf a = nf b -> i <= edim a -> nf (cfaces l i a) = nf (cfaces l i b).
Proof.
  revert a b. induction i as [|i IH]; intros a b ta tb eq le; [exact eq|]. cbn [NormalForm.faces].
  pose proof (g_same_dim a b ta tb eq) as dims. apply IH; try (apply g_face; auto; lia).
  - apply g_iff; try (apply g_face; auto; lia). apply g_equal_face; auto; [lia|]. now apply g_iff.
  - rewrite g_dim by exact ta. lia.
Qed.
Lemma good_comp a b a' b' : good (Comp a b) -> good a' -> good b' -> nf a = nf a' -> nf b = nf b' -> good (Comp a' b').
Proof.
  intros (ta & tb & pa & pb & meet) ta' tb' na nb.
  pose proof (g_same_dim a a' ta ta' na) as da. pose proof (g_same_dim b b' tb tb' nb) as db.
  cbn [NormalFormSound.typed]. rewrite <- da, <- db. repeat split; auto.
  rewrite <- (same_cfaces true _ a a') by (auto; lia). rewrite meet. apply same_cfaces; auto; lia.
Qed.

(* Replacement commutes with faces, up to normal form *)
Lemma clean_face_same l e : good (clean e) -> 1 <= edim e ->
  good (clean (face l e)) /\ nf (cface l (clean e)) = nf (clean (face l e)).
Proof.
  induction e as [x|e IH|a IHa b IHb]; intros t pos.
  - split; [now apply aface_typed|]. rewrite clean_leaf. destruct (trivial x) eqn:tx; [|reflexivity].
    cbn [NormalForm.face]. destruct l; [|reflexivity]. symmetry. now apply trivial_faces.
  - split; [exact t|reflexivity].
  - change (clean (Comp a b)) with (Comp (clean a) (clean b)) in *.
    pose proof t as (ta & tb & pa & pb & _). rewrite clean_dim in pa, pb.
    destruct (IHa ta pa) as [ga fa]. destruct (IHb tb pb) as [gb fb].
    pose proof (g_face l _ t ltac:(cbn; rewrite !clean_dim; lia)) as tf.
    destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[eq|lt]].
    + rewrite face_right by exact lt. rewrite face_right in * by (now rewrite !clean_dim).
      change (clean (Comp a (face l b))) with (Comp (clean a) (clean (face l b))). split.
      * now apply (good_comp _ _ _ _ tf).
      * cbn [NormalForm.nf]. now rewrite fb.
    + rewrite face_same by exact eq. rewrite face_same in * by (now rewrite !clean_dim).
      destruct l; [now split|now split].
    + rewrite face_left by exact lt. rewrite face_left in * by (now rewrite !clean_dim).
      change (clean (Comp (face l a) b)) with (Comp (clean (face l a)) (clean b)). split.
      * now apply (good_comp _ _ _ _ tf).
      * cbn [NormalForm.nf]. now rewrite fa.
Qed.
Lemma clean_faces l i e : good (clean e) -> i <= edim e -> edim (faces l i e) = edim e - i /\
  good (clean (faces l i e)) /\ nf (cfaces l i (clean e)) = nf (clean (faces l i e)).
Proof.
  revert e. induction i as [|i IH]; intros e t le; [cbn; repeat split; auto; lia|]. cbn [NormalForm.faces].
  destruct (clean_face_same l e t ltac:(lia)) as [tf eq].
  assert (df : edim (face l e) = pred (edim e)).
  { rewrite <- (clean_dim (face l e)), <- (clean_dim e), <- (g_dim l) by exact t. symmetry.
    apply g_same_dim; auto. apply g_face; [exact t|rewrite clean_dim; lia]. }
  destruct (IH (face l e) tf ltac:(lia)) as (di & ti & ei).
  split; [lia|]. split; [exact ti|]. rewrite <- ei. apply same_cfaces; auto.
  - apply g_face; [exact t|rewrite clean_dim; lia].
  - rewrite g_dim, clean_dim by exact t. lia.
Qed.

Lemma typed_clean e : typed e <-> good (clean e).
Proof.
  induction e as [x|e IH|a IHa b IHb]; [|exact IH|].
  - split; [|easy]. intros _. rewrite clean_leaf. destruct (trivial x) eqn:tx; [|exact I].
    cbn. now apply aface_typed, trivial_dim.
  - change (clean (Comp a b)) with (Comp (clean a) (clean b)). cbn [typed NormalFormSound.typed].
    rewrite IHa, IHb, !clean_dim. split; intros (ta & tb & pa & pb & meet); repeat split; auto;
      pose proof (clean_faces true (S (edim a - edim b)) a ta ltac:(lia)) as (_ & _ & fa);
      pose proof (clean_faces false (S (edim b - edim a)) b tb ltac:(lia)) as (_ & _ & fb); congruence.
Qed.

(* ** Equality with clause (ii)

   The laws are those of NormalForm.v. There, the unit laws ask that the faces of c
   fit, which compares normal forms before replacement. Here [equal] asks that both
   sides are typed, which is enough. *)
Local Abbreviation three := (three adim).
Inductive law : expr -> expr -> Prop :=
| assoc a b c : three a b c -> law (Comp (Comp a b) c) (Comp a (Comp b c))
| unit_left n c : S n <= edim c -> law (Comp (One (faces false (S n) c)) c) c
| unit_right n c : S n <= edim c -> law (Comp c (One (faces true (S n) c))) c
| whisker_right c d : edim d <= edim c -> law (Comp (One c) d) (One (Comp c d))
| whisker_left c d : edim c <= edim d -> law (Comp c (One d)) (One (Comp c d))
| distribute_left f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    law (Comp f (Comp a b)) (Comp (Comp f a) (Comp f b))
| distribute_right f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    law (Comp (Comp a b) f) (Comp (Comp a f) (Comp b f)).

Inductive equal : expr -> expr -> Prop :=
| equal_refl a : typed a -> equal a a
| equal_sym a b : equal a b -> equal b a
| equal_trans a b c : equal a b -> equal b c -> equal a c
| equal_law a b : typed a -> typed b -> law a b -> equal a b
| equal_trivial x : trivial x = true -> equal (Leaf x) (One (aface false x))
| equal_one a b : equal a b -> equal (One a) (One b)
| equal_comp a b a' b' : typed (Comp a b) -> typed (Comp a' b') ->
    equal a a' -> equal b b' -> equal (Comp a b) (Comp a' b').

Lemma equal_typed a b : equal a b -> typed a /\ typed b.
Proof.
  induction 1 as [| | | |x tx| |]; cbn [typed] in *; try tauto.
  split; [exact I|]. apply typed_clean. now apply aface_typed, trivial_dim.
Qed.

Lemma typed_dim e : typed e -> vdim (nf (clean e)) = edim e.
Proof. intros t. rewrite <- (clean_dim e). apply (NormalFormSound.nf_dim adim clean_face). now apply typed_clean. Qed.
Lemma same_edim a b : typed a -> typed b -> same a b -> edim a = edim b.
Proof. intros ta tb eq. rewrite <- !typed_dim by assumption. now rewrite eq. Qed.

(* ** Equal words have the same normal form after replacement *)
Lemma same_law a b : typed a -> typed b -> law a b -> same a b.
Proof.
  intros ta tb step. pose proof (proj1 (typed_clean a) ta) as ga. pose proof (proj1 (typed_clean b) tb) as gb.
  pose proof (NormalFormSound.typed_fits adim clean_face _ ga) as fa. pose proof (NormalFormSound.typed_fits adim clean_face _ gb) as fb.
  destruct step as [a b c (m & dims)|n c le|n c le|c e le|c e le|f a b df da db|f a b df da db];
    try (apply (nf_law adim clean_face cface_dim _ _ fa fb); constructor; rewrite ?clean_dim; auto; exists m; now rewrite !clean_dim).
  - destruct (clean_faces false (S n) c gb le) as (_ & gf & eq).
    change (nf (Comp (One (clean (faces false (S n) c))) (clean c)) = nf (clean c)).
    cbn [NormalForm.nf]. rewrite <- eq.
    assert (gu : good (Comp (One (cfaces false (S n) (clean c))) (clean c))).
    { apply (good_comp _ _ _ _ ga); auto; [apply good_faces; auto; now rewrite clean_dim|]. cbn [NormalForm.nf]. now rewrite eq. }
    apply (nf_law adim clean_face cface_dim (Comp (One (cfaces false (S n) (clean c))) (clean c)) (clean c));
      [now apply NormalFormSound.typed_fits|exact fb|].
    apply NormalForm.unit_left; [now rewrite clean_dim|]. intros i small. apply NormalFormSound.typed_fits, good_faces; auto.
    rewrite clean_dim. lia.
  - destruct (clean_faces true (S n) c gb le) as (_ & gf & eq).
    change (nf (Comp (clean c) (One (clean (faces true (S n) c)))) = nf (clean c)).
    cbn [NormalForm.nf]. rewrite <- eq.
    assert (gu : good (Comp (clean c) (One (cfaces true (S n) (clean c))))).
    { apply (good_comp _ _ _ _ ga); auto; [apply good_faces; auto; now rewrite clean_dim|]. cbn [NormalForm.nf]. now rewrite eq. }
    apply (nf_law adim clean_face cface_dim (Comp (clean c) (One (cfaces true (S n) (clean c)))) (clean c));
      [now apply NormalFormSound.typed_fits|exact fb|].
    apply NormalForm.unit_right; [now rewrite clean_dim|]. intros i small. apply NormalFormSound.typed_fits, good_faces; auto.
    rewrite clean_dim. lia.
Qed.
Lemma equal_same a b : equal a b -> same a b.
Proof.
  induction 1 as [| | |a b ta tb step|x tx|a b _ IH|a b a' b' _ _ _ IH1 _ IH2]; try congruence.
  - now apply same_law.
  - rewrite clean_leaf, tx. reflexivity.
  - change (Unit (nf (clean a)) = Unit (nf (clean b))). now rewrite IH.
  - change (cmp (nf (clean a)) (nf (clean b)) = cmp (nf (clean a')) (nf (clean b'))). now rewrite IH1, IH2.
Qed.

(* ** The converse *)
Lemma good_step a b : rewrites adim a b -> good a -> good b /\ nf a = nf b.
Proof.
  intros step t. destruct (every_dimension adim clean_face cface_dim aface_typed aface_globular (S (edim a))) as [below lower].
  destruct (good_rewrites adim clean_face cface_dim aface_typed aface_globular (S (edim a)) below lower a b step ltac:(lia) t)
    as (tb & eq & _). now split.
Qed.
Lemma clean_rewrites a b : rewrites adim a b -> rewrites adim (clean a) (clean b).
Proof.
  induction 1 as [| | | |a b c (m & dims)|a b c (m & dims)| | | | | |]; cbn [clean subst]; fold (clean);
    try (constructor; rewrite ?clean_dim; assumption); try (econstructor; eassumption).
  - apply r_assoc. exists m. now rewrite !clean_dim.
  - apply r_assoc_back. exists m. now rewrite !clean_dim.
Qed.
Lemma typed_step a b : rewrites adim a b -> typed a -> typed b /\ same a b.
Proof.
  intros step t. destruct (good_step _ _ (clean_rewrites a b step) (proj1 (typed_clean a) t)) as [tb eq].
  split; [now apply typed_clean|exact eq].
Qed.
Lemma typed_cleaned e : typed e -> typed (clean e).
Proof. intros t. apply typed_clean. rewrite clean_clean. now apply typed_clean. Qed.
Lemma typed_faces l i e : typed e -> i <= edim e -> typed (faces l i e) /\ edim (faces l i e) = edim e - i.
Proof.
  intros t le. destruct (clean_faces l i e (proj1 (typed_clean e) t) le) as (d & g & _). split; [now apply typed_clean|exact d].
Qed.

Section Step.
Variable d : nat.
Hypothesis below : forall x y, edim x < d -> typed x -> typed y -> same x y -> equal x y.

Lemma equal_unit_left e c : typed (Comp (One e) c) -> edim c <= d -> S (edim e) <= edim c -> equal (Comp (One e) c) c.
Proof.
  intros t le small. pose proof t as (te & tc & _ & pc & meet). cbn [typed] in te. cbn [NormalForm.edim] in meet.
  replace (S (edim e) - edim c) with 0 in meet by lia.
  change (same e (faces false (S (edim c - S (edim e))) c)) in meet. set (n := edim c - S (edim e)) in *.
  destruct (typed_faces false (S n) c tc ltac:(lia)) as [ts ds].
  assert (t' : typed (Comp (One (faces false (S n) c)) c)).
  { cbn [typed NormalForm.edim]. repeat split; auto; try lia. rewrite ds.
    replace (S (edim c - S n) - edim c) with 0 by lia.
    change (same (faces false (S n) c) (faces false (S (edim c - S (edim c - S n))) c)).
    now replace (edim c - S (edim c - S n)) with n by lia. }
  apply equal_trans with (Comp (One (faces false (S n) c)) c).
  - apply equal_comp; [exact t|exact t'|apply equal_one, below; auto; lia|now apply equal_refl].
  - apply equal_law; [exact t'|exact tc|]. apply unit_left. lia.
Qed.
Lemma equal_unit_right e c : typed (Comp c (One e)) -> edim c <= d -> S (edim e) <= edim c -> equal (Comp c (One e)) c.
Proof.
  intros t le small. pose proof t as (tc & te & pc & _ & meet). cbn [typed] in te. cbn [NormalForm.edim] in meet.
  replace (S (edim e) - edim c) with 0 in meet by lia.
  change (same (faces true (S (edim c - S (edim e))) c) e) in meet. set (n := edim c - S (edim e)) in *.
  destruct (typed_faces true (S n) c tc ltac:(lia)) as [ts ds].
  assert (t' : typed (Comp c (One (faces true (S n) c)))).
  { cbn [typed NormalForm.edim]. repeat split; auto; try lia. rewrite ds.
    replace (S (edim c - S n) - edim c) with 0 by lia.
    change (same (faces true (S (edim c - S (edim c - S n))) c) (faces true (S n) c)).
    now replace (edim c - S (edim c - S n)) with n by lia. }
  apply equal_trans with (Comp c (One (faces true (S n) c))).
  - apply equal_comp; [exact t|exact t'|now apply equal_refl|]. apply equal_one, below; auto; lia.
  - apply equal_law; [exact t'|exact tc|]. apply unit_right. lia.
Qed.

Lemma equal_step a b : rewrites adim a b -> edim a <= d -> typed a -> equal a b.
Proof.
  intros step. induction step as [a|a b c ab IH1 bc IH2|a b _ IH|a b a' b' aa IH1 bb IH2|a b c dims|a b c dims|e c small|e c small
    |c e small|c e small|f a b df pa pb|f a b df pa pb]; intros le t.
  - now apply equal_refl.
  - destruct (typed_step a b ab t) as [tb eq]. pose proof (same_edim a b t tb eq).
    apply equal_trans with b; [now apply IH1|apply IH2; auto; lia].
  - cbn [NormalForm.edim] in le. apply equal_one, IH; auto. lia.
  - pose proof t as (ta & tb & _). cbn [NormalForm.edim] in le.
    apply equal_comp; [exact t|now apply (typed_step (Comp a b) (Comp a' b') ltac:(now constructor))|apply IH1|apply IH2]; auto; lia.
  - apply equal_law; [exact t|now apply (typed_step _ _ (r_assoc adim a b c dims))|now constructor].
  - apply equal_sym, equal_law; [now apply (typed_step _ _ (r_assoc_back adim a b c dims))|exact t|now constructor].
  - apply equal_unit_left; auto. cbn [NormalForm.edim] in le. lia.
  - apply equal_unit_right; auto. cbn [NormalForm.edim] in le. lia.
  - apply equal_law; [exact t|now apply (typed_step _ _ (r_whisker_right adim c e small))|now constructor].
  - apply equal_law; [exact t|now apply (typed_step _ _ (r_whisker_left adim c e small))|now constructor].
  - apply equal_law; [exact t|now apply (typed_step _ _ (r_distribute_left adim f a b df pa pb))|now constructor].
  - apply equal_law; [exact t|now apply (typed_step _ _ (r_distribute_right adim f a b df pa pb))|now constructor].
Qed.
End Step.

Lemma equal_clean e : typed e -> equal e (clean e).
Proof.
  remember (edim e) as n eqn:size. revert e size.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros e -> t.
  assert (atoms : forall x, adim x <= edim e -> equal (Leaf x) (clean (Leaf x))).
  { intros x le. rewrite clean_leaf. destruct (trivial x) eqn:tx; [|now apply equal_refl].
    pose proof (trivial_dim x tx). apply equal_trans with (One (aface false x)); [now apply equal_trivial|].
    apply equal_one. apply (IH (edim (aface false x))); rewrite ?aface_dim; try lia. now apply typed_clean, aface_typed. }
  clear IH. induction e as [x|e IH|a IHa b IHb].
  - now apply atoms.
  - apply equal_one. apply IH; [exact t|]. intros x le. apply atoms. cbn. lia.
  - pose proof t as (ta & tb & _). apply equal_comp; [exact t|exact (typed_cleaned _ t)|apply IHa|apply IHb]; auto;
      intros x le; apply atoms; cbn; lia.
Qed.

(* ** The normal form decides equality with clause (ii) *)
Theorem equal_of_clean a b : typed a -> typed b -> same a b -> equal a b.
Proof.
  remember (edim a) as n eqn:size. revert a b size.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros a b -> ta tb eq.
  pose proof (same_edim a b ta tb eq) as dims.
  assert (below : forall x y, edim x < edim a -> typed x -> typed y -> same x y -> equal x y)
    by (intros x y small; now apply (IH (edim x) small)).
  destruct (same_nf_meet adim (clean a) (clean b)) as (c & ac & bc);
    try (apply (NormalFormSound.typed_composites adim clean_face), typed_clean; assumption); [exact eq|].
  apply equal_trans with (clean a); [now apply equal_clean|].
  apply equal_trans with c.
  - apply (equal_step (edim a) below); [exact ac|now rewrite clean_dim|now apply typed_cleaned].
  - apply equal_sym, equal_trans with (clean b); [now apply equal_clean|].
    apply (equal_step (edim a) below); [exact bc|rewrite clean_dim; lia|now apply typed_cleaned].
Qed.
Theorem equal_iff_clean a b : typed a -> typed b -> (equal a b <-> same a b).
Proof. intros ta tb. split; [apply equal_same|now apply equal_of_clean]. Qed.
End Trivial.
