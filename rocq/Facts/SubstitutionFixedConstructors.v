(* Constructor cases for transferring fixedness through a substitution. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Facts Require Import Substitution.

Definition preserves_fixed (f g : nat -> tm) :=
  forall i, f i = var i -> g i = var i.

Local Lemma up_preserves_fixed f g m :
  preserves_fixed f g -> preserves_fixed (up_sub m f) (up_sub m g).
Proof.
  intros preserves i. unfold up_sub.
  destruct (i <? m) eqn:inside; [trivial|].
  apply Nat.ltb_ge in inside.
  intros fixed.
  pose proof fixed as image. unfold wk, ren in image.
  destruct (f (i - m)) eqn:read; cbn [tr_tm] in image; try discriminate.
  injection image as index. replace n with (i - m) in read by lia.
  rewrite (preserves _ read). unfold wk, ren. cbn [tr_tm]. f_equal. lia.
Qed.

Definition ty_fixed A := forall f g,
  preserves_fixed f g -> sub_ty f A = A -> sub_ty g A = A.
Definition tm_fixed t := forall f g,
  preserves_fixed f g -> sub f t = t -> sub g t = t.
Definition tel_fixed E := forall f g,
  preserves_fixed f g -> sub_tel f E = E -> sub_tel g E = E.
Definition sg_fixed P := forall f g,
  preserves_fixed f g -> sub_sg f P = P -> sub_sg g P = P.
Definition entry_fixed e := forall f g,
  preserves_fixed f g -> sub_entry f e = e -> sub_entry g e = e.
Definition value_fixed w := forall f g,
  preserves_fixed f g -> sub_value f w = w -> sub_value g w = w.
Definition family_fixed w := forall f g,
  preserves_fixed f g -> sub_fam f w = w -> sub_fam g w = w.

Local Lemma fixed_map {A} (P : A -> Prop) f g xs :
  list_all A P xs ->
  (forall x, P x -> f x = x -> g x = x) ->
  map f xs = xs -> map g xs = xs.
Proof.
  intros each transfer. induction each as [|x property xs tail IH]; [reflexivity|].
  cbn [map]. intros [= head rest]. f_equal; auto.
Qed.

Local Lemma fixed_terms f g ts :
  list_all tm tm_fixed ts -> preserves_fixed f g ->
  map (sub f) ts = ts -> map (sub g) ts = ts.
Proof.
  intros each keeps. eapply fixed_map; [exact each|].
  intros t at_t. exact (at_t f g keeps).
Qed.

Local Lemma fixed_faces f g bs :
  list_all (tm * tm) (fun b => prod_all tm tm_fixed tm tm_fixed b) bs ->
  preserves_fixed f g ->
  map (fun b => (sub f (fst b), sub f (snd b))) bs = bs ->
  map (fun b => (sub g (fst b), sub g (snd b))) bs = bs.
Proof.
  intros each keeps. induction each as [|b both bs tail IH]; [reflexivity|].
  destruct both as [t left u right]. cbn [map fst snd].
  intros [= first second rest]. f_equal; [f_equal; eauto|now apply IH].
Qed.

Lemma fixed_signature d es :
  list_all entry entry_fixed es -> sg_fixed (Sg d es).
Proof.
  intros each. induction each as [|e local es rest IH]; [intros f g _ _; reflexivity|].
  intros f g keeps fixed.
  change (Sg d (sub_entry (up_sub (total entry_size es) f) e :: entries (sub_sg f (Sg d es))) =
    Sg d (e :: es)) in fixed.
  injection fixed as head tail.
  change (Sg d (sub_entry (up_sub (total entry_size es) g) e :: entries (sub_sg g (Sg d es))) =
    Sg d (e :: es)).
  rewrite (local _ _ (up_preserves_fixed f g _ keeps) head), (IH f g keeps).
  - reflexivity.
  - change (Sg d (entries (sub_sg f (Sg d es))) = Sg d es). f_equal. exact tail.
Qed.

Ltac preserve_fixed_constructor :=
  match goal with equal : _ = _ |- _ =>
    let outer := type of equal in
    let exposed := eval cbn [sub_ty sub sub_tel sub_entry sub_value sub_fam tr_ty tr_tm tr_tel tr_entry tr_value tr_fam] in outer in
    change exposed in equal;
    injection equal; clear equal; intros
  end;
  cbn [sub_ty sub sub_tel sub_entry sub_value sub_fam tr_ty tr_tm tr_tel tr_entry tr_value tr_fam];
  f_equal; first [
    solve [eauto 3 using up_preserves_fixed with nocore] |
    solve [eapply fixed_terms; eassumption] |
    solve [eapply fixed_faces; eassumption] ].

Lemma fixed_eq_telescope :
  forall (left : bool) (g : nat) (A : ty),
  ty_fixed A -> forall u : tm, tm_fixed u -> tel_fixed (ePt left g A u).
Proof. unfold tel_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_lift_telescope :
  forall S : sg,
  sg_fixed S ->
  forall s : list tm, list_all tm tm_fixed s -> tel_fixed (eLift S s).
Proof. unfold tel_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_morphism_telescope :
  forall S : sg,
  sg_fixed S ->
  forall s : list tm, list_all tm tm_fixed s -> tel_fixed (eMor S s).
Proof. unfold tel_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_arrow_telescope :
  forall Xs : list tm,
  list_all tm tm_fixed Xs ->
  forall Ys : list tm,
  list_all tm tm_fixed Ys ->
  forall A : tm,
  tm_fixed A ->
  forall bs : list (tm * tm),
  list_all (tm * tm) (prod_all tm tm_fixed tm tm_fixed) bs ->
  forall p : tm,
  tm_fixed p ->
  forall q : tm,
  tm_fixed q -> forall r : tm, tm_fixed r -> tel_fixed (eArr Xs Ys A bs p q r).
Proof. unfold tel_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_residual_telescope :
  forall (left : bool) (A : tm),
  tm_fixed A ->
  forall C : tm,
  tm_fixed C ->
  forall Ws : list tm,
  list_all tm tm_fixed Ws ->
  forall t : tm, tm_fixed t -> tel_fixed (eRes left A C Ws t).
Proof. unfold tel_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_projection :
  forall B : tm, tm_fixed B -> entry_fixed (proj B).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_field :
  forall A : ty,
  ty_fixed A -> forall r : list (option nat), entry_fixed (field A r).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_cell_over_object :
  forall w : tm, tm_fixed w -> entry_fixed (over w).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_value_over :
  forall w : value,
  value_fixed w -> forall r : option nat, entry_fixed (over_value w r).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_cell_over :
  forall w : tm,
  tm_fixed w ->
  forall c : tm,
  tm_fixed c ->
  forall i : list tm,
  list_all tm tm_fixed i ->
  forall r : option nat, entry_fixed (over_cell w c i r).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_family_cell :
  forall (k : kind) (F : value),
  value_fixed F ->
  forall G : value,
  value_fixed G ->
  forall (r : option nat) (bs : list (tm * tm)),
  list_all (tm * tm) (prod_all tm tm_fixed tm tm_fixed) bs ->
  entry_fixed (star_cell k F G r bs).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_initial_value_over :
  forall w : value,
  value_fixed w -> forall r : option nat, entry_fixed (over_value_first w r).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_initial_cell_over :
  forall w : tm,
  tm_fixed w -> forall r : option nat, entry_fixed (over_cell_first w r).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.

Lemma fixed_initial_family_cell :
  forall F : value,
  value_fixed F ->
  forall G : value,
  value_fixed G ->
  forall (r : option nat) (bs : list (tm * tm)),
  list_all (tm * tm) (prod_all tm tm_fixed tm tm_fixed) bs ->
  entry_fixed (star_cell_first F G r bs).
Proof. unfold entry_fixed; intros. preserve_fixed_constructor. Qed.
