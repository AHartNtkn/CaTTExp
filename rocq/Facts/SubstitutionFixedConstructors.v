(* Constructor cases for transferring equalities between substituted expressions. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Facts Require Import RenamingSyntax Substitution.

Definition preserves_images (f f' g g' : nat -> tm) :=
  forall i, f i = f' i -> g i = g' i.

Local Lemma weakening_injective m t u : wk m t = wk m u -> t = u.
Proof.
  intros same. unfold wk in same.
  apply (f_equal (ren (fun i => i - m))) in same.
  rewrite !(ren_ren (Nat.add m) (fun i => i - m) (fun i => i)) in same by (intros i; lia).
  now rewrite !ren_tm_id in same.
Qed.

Local Lemma up_preserves_images f f' g g' m :
  preserves_images f f' g g' ->
  preserves_images (up_sub m f) (up_sub m f') (up_sub m g) (up_sub m g').
Proof.
  intros preserves i. unfold up_sub.
  destruct (i <? m); [trivial|].
  intros same. apply weakening_injective in same. now rewrite (preserves _ same).
Qed.

Definition ty_comparison A := forall f f' g g',
  preserves_images f f' g g' -> sub_ty f A = sub_ty f' A -> sub_ty g A = sub_ty g' A.
Definition tm_comparison t := forall f f' g g',
  preserves_images f f' g g' -> sub f t = sub f' t -> sub g t = sub g' t.
Definition tel_comparison E := forall f f' g g',
  preserves_images f f' g g' -> sub_tel f E = sub_tel f' E -> sub_tel g E = sub_tel g' E.
Definition sg_comparison P := forall f f' g g',
  preserves_images f f' g g' -> sub_sg f P = sub_sg f' P -> sub_sg g P = sub_sg g' P.
Definition entry_comparison e := forall f f' g g',
  preserves_images f f' g g' -> sub_entry f e = sub_entry f' e -> sub_entry g e = sub_entry g' e.
Definition value_comparison w := forall f f' g g',
  preserves_images f f' g g' -> sub_value f w = sub_value f' w -> sub_value g w = sub_value g' w.
Definition family_comparison w := forall f f' g g',
  preserves_images f f' g g' -> sub_fam f w = sub_fam f' w -> sub_fam g w = sub_fam g' w.

Definition motive_comparison M := forall f f' g g',
  preserves_images f f' g g' -> sub_motive f M = sub_motive f' M -> sub_motive g M = sub_motive g' M.
Definition motive_value_comparison w := forall f f' g g',
  preserves_images f f' g g' -> sub_motive_value f w = sub_motive_value f' w -> sub_motive_value g w = sub_motive_value g' w.

Local Lemma compare_map {A B} (P : A -> Prop) (f f' g g' : A -> B) xs :
  list_all A P xs ->
  (forall x, P x -> f x = f' x -> g x = g' x) ->
  map f xs = map f' xs -> map g xs = map g' xs.
Proof.
  intros each transfer. induction each as [|x property xs tail IH]; [reflexivity|].
  cbn [map]. intros [= head rest]. f_equal; auto.
Qed.

Local Lemma compare_terms f f' g g' ts :
  list_all tm tm_comparison ts -> preserves_images f f' g g' ->
  map (sub f) ts = map (sub f') ts -> map (sub g) ts = map (sub g') ts.
Proof.
  intros each keeps. eapply compare_map; [exact each|].
  intros t at_t. exact (at_t f f' g g' keeps).
Qed.

Local Lemma compare_faces f f' g g' bs :
  list_all (tm * tm) (fun b => prod_all tm tm_comparison tm tm_comparison b) bs ->
  preserves_images f f' g g' ->
  map (fun b => (sub f (fst b), sub f (snd b))) bs =
    map (fun b => (sub f' (fst b), sub f' (snd b))) bs ->
  map (fun b => (sub g (fst b), sub g (snd b))) bs =
    map (fun b => (sub g' (fst b), sub g' (snd b))) bs.
Proof.
  intros each keeps. induction each as [|b both bs tail IH]; [reflexivity|].
  destruct both as [t left u right]. cbn [map fst snd].
  intros [= first second rest]. f_equal; [f_equal; eauto|now apply IH].
Qed.

Lemma compare_signature d es :
  list_all entry entry_comparison es -> sg_comparison (Sg d es).
Proof.
  intros each. induction each as [|e local es rest IH]; [intros f f' g g' _ _; reflexivity|].
  intros f f' g g' keeps equal.
  change (Sg d (sub_entry (up_sub (total entry_size es) f) e :: entries (sub_sg f (Sg d es))) =
    Sg d (sub_entry (up_sub (total entry_size es) f') e :: entries (sub_sg f' (Sg d es)))) in equal.
  injection equal as head tail.
  change (Sg d (sub_entry (up_sub (total entry_size es) g) e :: entries (sub_sg g (Sg d es))) =
    Sg d (sub_entry (up_sub (total entry_size es) g') e :: entries (sub_sg g' (Sg d es)))).
  rewrite (local _ _ _ _ (up_preserves_images f f' g g' _ keeps) head), (IH f f' g g' keeps).
  - reflexivity.
  - change (Sg d (entries (sub_sg f (Sg d es))) = Sg d (entries (sub_sg f' (Sg d es)))).
    f_equal. exact tail.
Qed.

Local Notation sub_faces f bs :=
  (map (fun b => (sub f (fst b), sub f (snd b))) bs).

Local Lemma compare_constructor_fields {A B} (build : A -> B)
    (injective : forall x y, build x = build y -> x = y) x x' y y' :
  (x = x' -> y = y') -> build x = build x' -> build y = build y'.
Proof.
  intros transfer same. exact (f_equal build (transfer (injective _ _ same))).
Qed.

Local Lemma compare_pair_fields {A B} {a a' b b' : A} {c c' d d' : B} :
  (a = a' -> b = b') -> (c = c' -> d = d') ->
  (a, c) = (a', c') -> (b, d) = (b', d').
Proof.
  intros first second same. injection same as left right.
  now rewrite (first left), (second right).
Qed.

(* [build] reconstructs the constructor from [fields] after substitution.
   Prove injectivity on variable tuples to keep recursive substitutions folded. *)
Ltac compare_substituted_constructor build fields :=
  change (forall f f' g g', preserves_images f f' g g' ->
    build (fields f) = build (fields f') -> build (fields g) = build (fields g'));
  let f := fresh "f" in let f' := fresh "f'" in
  let g := fresh "g" in let g' := fresh "g'" in let keeps := fresh "keeps" in
  intros f f' g g' keeps;
  refine (compare_constructor_fields build _ (fields f) (fields f') (fields g) (fields g') _);
  [ let same := fresh "same" in
    intros ? ?;
    repeat match goal with x : (_ * _)%type |- _ => destruct x end;
    cbv beta iota; intros same; injection same; intros; subst; reflexivity
  | cbv beta; repeat apply compare_pair_fields;
    first [
      solve [eauto 3 using up_preserves_images with nocore] |
      solve [eapply compare_terms; try eapply up_preserves_images; eassumption] |
      solve [eapply compare_faces; eassumption] ] ].

Lemma compare_eq_telescope :
  forall (left : bool) (g : nat) (A : ty),
  ty_comparison A -> forall u : tm, tm_comparison u -> tel_comparison (ePt left g A u).
Proof.
  intros left gap A at_A u at_u.
  compare_substituted_constructor (fun '(A', u') => ePt left gap A' u')
    (fun f => (sub_ty f A, sub f u)).
Qed.

Lemma compare_lift_telescope :
  forall S : sg,
  sg_comparison S ->
  forall s : list tm, list_all tm tm_comparison s -> tel_comparison (eLift S s).
Proof.
  intros S at_S s at_s.
  compare_substituted_constructor (fun '(S', s') => eLift S' s')
    (fun f => (sub_sg f S, sub_args f s)).
Qed.

Lemma compare_morphism_telescope :
  forall S : sg,
  sg_comparison S ->
  forall s : list tm, list_all tm tm_comparison s -> tel_comparison (eMor S s).
Proof.
  intros S at_S s at_s.
  compare_substituted_constructor (fun '(S', s') => eMor S' s')
    (fun f => (sub_sg f S, sub_args f s)).
Qed.

Lemma compare_arrow_telescope :
  forall Xs : list tm,
  list_all tm tm_comparison Xs ->
  forall Ys : list tm,
  list_all tm tm_comparison Ys ->
  forall A : tm,
  tm_comparison A ->
  forall bs : list (tm * tm),
  list_all (tm * tm) (prod_all tm tm_comparison tm tm_comparison) bs ->
  forall p : tm,
  tm_comparison p ->
  forall q : tm,
  tm_comparison q -> forall r : tm, tm_comparison r -> tel_comparison (eArr Xs Ys A bs p q r).
Proof.
  intros Xs at_Xs Ys at_Ys A at_A bs at_bs p at_p q at_q r at_r.
  compare_substituted_constructor
    (fun '(Xs', Ys', A', bs', p', q', r') => eArr Xs' Ys' A' bs' p' q' r')
    (fun f => (sub_args f Xs, sub_args f Ys, sub f A, sub_faces f bs, sub f p, sub f q, sub f r)).
Qed.

Lemma compare_residual_telescope :
  forall (left : bool) (A : tm),
  tm_comparison A ->
  forall C : tm,
  tm_comparison C ->
  forall Ws : list tm,
  list_all tm tm_comparison Ws ->
  forall t : tm, tm_comparison t -> tel_comparison (eRes left A C Ws t).
Proof.
  intros left A at_A C at_C Ws at_Ws t at_t.
  compare_substituted_constructor (fun '(A', C', Ws', t') => eRes left A' C' Ws' t')
    (fun f => (sub f A, sub f C, sub_args f Ws, sub f t)).
Qed.

Lemma compare_projection :
  forall B : tm, tm_comparison B -> entry_comparison (proj B).
Proof.
  intros B at_B.
  compare_substituted_constructor proj (fun f => sub f B).
Qed.

Lemma compare_field :
  forall A : ty,
  ty_comparison A -> forall r : list (option nat), entry_comparison (field A r).
Proof.
  intros A at_A r.
  compare_substituted_constructor (fun A' => field A' r)
    (fun f => sub_ty f A).
Qed.

Lemma compare_cell_over_object :
  forall w : tm, tm_comparison w -> entry_comparison (over w).
Proof.
  intros w at_w.
  compare_substituted_constructor over (fun f => sub f w).
Qed.

Lemma compare_value_over :
  forall w : value,
  value_comparison w -> forall r : option nat, entry_comparison (over_value w r).
Proof.
  intros w at_w r.
  compare_substituted_constructor (fun w' => over_value w' r)
    (fun f => sub_value f w).
Qed.

Lemma compare_cell_over :
  forall w : tm,
  tm_comparison w ->
  forall c : tm,
  tm_comparison c ->
  forall i : list tm,
  list_all tm tm_comparison i ->
  forall r : option nat, entry_comparison (over_cell w c i r).
Proof.
  intros w at_w c at_c i at_i r.
  compare_substituted_constructor (fun '(w', c', i') => over_cell w' c' i' r)
    (fun f => (sub f w, sub f c, sub_args f i)).
Qed.

Lemma compare_family_cell :
  forall (k : kind) (F : value),
  value_comparison F ->
  forall G : value,
  value_comparison G ->
  forall (r : option nat) (bs : list (tm * tm)),
  list_all (tm * tm) (prod_all tm tm_comparison tm tm_comparison) bs ->
  entry_comparison (star_cell k F G r bs).
Proof.
  intros k F at_F G at_G r bs at_bs.
  compare_substituted_constructor (fun '(F', G', bs') => star_cell k F' G' r bs')
    (fun f => (sub_value f F, sub_value f G, sub_faces f bs)).
Qed.

Lemma compare_initial_value_over :
  forall w : value,
  value_comparison w -> forall r : option nat, entry_comparison (over_value_first w r).
Proof.
  intros w at_w r.
  compare_substituted_constructor (fun w' => over_value_first w' r)
    (fun f => sub_value f w).
Qed.

Lemma compare_initial_cell_over :
  forall w : tm,
  tm_comparison w -> forall r : option nat, entry_comparison (over_cell_first w r).
Proof.
  intros w at_w r.
  compare_substituted_constructor (fun w' => over_cell_first w' r)
    (fun f => sub f w).
Qed.

Lemma compare_initial_family_cell :
  forall F : value,
  value_comparison F ->
  forall G : value,
  value_comparison G ->
  forall (r : option nat) (bs : list (tm * tm)),
  list_all (tm * tm) (prod_all tm tm_comparison tm tm_comparison) bs ->
  entry_comparison (star_cell_first F G r bs).
Proof.
  intros F at_F G at_G r bs at_bs.
  compare_substituted_constructor (fun '(F', G', bs') => star_cell_first F' G' r bs')
    (fun f => (sub_value f F, sub_value f G, sub_faces f bs)).
Qed.
