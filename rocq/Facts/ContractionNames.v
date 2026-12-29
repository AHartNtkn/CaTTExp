(* The surviving names of a contraction are its fixed variables. A step can
   send a variable to another variable only towards an earlier declaration. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ContractionFactoring ContractionTrace Substitution SubstitutionFixed.

Local Definition replacement c y u g B n :=
  if n =? y then u else if n =? c then refl_at g B u else var n.

Local Lemma variable_before_substitution f t j :
  sub f t = var j -> exists i, t = var i /\ f i = var j.
Proof.
  destruct t; cbn [sub tr_tm]; try discriminate.
  intros image. now exists n.
Qed.

Local Lemma replace_variable c y u g B i j :
  (forall z, u = var z -> y < z) ->
  replacement c y u g B i = var j ->
  i <= j /\ (i = j -> i <> c /\ i <> y).
Proof.
  intros earlier. unfold replacement.
  destruct (i =? y) eqn:at_y.
  - apply Nat.eqb_eq in at_y. subst i.
    intros image. specialize (earlier j image). lia.
  - apply Nat.eqb_neq in at_y.
    destruct (i =? c) eqn:at_c.
    + unfold refl_at, refl, over_generic, gencoh. discriminate.
    + apply Nat.eqb_neq in at_c. intros [= <-]. auto.
Qed.

Local Lemma remain_after c y names i :
  In i (without c y names) <-> In i names /\ i <> c /\ i <> y.
Proof.
  unfold without. rewrite filter_In, negb_true_iff, orb_false_iff, !Nat.eqb_neq.
  reflexivity.
Qed.

Local Lemma step_growing D st out :
  step D st out ->
  (forall i j, kappa st i = var j -> i <= j) ->
  forall i j, kappa out i = var j -> i <= j.
Proof.
  intros next grows i j image.
  inversion next as [s c y u g B l r _ _ _ _ _ _ earlier]; subst s out.
  change (sub (replacement c y u g B) (kappa st i) = var j) in image.
  apply variable_before_substitution in image as (k & previous & image).
  apply (replace_variable c y u g B k j earlier) in image as [up _].
  specialize (grows _ _ previous). lia.
Qed.

Local Lemma step_keeps D n st out :
  step D st out ->
  (forall i j, kappa st i = var j -> i <= j) ->
  (forall i, i < n -> (In i (rest st) <-> kappa st i = var i)) ->
  forall i, i < n -> (In i (rest out) <-> kappa out i = var i).
Proof.
  intros next grows keeps i inside.
  inversion next as [s c y u g B l r _ _ _ _ _ _ earlier]; subst s out.
  cbn [rest kappa]. rewrite remain_after.
  change (In i (rest st) /\ i <> c /\ i <> y <->
    sub (replacement c y u g B) (kappa st i) = var i).
  split.
  - intros [kept [not_c not_y]]. apply keeps in kept; [|exact inside].
    unfold sub. rewrite kept. change (replacement c y u g B i = var i).
    unfold replacement. now rewrite (proj2 (Nat.eqb_neq _ _) not_y), (proj2 (Nat.eqb_neq _ _) not_c).
  - intros fixed. apply variable_before_substitution in fixed as (j & read & image).
    apply (replace_variable c y u g B j i earlier) in image as [up untouched].
    specialize (grows _ _ read). replace j with i in * by lia.
    split; [now apply keeps|now apply untouched].
Qed.

Lemma contraction_names D st :
  steps D (State var (seq 0 (length D))) st ->
  (forall i j, kappa st i = var j -> i <= j) /\
  (forall i, i < length D -> (In i (rest st) <-> kappa st i = var i)).
Proof.
  intros run.
  assert (preserved : forall start finish, steps D start finish ->
    ((forall i j, kappa start i = var j -> i <= j) /\
     (forall i, i < length D -> (In i (rest start) <-> kappa start i = var i))) ->
    (forall i j, kappa finish i = var j -> i <= j) /\
    (forall i, i < length D -> (In i (rest finish) <-> kappa finish i = var i))).
  { intros start finish chain.
    induction chain as [s|s middle finish next tail IH]; [trivial|].
    intros [grows keeps]. apply IH. split;
      [eapply step_growing|eapply step_keeps]; eassumption. }
  apply (preserved _ _ run). cbn [kappa rest]. split.
  - intros i j [= <-]. lia.
  - intros i inside. rewrite in_seq. split; [reflexivity|intros _; lia].
Qed.

Local Lemma remaining_names_filter D start finish :
  steps D start finish -> exists keep, rest finish = filter keep (rest start).
Proof.
  intros run. induction run as [s | s middle finish next tail [keep kept]].
  - exists (fun _ => true). symmetry. apply filter_true.
  - rewrite kept. inversion next as [source c y u g B l r]; subst source middle.
    cbn [rest]. unfold without.
    exists (fun x => negb ((x =? c) || (x =? y)) && keep x).
    generalize (rest s) as names. clear - keep c y.
    induction names as [|i names IH]; [reflexivity|].
    cbn [filter]. destruct (negb ((i =? c) || (i =? y))) eqn:available; cbn [filter andb].
    + destruct (keep i); now rewrite IH.
    + exact IH.
Qed.

Local Lemma filters_same {A} (p q : A -> bool) xs :
  (forall x, In x (filter p xs) <-> In x (filter q xs)) ->
  filter p xs = filter q xs.
Proof.
  intros same. apply filter_ext_in. intros x inside.
  specialize (same x). rewrite !filter_In in same.
  assert (tests : p x = true <-> q x = true) by tauto.
  destruct (p x), (q x); intuition discriminate.
Qed.

Theorem mutually_factoring_contractions_keep_names D s t :
  contracts D s -> contracts D t ->
  (forall i, i < length D -> sub (kappa t) (kappa s i) = kappa t i) ->
  (forall i, i < length D -> sub (kappa s) (kappa t i) = kappa s i) ->
  rest s = rest t.
Proof.
  intros [run_s _] [run_t _] st ts.
  destruct (contraction_names D s run_s) as [up_s fixed_s].
  destruct (contraction_names D t run_t) as [up_t fixed_t].
  assert (fixed_transfer : forall f g, (forall i j, kappa f i = var j -> i <= j) ->
      (forall i j, kappa g i = var j -> i <= j) ->
      (forall i, i < length D -> sub (kappa g) (kappa f i) = kappa g i) ->
      forall i, i < length D -> kappa g i = var i -> kappa f i = var i).
  { intros f g up_f up_g factors i bound fixed.
    specialize (factors i bound). rewrite fixed in factors.
    apply variable_before_substitution in factors as (j & forward & back).
    apply up_f in forward as move. apply up_g in back as move_back.
    now replace j with i in forward by lia. }
  destruct (remaining_names_filter D _ _ run_s) as [keep_s names_s].
  destruct (remaining_names_filter D _ _ run_t) as [keep_t names_t].
  cbn [rest] in names_s, names_t.
  rewrite names_s, names_t. apply filters_same. intros i.
  rewrite <- names_s, <- names_t.
  destruct (Nat.lt_ge_cases i (length D)) as [in_range | out_of_range].
  - rewrite (fixed_s i in_range), (fixed_t i in_range). split.
    + exact (fixed_transfer t s up_t up_s ts i in_range).
    + exact (fixed_transfer s t up_s up_t st i in_range).
  - rewrite names_s, names_t, !filter_In, in_seq. lia.
Qed.

Theorem mutually_factoring_contractions_agree D s t :
  contracts D s -> contracts D t ->
  (forall i, i < length D -> sub (kappa t) (kappa s i) = kappa t i) ->
  (forall i, i < length D -> sub (kappa s) (kappa t i) = kappa s i) ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros run_s run_t st ts. split.
  - eapply mutually_factoring_contractions_keep_names; eassumption.
  - destruct run_s as [run_s _], run_t as [run_t _].
    destruct (contraction_names D s run_s) as [up_s _].
    destruct (contraction_names D t run_t) as [up_t _].
    intros i inside. rewrite <- (st i inside). symmetry.
    eapply substitution_preserves_fixed with (f := compose_sub (kappa t) (kappa s)).
    + intros j fixed. unfold compose_sub in fixed.
      apply variable_before_substitution in fixed as (k & forward & back).
      apply up_t in forward as move. apply up_s in back as move_back.
      now replace k with j in forward by lia.
    + rewrite <- (sub_tm_comp _ _ _ (compose_sub (kappa t) (kappa s))) by reflexivity.
      now rewrite st, ts.
Qed.

Corollary contractions_agree_when_traces_are_solved D s t
    (run_s : steps D (State var (seq 0 (length D))) s)
    (run_t : steps D (State var (seq 0 (length D))) t) cs ct :
  contracts D s -> contracts D t ->
  contraction_cells D _ _ run_s cs -> contraction_cells D _ _ run_t ct ->
  Forall (solves_equality D (kappa t)) cs ->
  Forall (solves_equality D (kappa s)) ct ->
  rest s = rest t /\ forall i, i < length D -> kappa s i = kappa t i.
Proof.
  intros ends_s ends_t trace_s trace_t solved_s solved_t.
  apply (mutually_factoring_contractions_agree D s t ends_s ends_t).
  - intros i _. exact (contraction_factors D _ s run_s cs trace_s (kappa t) (fun _ => eq_refl) solved_s i).
  - intros i _. exact (contraction_factors D _ t run_t ct trace_t (kappa s) (fun _ => eq_refl) solved_t i).
Qed.
