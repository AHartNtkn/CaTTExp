(* Soundness of contracting equality cells and preservation of the remaining names. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists Equality.

Local Lemma misses_b_sound y u : misses_b y u = true -> misses y u.
Proof.
  unfold misses_b, misses. rewrite andb_true_r.
  intros H. exists (ren (drop_var y) u). now apply eqtm_eq.
Qed.

Local Lemma prefer_later u y :
  (match u with var z => y <? z | _ => true end) = true ->
  forall z, u = var z -> y < z.
Proof. intros H z ->. now apply Nat.ltb_lt. Qed.

Local Lemma fold_max_bound {A} (f : A -> nat) xs x :
  In x xs -> f x <= fold_right (fun y n => Nat.max (f y) n) 0 xs.
Proof.
  induction xs as [|y xs IH]; cbn; [contradiction|].
  intros [<- | inside].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans; [now apply IH | apply Nat.le_max_r].
Qed.

Local Lemma fold_right_some {A B} (f : A -> option B -> option B) (P : B -> Prop) xs :
  (forall x r y, In x xs -> f x r = Some y -> r = Some y \/ P y) ->
  forall y, fold_right f None xs = Some y -> P y.
Proof.
  intros choose. induction xs as [|x xs IH]; cbn; [discriminate|].
  intros y H. destruct (choose x _ y (or_introl eq_refl) H) as [later | picked].
  - apply IH; [|exact later]. intros x' r z inside. apply choose. now right.
  - exact picked.
Qed.

Local Lemma checked_step D st c y u g B l r :
  In c (rest st) ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  (forall c', In c' (rest st) -> is_eq (now D st c') ->
    contraction_dimension (now D st c') <= contraction_dimension (now D st c)) ->
  (mem y (rest st) && misses_b y u && match u with var z => y <? z | _ => true end) = true ->
  step D st (State
    (fun x => sub (fun n => if n =? y then u else if n =? c then refl_at g B u else var n) (kappa st x))
    (without c y (rest st))).
Proof.
  intros carrier declaration orientation maximal accepted.
  repeat rewrite andb_true_iff in accepted. destruct accepted as [[inside absent] ordered].
  eapply step_at with (l := l) (r := r); try eassumption.
  - now apply mem_true_iff.
  - now apply misses_b_sound.
  - now apply prefer_later.
Qed.

Lemma try_step_sound D st st' : try_step D st = Some st' -> step D st st'.
Proof.
  unfold try_step. cbn beta zeta.
  set (tested := map (fun x => (x, now D st x)) (rest st)).
  set (eqs := filter (fun p => match snd p with cell Eq _ _ _ _ => true | _ => false end) tested).
  set (top := fold_right (fun p n => Nat.max (contraction_dimension (snd p)) n) 0 eqs).
  intros H. eapply fold_right_some with (P := step D st); [|exact H].
  intros [c A] fallback out candidate chosen.
  assert (present : In c (rest st) /\ now D st c = A).
  { apply filter_In in candidate as [inside _].
    apply in_map_iff in inside as (x & equation & present).
    now inversion equation; subst. }
  destruct present as [inside declaration].
  destruct A as [|Xs Z|[|] g B l r]; try (now left).
  cbn [snd] in chosen.
  destruct (contraction_dimension (cell Eq g B l r) =? top) eqn:height; [|now left].
  apply Nat.eqb_eq in height.
  assert (maximal : forall c', In c' (rest st) -> is_eq (now D st c') ->
    contraction_dimension (now D st c') <= contraction_dimension (now D st c)).
  { intros c' occurs equal. rewrite declaration, height.
    apply (fold_max_bound (fun p => contraction_dimension (snd p)) eqs (c', now D st c')).
    apply filter_In. split.
    - apply in_map_iff. now exists c'.
    - cbn [snd]. destruct (now D st c') as [| |[|]]; cbn in equal; try contradiction; reflexivity. }
  destruct r as [y| | | | | | | | |].
  1: lazymatch type of chosen with
     | (if ?test then _ else _) = _ =>
       destruct test eqn:valid;
         [right; injection chosen as <-;
          eapply checked_step;
            [exact inside | exact declaration | now left | exact maximal | exact valid]|]
     end.
  all: destruct l as [z| | | | | | | | |]; try (now left).
  all: lazymatch type of chosen with
       | (if ?test then _ else _) = _ => destruct test eqn:valid_fallback; [|now left]
       end.
  all: right; injection chosen as <-;
    eapply checked_step; [exact inside | exact declaration | now right | exact maximal | exact valid_fallback].
Qed.

Local Lemma no_eq_test_sound D st :
  forallb (fun x => match now D st x with cell Eq _ _ _ _ => false | _ => true end)
    (rest st) = true ->
  forall x, In x (rest st) -> ~ is_eq (now D st x).
Proof.
  rewrite forallb_forall. intros accepted x inside.
  specialize (accepted x inside).
  destruct (now D st x) as [| |[|]]; cbn in *; tauto || discriminate.
Qed.

Local Lemma run_ct_sound fuel D st out : run_ct fuel D st = Some out ->
  steps D st out /\ forall x, In x (rest out) -> ~ is_eq (now D out x).
Proof.
  revert st. induction fuel as [|fuel IH]; intros st accepted; cbn [run_ct] in accepted;
    [discriminate|].
  destruct (try_step D st) as [st'|] eqn:next.
  - apply IH in accepted as [tail exhausted].
    split; [eapply steps_one; [exact (try_step_sound _ _ _ next) | exact tail] | exact exhausted].
  - destruct (forallb _ _) eqn:exhausted; [|discriminate].
    injection accepted as <-. split; [constructor | now apply no_eq_test_sound].
Qed.

Theorem contract_sound D st : contract D = Some st -> contracts D st.
Proof. unfold contract, contracts. apply run_ct_sound. Qed.

Local Lemma steps_rest D st st' : steps D st st' ->
  NoDup (rest st) -> NoDup (rest st') /\ incl (rest st') (rest st).
Proof.
  intros chain. induction chain as [st|st st' st'' next later IH].
  - intros distinct. split; [exact distinct | apply incl_refl].
  - intros distinct. assert (kept : NoDup (rest st') /\ incl (rest st') (rest st)).
    { inversion next; subst. cbn [rest]. unfold without. split.
      - now apply NoDup_filter.
      - intros x occurs. now apply filter_In in occurs as [occurs _]. }
    destruct kept as [next_distinct next_names].
    destruct (IH next_distinct) as [out_distinct out_names].
    split; [exact out_distinct | eapply incl_tran; eassumption].
Qed.

Lemma contracts_rest_nodup D st : contracts D st -> NoDup (rest st).
Proof.
  intros [chain _].
  now apply steps_rest in chain as [distinct _]; [|apply seq_NoDup].
Qed.

Lemma contracts_rest_in_range D st : contracts D st ->
  forall x, In x (rest st) -> x < length D.
Proof.
  intros [chain _] x inside.
  apply steps_rest in chain as [_ subset]; [|apply seq_NoDup].
  apply subset in inside. apply in_seq in inside as [_ bound]. exact bound.
Qed.

Theorem contract_rest_nodup D st : contract D = Some st -> NoDup (rest st).
Proof. intros H. now apply (contracts_rest_nodup D), contract_sound. Qed.

Theorem contract_rest_in_range D st : contract D = Some st ->
  forall x, In x (rest st) -> x < length D.
Proof. intros H. now apply contracts_rest_in_range, contract_sound. Qed.
