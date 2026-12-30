(* Reflection for equality contraction and preservation of the remaining names. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists Equality PastingChecks Substitution.
From CaTTExp.Facts Require RenamingSyntax.
From Stdlib Require Import Lia.
Import ListNotations.

Local Lemma misses_b_spec y u : misses_b y u = true <-> misses y u.
Proof.
  unfold misses_b, misses. rewrite andb_true_r, eqtm_eq. split.
  - intros H. now exists (ren (drop_var y) u).
  - intros [original <-].
    rewrite (ren_ren (skip y) (drop_var y) (fun n => n)), RenamingSyntax.ren_tm_id; [reflexivity|].
    intro n. unfold skip, drop_var.
    destruct (n <? y) eqn:before.
    + apply Nat.ltb_lt in before.
      assert ((n <=? y) = true) by (apply Nat.leb_le; lia).
      now rewrite H.
    + apply Nat.ltb_ge in before.
      assert ((S n <=? y) = false) by (apply Nat.leb_gt; lia).
      rewrite H. lia.
Qed.

Local Lemma prefer_later_spec u y :
  (match u with var z => y <? z | _ => true end) = true <->
  forall z, u = var z -> y < z.
Proof.
  destruct u; try solve [split; [discriminate | reflexivity]].
  rewrite Nat.ltb_lt. split; [intro earlier; now injection 1 as <-|].
  intro ordered. now apply ordered.
Qed.

Local Lemma fold_max_bound {A} (f : A -> nat) xs x :
  In x xs -> f x <= fold_right (fun y n => Nat.max (f y) n) 0 xs.
Proof.
  induction xs as [|y xs IH]; cbn; [contradiction|].
  intros [<- | inside].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans; [now apply IH | apply Nat.le_max_r].
Qed.

Local Lemma fold_max_upper {A} (f : A -> nat) xs n :
  (forall x, In x xs -> f x <= n) ->
  fold_right (fun y m => Nat.max (f y) m) 0 xs <= n.
Proof.
  induction xs as [|x xs IH]; cbn; [lia|].
  intro upper. apply Nat.max_lub; [apply upper; now left|].
  apply IH. intros y inside. apply upper. now right.
Qed.

Local Lemma contraction_equations_spec D st c A :
  In (c, A) (contraction_equations D st) <->
  In c (rest st) /\ now D st c = A /\ is_eq A.
Proof.
  unfold contraction_equations. rewrite filter_In, in_map_iff.
  assert (equality :
    (match A with cell Eq _ _ _ _ => true | _ => false end) = true <-> is_eq A).
  { destruct A as [| |[|]]; cbn [is_eq]; intuition discriminate. }
  cbn [snd]. rewrite equality. split.
  - intros ((x & at_x & present) & eq). inversion at_x; subst. now repeat split.
  - intros (present & at_c & eq). split; [exists c; now rewrite at_c|exact eq].
Qed.

Local Lemma maximal_contraction_equations_spec D st c A :
  In (c, A) (maximal_contraction_equations D st) <->
  In c (rest st) /\ now D st c = A /\ is_eq A /\
  (forall c', In c' (rest st) -> is_eq (now D st c') ->
    contraction_dimension (now D st c') <= contraction_dimension A).
Proof.
  unfold maximal_contraction_equations. rewrite filter_In, Nat.eqb_eq. cbn [snd].
  split.
  - intros [present height]. apply contraction_equations_spec in present as (inside & declared & equal).
    repeat split; try assumption.
    intros c' inside' equal'. rewrite height.
    apply (fold_max_bound (fun p => contraction_dimension (snd p)) _
      (c', now D st c')).
    apply contraction_equations_spec. now repeat split.
  - intros (inside & declared & equal & maximal). split.
    + apply contraction_equations_spec. now repeat split.
    + apply Nat.le_antisymm.
      * apply (fold_max_bound (fun p => contraction_dimension (snd p)) _ (c, A)).
        apply contraction_equations_spec. now repeat split.
      * apply fold_max_upper. intros [c' A'] present. cbn [snd].
        apply contraction_equations_spec in present as (inside' & <- & equal').
        now apply maximal.
Qed.

Local Lemma contract_endpoint_sound D st c g B l r endpoint u out :
  In c (rest st) -> now D st c = cell Eq g B l r ->
  (l = u /\ r = endpoint) \/ (l = endpoint /\ r = u) ->
  (forall c', In c' (rest st) -> is_eq (now D st c') ->
    contraction_dimension (now D st c') <= contraction_dimension (now D st c)) ->
  contract_endpoint st c g B endpoint u = Some out -> step D st out.
Proof.
  intros inside declared orientation maximal found.
  destruct endpoint as [y| | | | | | | | |]; cbn [contract_endpoint] in found; try discriminate.
  destruct (_ && _ && _) eqn:good in found; [|discriminate].
  injection found as <-. rewrite !andb_true_iff, mem_true_iff, misses_b_spec, prefer_later_spec in good.
  destruct good as [[available fresh] ordered].
  now apply (step_at D st c y u g B l r).
Qed.

Local Lemma contract_endpoint_complete st c y u g B :
  In y (rest st) -> misses y u -> (forall z, u = var z -> y < z) ->
  contract_endpoint st c g B (var y) u = Some
    (State (fun x => sub (fun n => if n =? y then u else
      if n =? c then refl_at g B u else var n) (kappa st x)) (without c y (rest st))).
Proof.
  intros available fresh ordered. cbn [contract_endpoint].
  apply mem_true_iff in available; apply misses_b_spec in fresh; apply prefer_later_spec in ordered.
  now rewrite available, fresh, ordered.
Qed.

Local Lemma option_singleton_spec {A} (o : option A) x :
  In x (match o with Some y => [y] | None => [] end) <-> o = Some x.
Proof. destruct o; cbn; intuition congruence. Qed.

Theorem contraction_steps_spec D st out :
  In out (contraction_steps D st) <-> step D st out.
Proof.
  unfold contraction_steps. rewrite in_flat_map. split.
  - intros ([c A] & listed & chosen).
    apply maximal_contraction_equations_spec in listed as (inside & declared & equal & maximal).
    destruct A as [| |[|] g B l r]; try contradiction.
    apply in_app_or in chosen as [chosen|chosen];
      apply option_singleton_spec in chosen;
      eapply contract_endpoint_sound; try exact chosen; try eassumption;
      [now left|now rewrite declared|now right|now rewrite declared].
  - destruct 1 as [st c y u g B l r inside available declared orientation fresh maximal ordered].
    exists (c, cell Eq g B l r). split.
    + apply maximal_contraction_equations_spec. repeat split; try assumption.
      now rewrite <- declared.
    + apply in_or_app. destruct orientation as [[-> ->]|[-> ->]]; [left|right];
        apply option_singleton_spec, contract_endpoint_complete; assumption.
Qed.

Theorem try_step_first D st : try_step D st = hd_error (contraction_steps D st).
Proof.
  unfold try_step, contraction_steps. generalize (maximal_contraction_equations D st) as candidates.
  induction candidates as [|[c A] candidates IH]; cbn [fold_right flat_map]; [reflexivity|].
  destruct A as [| |[|] g B l r]; try exact IH.
  destruct (contract_endpoint st c g B r l) as [out|]; [reflexivity|].
  destruct (contract_endpoint st c g B l r) as [out|]; [reflexivity|exact IH].
Qed.

Lemma try_step_sound D st st' : try_step D st = Some st' -> step D st st'.
Proof.
  rewrite try_step_first. intros found. apply contraction_steps_spec.
  destruct (contraction_steps D st) as [|out remaining]; [discriminate|].
  now inversion found; left.
Qed.

Local Lemma no_equalities_b_spec D st :
  no_equalities_b D st = true <-> forall x, In x (rest st) -> ~ is_eq (now D st x).
Proof.
  unfold no_equalities_b. rewrite forallb_forall.
  split; intros tested x inside; specialize (tested x inside);
    destruct (now D st x) as [| |[|]]; cbn [is_eq] in *; intuition discriminate.
Qed.

Local Lemma run_ct_sound fuel D st out : run_ct fuel D st = Some out ->
  steps D st out /\ forall x, In x (rest out) -> ~ is_eq (now D out x).
Proof.
  revert st. induction fuel as [|fuel IH]; intros st accepted; cbn [run_ct] in accepted;
    [discriminate|].
  destruct (try_step D st) as [st'|] eqn:next.
  - apply IH in accepted as [tail exhausted].
    split; [eapply steps_one; [exact (try_step_sound _ _ _ next) | exact tail] | exact exhausted].
  - destruct (no_equalities_b D st) eqn:exhausted; [|discriminate].
    injection accepted as <-. split; [constructor | now apply no_equalities_b_spec].
Qed.

Theorem contract_sound D st : contract D = Some st -> contracts D st.
Proof. unfold contract, contracts. apply run_ct_sound. Qed.

Local Lemma step_shortens_rest D st out : step D st out ->
  length (rest out) < length (rest st).
Proof.
  destruct 1 as [st c y u g B l r inside _ _ _ _ _ _].
  cbn [rest]. unfold without.
  destruct (in_split _ _ inside) as (before & after & names).
  rewrite names, filter_app, !length_app. cbn [filter].
  rewrite Nat.eqb_refl. cbn [orb negb length].
  pose proof (filter_length_le (fun x => negb ((x =? c) || (x =? y))) before).
  pose proof (filter_length_le (fun x => negb ((x =? c) || (x =? y))) after).
  lia.
Qed.

Local Lemma step_has_equality D st out : step D st out -> no_equalities_b D st = false.
Proof.
  destruct 1 as [st c y u g B l r inside _ equal _ _ _ _].
  destruct (no_equalities_b D st) eqn:finished; [|reflexivity].
  pose proof (Logic.proj1 (no_equalities_b_spec D st) finished c inside) as absent.
  exfalso. apply absent. rewrite equal. exact I.
Qed.

Local Lemma run_ct_all_sound fuel D st out :
  In out (run_ct_all fuel D st) ->
  steps D st out /\ forall x, In x (rest out) -> ~ is_eq (now D out x).
Proof.
  revert st. induction fuel as [|fuel IH]; intros st listed; cbn [run_ct_all] in listed;
    [contradiction|].
  destruct (no_equalities_b D st) eqn:finished.
  - destruct listed as [<-|[]]. split; [constructor|now apply no_equalities_b_spec].
  - apply in_flat_map in listed as (next & picked & listed).
    apply contraction_steps_spec in picked. apply IH in listed as [later final].
    split; [eapply steps_one; [exact picked|exact later] | exact final].
Qed.

Local Lemma run_ct_all_complete fuel D st out :
  length (rest st) < fuel -> steps D st out ->
  (forall x, In x (rest out) -> ~ is_eq (now D out x)) ->
  In out (run_ct_all fuel D st).
Proof.
  revert st out. induction fuel as [|fuel IH]; intros st out bound path finished; [lia|].
  destruct path as [st|st next out first later]; cbn [run_ct_all].
  - rewrite (Logic.proj2 (no_equalities_b_spec D st) finished). now left.
  - rewrite (step_has_equality D st next first). apply in_flat_map. exists next. split.
    + now apply contraction_steps_spec.
    + apply IH; try assumption. pose proof (step_shortens_rest D st next first). lia.
Qed.

Theorem contract_all_spec D st : In st (contract_all D) <-> contracts D st.
Proof.
  unfold contract_all, contracts. split.
  - apply run_ct_all_sound.
  - intros [trace final]. apply run_ct_all_complete; [|exact trace|exact final].
    cbn [rest]. rewrite length_seq. lia.
Qed.

Lemma steps_rest D st st' : steps D st st' ->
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

Theorem ct_all_sound D st : In st (ct_all D) -> ct D st.
Proof.
  unfold ct_all. rewrite filter_In, contract_all_spec.
  intros [contracted pasted]. split; [exact contracted | now apply is_pasting_sound].
Qed.

Theorem ct_all_spec
    (pasting_complete : forall D xs, NoDup xs -> pasting D xs -> pasting_b D xs = true)
    D st : In st (ct_all D) <-> ct D st.
Proof.
  split; [apply ct_all_sound|].
  unfold ct_all. rewrite filter_In, contract_all_spec.
  intros [contracted pasted]. split; [exact contracted|].
  apply pasting_complete; [now apply contracts_rest_nodup in contracted|exact pasted].
Qed.
