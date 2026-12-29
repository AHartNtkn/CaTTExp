(* Finite support of raw syntax, tested by replacing a name with a closed term. *)
From CaTTExp.Kernel Require Import Coherence Scope.
From CaTTExp.Facts Require Import Equality FiniteSubstitution RenamingSyntax Substitution SubstitutionFixed SubstitutionFixedConstructors.

Local Definition marker := coh [] star [].
Definition omit_name x i := if i =? x then marker else var i.
Local Definition omit_list (xs : list nat) i :=
  if existsb (Nat.eqb i) xs then marker else var i.
Local Definition retain (keep : nat -> bool) i := if keep i then var i else marker.

Definition tm_names n t := filter (fun x => negb (eqtm (sub (omit_name x) t) t)) (seq 0 n).
Definition ty_names n A := filter (fun x => negb (eqty (sub_ty (omit_name x) A) A)) (seq 0 n).

Local Lemma omit_list_cons x xs i :
  sub (omit_list xs) (omit_name x i) = omit_list (x :: xs) i.
Proof.
  unfold omit_name, omit_list. cbn [existsb]. now destruct (i =? x).
Qed.

Local Lemma list_of_omissions_fixes {E} (act : (nat -> tm) -> E -> E) e xs :
  act var e = e ->
  (forall f g h, (forall i, sub g (f i) = h i) -> act g (act f e) = act h e) ->
  (forall i, In i xs -> act (omit_name i) e = e) ->
  act (omit_list xs) e = e.
Proof.
  intros initial comp. induction xs as [|x xs IH]; [intros _; exact initial|].
  intros fixes. transitivity (act (omit_list xs) (act (omit_name x) e)).
  - symmetry. apply comp, omit_list_cons.
  - rewrite (fixes x ltac:(now left)). apply IH. intros i inside. apply fixes. now right.
Qed.

Local Lemma finite_omissions_fix {E} (act : (nat -> tm) -> E -> E) e n keep :
  act var e = e ->
  (forall f g h, (forall i, sub g (f i) = h i) -> act g (act f e) = act h e) ->
  (forall f g, (forall i, i < n -> f i = g i) -> act f e = act g e) ->
  (forall i, i < n -> keep i = false -> act (omit_name i) e = e) ->
  act (retain keep) e = e.
Proof.
  intros initial comp scope fixes.
  set (drop := filter (fun x => negb (keep x)) (seq 0 n)).
  transitivity (act (omit_list drop) e).
  - apply scope. intros i within. unfold retain, omit_list.
    assert (is_dropped : In i drop <-> keep i = false).
    { unfold drop. rewrite filter_In, negb_true_iff, in_seq. split.
      - intros [_ absent]. exact absent.
      - intros absent. split; [lia|exact absent]. }
    destruct (existsb (Nat.eqb i) drop) eqn:tested.
    + apply existsb_exists in tested as (j & occurs & same).
      apply Nat.eqb_eq in same. subst j. rewrite (Logic.proj1 is_dropped occurs). reflexivity.
    + destruct (keep i) eqn:kept; [reflexivity|].
      assert (contradiction : existsb (Nat.eqb i) drop = true).
      { apply existsb_exists. exists i. split; [now apply (Logic.proj2 is_dropped)|apply Nat.eqb_refl]. }
      congruence.
  - apply list_of_omissions_fixes; try assumption.
    intros i inside. unfold drop in inside.
    apply filter_In in inside as [inside absent]. apply negb_true_iff in absent.
    apply in_seq in inside. apply fixes; [lia|exact absent].
Qed.

Local Lemma retain_tm_names n t :
  scoped_tm n t ->
  sub (retain (fun x => negb (eqtm (sub (omit_name x) t) t))) t = t.
Proof.
  intros scoped. apply (finite_omissions_fix sub t n).
  - apply sub_tm_identity. intros i. reflexivity.
  - exact (sub_tm_comp t).
  - exact (fun f g => sub_tm_agree t n f g scoped).
  - intros i within kept. apply eqtm_eq. now apply negb_false_iff in kept.
Qed.

Local Lemma retain_ty_names n A :
  scoped_ty n A ->
  sub_ty (retain (fun x => negb (eqty (sub_ty (omit_name x) A) A))) A = A.
Proof.
  intros scoped. apply (finite_omissions_fix sub_ty A n).
  - apply sub_ty_identity. intros i. reflexivity.
  - exact (sub_ty_comp A).
  - exact (fun f g => sub_ty_agree A n f g scoped).
  - intros i within kept. apply eqty_eq. now apply negb_false_iff in kept.
Qed.

Theorem substitute_agree_on_tm_names n t f g :
  scoped_tm n t ->
  (forall x, In x (tm_names n t) -> f x = g x) ->
  sub f t = sub g t.
Proof.
  intros scoped agrees. pose proof (retain_tm_names _ _ scoped) as fixed.
  set (keep := fun x => negb (eqtm (sub (omit_name x) t) t)) in fixed.
  rewrite <- fixed at 1 2.
  rewrite (sub_tm_comp _ _ _ (compose_sub (retain keep) f)) by reflexivity.
  rewrite (sub_tm_comp _ _ _ (compose_sub (retain keep) g)) by reflexivity.
  apply (sub_tm_agree t n); [exact scoped|].
  intros i within. unfold compose_sub, retain.
  destruct (keep i) eqn:kept; [|reflexivity].
  apply agrees, filter_In. split; [apply in_seq; lia|exact kept].
Qed.

Theorem substitute_agree_on_ty_names n A f g :
  scoped_ty n A ->
  (forall x, In x (ty_names n A) -> f x = g x) ->
  sub_ty f A = sub_ty g A.
Proof.
  intros scoped agrees. pose proof (retain_ty_names _ _ scoped) as fixed.
  set (keep := fun x => negb (eqty (sub_ty (omit_name x) A) A)) in fixed.
  rewrite <- fixed at 1 2.
  rewrite (sub_ty_comp _ _ _ (compose_sub (retain keep) f)) by reflexivity.
  rewrite (sub_ty_comp _ _ _ (compose_sub (retain keep) g)) by reflexivity.
  apply (sub_ty_agree A n); [exact scoped|].
  intros i within. unfold compose_sub, retain.
  destruct (keep i) eqn:kept; [|reflexivity].
  apply agrees, filter_In. split; [apply in_seq; lia|exact kept].
Qed.

Lemma tm_name_detection n t x :
  x < n -> (~ In x (tm_names n t) <-> sub (omit_name x) t = t).
Proof.
  intros within. unfold tm_names. rewrite filter_In, in_seq.
  rewrite negb_true_iff, <- eqtm_eq.
  destruct (eqtm (sub (omit_name x) t) t); intuition (discriminate || lia).
Qed.

Lemma ty_name_detection n A x :
  x < n -> (~ In x (ty_names n A) <-> sub_ty (omit_name x) A = A).
Proof.
  intros within. unfold ty_names. rewrite filter_In, in_seq.
  rewrite negb_true_iff, <- eqty_eq.
  destruct (eqty (sub_ty (omit_name x) A) A); intuition (discriminate || lia).
Qed.

Lemma names_after_term_substitution n m t f :
  scoped_tm n t ->
  List.incl (tm_names m (sub f t)) (flat_map (fun x => tm_names m (f x)) (tm_names n t)).
Proof.
  intros scoped x occurs.
  destruct (in_dec Nat.eq_dec x (flat_map (fun i => tm_names m (f i)) (tm_names n t)))
    as [present|missing]; [exact present|exfalso].
  assert (within : x < m).
  { apply filter_In in occurs as [range _]. apply in_seq in range. lia. }
  enough (fixed : sub (omit_name x) (sub f t) = sub f t).
  { exact (Logic.proj2 (tm_name_detection m (sub f t) x within) fixed occurs). }
  rewrite (sub_tm_comp _ _ _ (compose_sub f (omit_name x))) by reflexivity.
  apply (substitute_agree_on_tm_names n); [exact scoped|].
  intros i used. unfold compose_sub.
  apply (Logic.proj1 (tm_name_detection m (f i) x within)).
  intros in_image. apply missing, in_flat_map. now exists i.
Qed.

Lemma names_after_type_substitution n m A f :
  scoped_ty n A ->
  List.incl (ty_names m (sub_ty f A)) (flat_map (fun x => tm_names m (f x)) (ty_names n A)).
Proof.
  intros scoped x occurs.
  destruct (in_dec Nat.eq_dec x (flat_map (fun i => tm_names m (f i)) (ty_names n A)))
    as [present|missing]; [exact present|exfalso].
  assert (within : x < m).
  { apply filter_In in occurs as [range _]. apply in_seq in range. lia. }
  enough (fixed : sub_ty (omit_name x) (sub_ty f A) = sub_ty f A).
  { exact (Logic.proj2 (ty_name_detection m (sub_ty f A) x within) fixed occurs). }
  rewrite (sub_ty_comp _ _ _ (compose_sub f (omit_name x))) by reflexivity.
  apply (substitute_agree_on_ty_names n); [exact scoped|].
  intros i used. unfold compose_sub.
  apply (Logic.proj1 (tm_name_detection m (f i) x within)).
  intros in_image. apply missing, in_flat_map. now exists i.
Qed.

Lemma original_declaration_dependencies D c x :
  In x (ty_names (length D) (tyat D c)) -> c < x /\ x < length D.
Proof.
  intros present.
  assert (within : x < length D).
  { apply filter_In in present as [range _]. apply in_seq in range. lia. }
  split; [|exact within].
  destruct (Nat.lt_ge_cases c x) as [later|earlier]; [exact later|exfalso].
  enough (fixed : sub_ty (omit_name x) (tyat D c) = tyat D c).
  { exact (Logic.proj2 (ty_name_detection _ _ _ within) fixed present). }
  unfold tyat. destruct (nth_error D c) as [A|]; [|reflexivity].
  unfold wk_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp. intros i.
  change (omit_name x (S c + i) = var (S c + i)). unfold omit_name.
  rewrite (Logic.proj2 (Nat.eqb_neq (S c + i) x) ltac:(lia)). reflexivity.
Qed.

(* Every name in the image of a used variable is still used after substitution. *)
Local Lemma can_detect_image_name m f i x :
  In x (tm_names m (f i)) ->
  preserves_images f (compose_sub f (omit_name x)) (omit_name i) var.
Proof.
  intros image j same. unfold omit_name.
  destruct (Nat.eqb_spec j i) as [->|different]; [exfalso|reflexivity].
  assert (within : x < m).
  { apply filter_In in image as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (tm_name_detection m (f i) x within)); [|exact image].
  exact (eq_sym same).
Qed.

Lemma term_substitution_uses_image_names n m t f :
  List.incl (flat_map (fun i => tm_names m (f i)) (tm_names n t)) (tm_names m (sub f t)).
Proof.
  intros x present. apply in_flat_map in present as (i & used & image).
  destruct (in_dec Nat.eq_dec x (tm_names m (sub f t))) as [found|absent]; [exact found|exfalso].
  assert (x_bound : x < m).
  { apply filter_In in image as [range _]. apply in_seq in range. lia. }
  assert (i_bound : i < n).
  { apply filter_In in used as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (tm_name_detection n t i i_bound)); [|exact used].
  rewrite <- (sub_tm_identity t var (fun _ => eq_refl)) at 2.
  eapply substitution_comparison_tm; [exact (can_detect_image_name m f i x image)|].
  rewrite <- (sub_tm_comp _ _ _ (compose_sub f (omit_name x))) by reflexivity.
  symmetry. exact (Logic.proj1 (tm_name_detection m _ x x_bound) absent).
Qed.

Lemma type_substitution_uses_image_names n m A f :
  List.incl (flat_map (fun i => tm_names m (f i)) (ty_names n A)) (ty_names m (sub_ty f A)).
Proof.
  intros x present. apply in_flat_map in present as (i & used & image).
  destruct (in_dec Nat.eq_dec x (ty_names m (sub_ty f A))) as [found|absent]; [exact found|exfalso].
  assert (x_bound : x < m).
  { apply filter_In in image as [range _]. apply in_seq in range. lia. }
  assert (i_bound : i < n).
  { apply filter_In in used as [range _]. apply in_seq in range. lia. }
  apply (Logic.proj2 (ty_name_detection n A i i_bound)); [|exact used].
  rewrite <- (sub_ty_identity A var (fun _ => eq_refl)) at 2.
  eapply substitution_comparison_ty; [exact (can_detect_image_name m f i x image)|].
  rewrite <- (sub_ty_comp _ _ _ (compose_sub f (omit_name x))) by reflexivity.
  symmetry. exact (Logic.proj1 (ty_name_detection m _ x x_bound) absent).
Qed.
