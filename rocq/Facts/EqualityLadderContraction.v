(* Contract a ladder of equality declarations above a checked base shape. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ReflexivityDeclarations ReflexivityEquality ReflexivityTemplate RenamingSyntax.
Import ListNotations.

Fixpoint equality_ladder_type n g A :=
  match n with
  | 0 => A
  | S n => cell Eq g (wk_ty 2 (equality_ladder_type n g A)) (var 1) (var 0)
  end.
Fixpoint equality_ladder_context n g A prefix :=
  match n with
  | 0 => A :: prefix
  | S n => equality_ladder_type (S n) g A :: wk_ty 1 (equality_ladder_type n g A) ::
    equality_ladder_context n g A prefix
  end.

Lemma equality_ladder_context_head n g A prefix :
  exists tail, equality_ladder_context n g A prefix = equality_ladder_type n g A :: tail.
Proof. destruct n; eexists; reflexivity. Qed.

Lemma equality_ladder_top_maximal n g A prefix :
  (forall i, contraction_dimension (tyat (A :: prefix) i) <=
    contraction_dimension (tyat (A :: prefix) 0)) ->
  forall i, contraction_dimension (tyat (equality_ladder_context n g A prefix) i) <=
    contraction_dimension (tyat (equality_ladder_context n g A prefix) 0).
Proof.
  intros base. induction n as [|n IH]; [exact base|].
  destruct (equality_ladder_context_head n g A prefix) as [tail shape].
  simpl equality_ladder_context. set (T := equality_ladder_type n g A).
  fold T in shape. rewrite shape in IH |- *.
  destruct (reflexivity_ladder_lookup_snoc Eq g T tail) as (shift & parallel & top).
  rewrite top, shift. cbn [contraction_dimension].
  rewrite ReflexivityEquality.contraction_dimension_weaken.
  intros [|[|i]].
  - rewrite top, shift. cbn [contraction_dimension].
    now rewrite ReflexivityEquality.contraction_dimension_weaken.
  - rewrite parallel, shift, ReflexivityEquality.contraction_dimension_weaken. lia.
  - rewrite shift, ReflexivityEquality.contraction_dimension_weaken. specialize (IH i). lia.
Qed.

Local Lemma remove_equality_ladder_top n g A base P f :
  (forall i, contraction_dimension (tyat (A :: base) i) <=
    contraction_dimension (tyat (A :: base) 0)) ->
  (forall i, length P <= i -> f i = var i) ->
  let o := length P in
  let C := equality_ladder_context (S n) g A base in
  let C0 := equality_ladder_context n g A base in
  let initial := State f (seq o (length C)) in
  exists next, step (P ++ C) initial next /\
    rest next = seq (o+2) (length C0) /\
    (forall i, o+2 <= i -> kappa next i = var i) /\ kappa next (S o) = var (S (S o)).
Proof.
  intros base_max fixed o C C0 initial.
  set (T := equality_ladder_type n g A).
  set (B := wk_ty (S (S (S o))) T).
  assert (shape : C = cell Eq g (wk_ty 2 T) (var 1) (var 0) :: wk_ty 1 T :: C0) by reflexivity.
  assert (top : now (P ++ C) initial o = cell Eq g B (var (S (S o))) (var (S o))).
  { pose proof (reflexivity_now_fixed P C f (seq o (length C)) 0 fixed) as match_top.
    fold o in match_top. rewrite Nat.add_0_r in match_top. unfold initial. rewrite match_top.
    rewrite shape, ReflexivityEquality.reflexivity_tyat_top.
    unfold B. change (cell Eq g (wk_ty (S o) (wk_ty 2 T)) (var (S o+1)) (var (S o+0)) =
      cell Eq g (wk_ty (S (S (S o))) T) (var (S (S o))) (var (S o))).
    rewrite wk_ty_plus. f_equal; f_equal; lia. }
  assert (maximum : forall c, In c (rest initial) ->
    contraction_dimension (now (P ++ C) initial c) <= contraction_dimension (now (P ++ C) initial o)).
  { intros c present. change (In c (seq o (length C))) in present. apply in_seq in present.
    assert (degree : forall j,
      contraction_dimension (now (P ++ C) initial (o+j)) = contraction_dimension (tyat C j)).
    { intro j. unfold initial. rewrite reflexivity_now_fixed by exact fixed.
      now rewrite reflexivity_prefix_lookup, ReflexivityEquality.contraction_dimension_weaken. }
    replace c with (o + (c-o)) by lia. rewrite degree.
    specialize (degree 0). rewrite Nat.add_0_r in degree. rewrite degree.
    exact (equality_ladder_top_maximal (S n) g A base base_max (c-o)). }
  destruct (remove_top_equality P C0 T g f fixed top (fun c present _ => maximum c present))
    as (next & one & remaining & preserved & identifies & _).
  exists next. exact (conj one (conj remaining (conj preserved identifies))).
Qed.

Lemma equality_ladder_contract n g A base P f :
  (forall i, contraction_dimension (tyat (A :: base) i) <=
    contraction_dimension (tyat (A :: base) 0)) ->
  (forall i, length P <= i -> f i = var i) ->
  let o := length P in let C := equality_ladder_context n g A base in
  exists finish, steps (P ++ C) (State f (seq o (length C))) finish /\
    rest finish = seq (o + 2*n) (length (A :: base)) /\
    (forall i, o+2*n <= i -> kappa finish i = var i) /\
    (n <> 0 -> kappa finish (S o) = kappa finish (S (S o))).
Proof.
  revert P f. induction n as [|n IH]; intros P f base_max fixed o C.
  - exists (State f (seq o (length C))). cbn [rest kappa].
    rewrite Nat.add_0_r. repeat split; try constructor; try assumption. tauto.
  - destruct (remove_equality_ladder_top n g A base P f base_max fixed)
      as (next & first & rest_next & fixed_next & identified).
    cbv zeta in first, rest_next, fixed_next, identified.
    set (T := equality_ladder_type n g A).
    set (prefix := P ++ [cell Eq g (wk_ty 2 T) (var 1) (var 0); wk_ty 1 T]).
    assert (size_prefix : length prefix = o + 2) by (unfold prefix, o; now rewrite length_app).
    destruct (IH prefix (kappa next) base_max ltac:(rewrite size_prefix; exact fixed_next))
      as (finish & run & rest_finish & fixed_finish & last_identified).
    cbv zeta in run, rest_finish, fixed_finish.
    replace (prefix ++ equality_ladder_context n g A base) with (P ++ C) in run
      by (unfold prefix, C; simpl equality_ladder_context; now rewrite <- app_assoc).
    fold o in rest_next. rewrite size_prefix, <- rest_next in run.
    replace (State (kappa next) (rest next)) with next in run by now destruct next.
    exists finish. split; [exact (steps_one _ _ _ _ first run)|].
    rewrite size_prefix in rest_finish, fixed_finish.
    replace (o+2*S n) with (o+2+2*n) by lia.
    split; [exact rest_finish|]. split; [exact fixed_finish|].
    intros _. assert (same : kappa next (S o) = kappa next (S (S o))).
    { fold o in identified, fixed_next. rewrite identified. symmetry. apply fixed_next. lia. }
    exact (equality_identification_survives _ _ _ _ _ run same).
Qed.
