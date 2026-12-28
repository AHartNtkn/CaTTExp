From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp.FreeStructure Require Import Syntax Pasting Weakening DerivedWithBase GraySupport StrictComplex StrictInterpret.
Import ListNotations.

Section Intervals.
Context {K : Type}.

Definition adjacent x y (os : list nat) :=
  exists before after, os = before ++ x :: y :: after.

Lemma objects_extend (G : Ctx K) A :
  objects (extend G A) =
  match A with star => objects G ++ [len G] | arr _ _ _ => objects G end.
Proof.
  unfold objects. cbn [entries]. rewrite filter_app, map_app.
  destruct A; simpl; now rewrite ?app_nil_r.
Qed.

Lemma adjacent_append x y os post : adjacent x y os -> adjacent x y (os ++ post).
Proof.
  intros (before & after & ->). exists before, (after ++ post).
  now rewrite <- app_assoc.
Qed.

Lemma last_boundary {A : Ty K} t u :
  A <> star -> endpoints (arr A t u) = endpoints A.
Proof. destruct A; [tauto|reflexivity]. Qed.

Definition adjacent_entries (G : Ctx K) :=
  forall i A, lookup G i = Some A ->
    match A with
    | star => True
    | arr _ _ _ => exists s t, endpoints A = Some (var s, var t) /\ adjacent s t (objects G)
    end.

Definition focus_target (A : Ty K) i j :=
  match A with
  | star => i = j
  | arr _ _ _ => exists s, endpoints A = Some (var s, var j)
  end.

Lemma entries_add (G : Ctx K) A os :
  adjacent_entries G ->
  (forall s t, adjacent s t (objects G) -> adjacent s t os) ->
  objects (extend G A) = os ->
  (match A with
   | star => True
   | arr _ _ _ => exists s t, endpoints A = Some (var s, var t) /\ adjacent s t os
   end) ->
  adjacent_entries (extend G A).
Proof.
  intros adjacent_G lift object_list new i B lookup_B.
  cbn [lookup] in lookup_B. rewrite object_list.
  destruct (Nat.eqb i (len G)).
  - now injection lookup_B as <-.
  - specialize (adjacent_G i B lookup_B).
    destruct B; [exact I|].
    destruct adjacent_G as (src & dst & ends & interval).
    exists src, dst. split; [exact ends|now apply lift].
Qed.

Theorem dangling_intervals G i A :
  dangling G i A ->
  adjacent_entries G /\
  exists before j, objects G = before ++ [j] /\ focus_target A i j.
Proof.
  intros d. induction d as [|G i A d [ok (before & j & objects_G & focus)]|
    G i A p q d [ok (before & j & objects_G & focus)]].
  - split.
    + intros i B found. cbn [lookup len] in found. destruct (Nat.eqb i 0); [|discriminate].
      now injection found as <-.
    + exists [], 0. now split.
  - destruct A as [|A a b].
    + cbn [focus_target] in focus. subst j.
      assert (object_list : objects (extend G star) = objects G ++ [len G]) by apply objects_extend.
      assert (ok' : adjacent_entries (extend G star)).
      { eapply entries_add; [exact ok| |exact object_list|exact I].
        intros s t interval. now apply adjacent_append. }
      split.
      * eapply entries_add; [exact ok'| |apply objects_extend|].
        -- intros s t interval. exact interval.
        -- exists i, (len G). split; [reflexivity|].
           exists before, []. now rewrite object_list, objects_G, <- app_assoc.
      * exists (objects G), (len G).
        rewrite !objects_extend. split; [reflexivity|]. now exists i.
    + destruct focus as (source & ends).
      destruct (pasting_dangling_invariant G i (arr A a b) d) as [_ found].
      destruct (ok i _ found) as (s & t & ends' & interval).
      rewrite ends in ends'. injection ends' as <- <-.
      assert (ok' : adjacent_entries (extend G (arr A a b))).
      { eapply entries_add; [exact ok| |apply objects_extend|].
        - intros s t H. exact H.
        - exists source, j. now split. }
      rewrite !objects_extend. split.
      * eapply entries_add; [exact ok'| |apply objects_extend|].
        -- intros s t H. exact H.
        -- exists source, j. split; [exact ends|]. now rewrite objects_extend.
      * exists before, j. split; [exact objects_G|]. now exists source.
  - split; [exact ok|]. exists before, j. split; [exact objects_G|].
    destruct focus as (source & ends). destruct A; [now injection ends as _ ->|now exists source].
Qed.

Corollary pasting_intervals (G : Ctx K) : pasting G ->
  adjacent_entries G /\ exists before j, objects G = before ++ [j].
Proof.
  intros [D i d]. destruct (dangling_intervals D i star d) as [ok (before & j & last & _)].
  split; [exact ok|]. now exists before, j.
Qed.

End Intervals.
