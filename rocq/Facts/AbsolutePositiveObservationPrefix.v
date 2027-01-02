(* Native precomposition of an equality over an arbitrary directed tower. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ReflexivityEquality ReflexivityTemplate SimultaneousWhiskArguments
  SimultaneousWhiskDiskSyntax SimultaneousWhiskTyping ResultTypeFormation.
Import ListNotations.

Definition prefixed_observation W U X g fs h a b q :=
  let H := Hom (Some ([U],X)) g fs in
  term (pre W h (Cel (with_face H Eq a b) q)).

Definition prefixed_observation_type W U X g fs h a b :=
  let H := Hom (Some ([U],X)) g fs in
  let ps := [Some ([W],h)] in
  cell Eq (whisk_result_gap ps H) (ty_of (whisk_result_hom ps H))
    (term (pre W h (Cel H a))) (term (pre W h (Cel H b))).

Theorem prefixed_observation_typed Sigma Gamma W U X g fs h a b q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma h (maps [W] U)) ->
  derivable Sigma (j_tm Gamma q (eq_ (Hom (Some ([U],X)) g fs) a b)) ->
  derivable Sigma (j_tm Gamma (prefixed_observation W U X g fs h a b q)
    (prefixed_observation_type W U X g fs h a b)).
Proof.
  intros checked gap Wt ht qt.
  set (H := Hom (Some ([U],X)) g fs).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked qt)) as Q.
  assert (shape : ty_of (with_face H Eq a b) = eq_ H a b).
  { unfold eq_. apply reflexivity_type_add_face. }
  fold H in Q,qt. rewrite <- shape in Q,qt.
  set (ps := [Some ([W],h)]).
  assert (plugs : typed_input_plugs Sigma Gamma [U] ps).
  { constructor; [now constructor|exact ht|constructor]. }
  destruct (simultaneous_whisk_typed Sigma Gamma [U] X g (fs ++ [(Eq,a,b)]) ps q
    checked gap plugs Q qt) as [_ whisked].
  change (derivable Sigma (j_tm Gamma (prefixed_observation W U X g fs h a b q)
    (ty_of (hom_of (whisk ps None (Cel (with_face H Eq a b) q)))))) in whisked.
  assert (target : hom_of (whisk ps None (Cel (with_face H Eq a b) q)) =
    whisk_result_hom ps (with_face H Eq a b)).
  { change (with_face H Eq a b) with (Hom (Some ([U],X)) g (fs ++ [(Eq,a,b)])).
    now rewrite (whisk_disk_exact [U] X g (fs ++ [(Eq,a,b)]) ps q eq_refl). }
  rewrite target,whisk_result_type_snoc in whisked.
  exact whisked.
Qed.
