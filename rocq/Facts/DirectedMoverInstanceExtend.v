(* Extend a mover instance with one directed level and the two boundary comparisons. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedIdentityMover DirectedMoverCoherence DirectedMoverSyntax
  Presupposition ReflexivityTemplate SubstitutionJudgment.
Import ListNotations.

Theorem directed_mover_instance_extend Sigma Gamma g d s a' b' a b alpha beta :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in
  let A := mover_source F in let B := mover_target F in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_tm Gamma a' (A[^s])) ->
  derivable Sigma (j_tm Gamma b' (A[^s])) ->
  derivable Sigma (j_tm Gamma a (B[^s])) ->
  derivable Sigma (j_tm Gamma b (B[^s])) ->
  derivable Sigma (j_tm Gamma alpha
    (cell Eq g (B[^s]) (DirectedIdentityMover.mover_apply g d s a') a)) ->
  derivable Sigma (j_tm Gamma beta
    (cell Eq g (B[^s]) (DirectedIdentityMover.mover_apply g d s b') b)) ->
  derivable Sigma (j_sub Gamma ([beta;alpha;b;a;b';a']++s) (mover_context (directed_mover g (S d)))).
Proof.
  intros checked gap F A B typed wa wb atype bt qa qb.
  destruct (directed_mover_formed Sigma g (S d) checked gap) as [formed _].
  apply substitution_iff in typed as [_ typed].
  pose proof (arguments_length _ _ _ _ typed) as width.
  apply substitution_iff. split.
  - exact (type_context _ _ _ formed).
  - set (p := cell Eq g (wk_ty 4 B) (directed_move_in_frame F (var 3) 4) (var 1)).
    set (q := cell Eq g (wk_ty 5 B) (directed_move_in_frame F (var 3) 5) (var 1)).
    set (P4 := [b;a;b';a']).
    set (P5 := alpha::P4).
    change (derivable Sigma (j_args Gamma (beta::P5++s)
      (q::p::wk_ty 3 B::wk_ty 2 B::wk_ty 1 A::A::mover_context F))).
    assert (p_arg : derivable Sigma (j_tm Gamma alpha (p[^ (P4++s)]))).
    { unfold p. change (derivable Sigma (j_tm Gamma alpha (cell Eq g
        ((wk_ty (length P4) B)[^ (P4++s)])
        (sub (at_ (P4++s)) (directed_move_in_frame F (var 3) 4)) a))).
      rewrite reflexivity_substitute_outer,DirectedIdentityMover.mover_apply_instance by (try exact width; reflexivity || lia).
      exact qa. }
    assert (q_arg : derivable Sigma (j_tm Gamma beta (q[^ (P5++s)]))).
    { unfold q. change (derivable Sigma (j_tm Gamma beta (cell Eq g
        ((wk_ty (length P5) B)[^ (P5++s)])
        (sub (at_ (P5++s)) (directed_move_in_frame F (var 3) 5)) b))).
      rewrite reflexivity_substitute_outer,DirectedIdentityMover.mover_apply_instance by (try exact width; reflexivity || lia).
      exact qb. }
    apply arguments_ext_iff. split; [|exact q_arg].
    apply arguments_ext_iff. split; [|exact p_arg].
    change (derivable Sigma (j_args Gamma (b::a::b'::a'::s) (wk_ty 3 B::wk_ty 2 B::wk_ty 1 A::A::mover_context F))).
    apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split.
        -- apply arguments_ext_iff. split; [exact typed|]. exact wa.
        -- change (derivable Sigma (j_tm Gamma b' ((wk_ty (length [a']) A)[^ ([a']++s)]))).
           now rewrite reflexivity_substitute_outer.
      * change (derivable Sigma (j_tm Gamma a ((wk_ty (length [b';a']) B)[^ ([b';a']++s)]))).
        now rewrite reflexivity_substitute_outer.
    + change (derivable Sigma (j_tm Gamma b ((wk_ty (length [a;b';a']) B)[^ ([a;b';a']++s)]))).
      now rewrite reflexivity_substitute_outer.
Qed.

Theorem directed_mover_instance_types g d s a' b' a b alpha beta :
  let F := directed_mover g d in
  let G := directed_mover g (S d) in
  let more := [beta;alpha;b;a;b';a'] in
  (mover_source G)[^more++s] = cell To g ((mover_source F)[^s]) a' b' /\
  (mover_target G)[^more++s] = cell To g ((mover_target F)[^s]) a b.
Proof.
  intros F G more.
  change (cell To g ((wk_ty (length more) (mover_source F))[^more++s]) a' b' =
    cell To g ((mover_source F)[^s]) a' b' /\
    cell To g ((wk_ty (length more) (mover_target F))[^more++s]) a b =
    cell To g ((mover_target F)[^s]) a b).
  now rewrite !reflexivity_substitute_outer.
Qed.

Theorem directed_mover_instance_apply_typed Sigma Gamma g d s z :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_tm Gamma z ((mover_source F)[^s])) ->
  derivable Sigma (j_tm Gamma (DirectedIdentityMover.mover_apply g d s z)
    ((mover_target F)[^s])).
Proof.
  intros checked gap F args zt.
  destruct (directed_mover_formed Sigma g d checked gap) as [source target].
  exact (directed_move_instance_typed Sigma Gamma F z s
    checked source target (directed_mover_coherent g d gap) args zt).
Qed.
