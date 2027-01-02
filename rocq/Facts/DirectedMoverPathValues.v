(* The four ordinary boundary coordinates stay fixed while the bridge proofs vary. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedIdentityMover DirectedMoverCoherence DirectedMoverSyntax EqualitySubstitutionPath
  Presupposition RenamingSyntax SubstitutionInduction SubstitutionJudgment TypedRenaming.
Import ListNotations.

Definition mover_path_boundary_frame g d :=
  let F := directed_mover g d in
  let A := mover_source F in let B := mover_target F in
  wk_ty 3 B :: wk_ty 2 B :: wk_ty 1 A :: A :: mover_context F.

Definition append_mover_boundary_assignment a' b' a b f :=
  prepend_coordinate b (prepend_coordinate a (prepend_coordinate b' (prepend_coordinate a' f))).

Definition append_mover_boundary_path a' b' a b p :=
  map (fun e => fixed_coordinate_step
    (fixed_coordinate_step (fixed_coordinate_step (fixed_coordinate_step e a') b') a) b) p.


Local Lemma weaken_through_fixed x f n C :
  sub_ty (prepend_coordinate x f) (wk_ty (S n) C) = sub_ty f (wk_ty n C).
Proof. apply EqualitySubstitutionPath.substitute_prepended_shift. Qed.

Local Lemma zero_weakening C : wk_ty 0 C = C.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_identity. intro i. reflexivity.
Qed.

Lemma typed_append_mover_boundary_path Sigma Gamma g d f p h a' b' a b A B :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g d in let T := mover_context F in
  equality_substitution_path_typed Sigma T Gamma f p h ->
  sub_ty f (mover_source F) = A -> sub_ty f (mover_target F) = B ->
  equality_path_constant (mover_source F) A p -> equality_path_constant (mover_target F) B p ->
  derivable Sigma (j_tm Gamma a' A) -> derivable Sigma (j_tm Gamma b' A) ->
  derivable Sigma (j_tm Gamma a B) -> derivable Sigma (j_tm Gamma b B) ->
  equality_substitution_path_typed Sigma (mover_path_boundary_frame g d) Gamma
    (append_mover_boundary_assignment a' b' a b f) (append_mover_boundary_path a' b' a b p)
    (append_mover_boundary_assignment a' b' a b h).
Proof.
  intros checked gap F T path af bf a_path b_path at' bt' atype btype.
  destruct (directed_mover_formed Sigma g d checked gap) as [At Bt].
  destruct (directed_mover_formed Sigma g (S d) checked gap) as [extended _].
  pose proof (type_context _ _ _ extended) as full.
  cbn [directed_mover directed_mover_extend mover_context] in full.
  fold F T in full.
  set (A0 := mover_source F). set (B0 := mover_target F).
  assert (frame : derivable Sigma (j_ctx ([wk_ty 3 B0;wk_ty 2 B0;wk_ty 1 A0;A0] ++ T))).
  { exact (context_suffix Sigma [_;_] _ full). }
  assert (wb3 : derivable Sigma (j_ty ([wk_ty 2 B0;wk_ty 1 A0;A0] ++ T) (wk_ty 3 B0)))
    by exact (TypedRenaming.context_head _ _ _ frame).
  pose proof (context_suffix Sigma [_] _ frame) as F3.
  assert (wb2 : derivable Sigma (j_ty ([wk_ty 1 A0;A0] ++ T) (wk_ty 2 B0)))
    by exact (TypedRenaming.context_head _ _ _ F3).
  pose proof (context_suffix Sigma [_] _ F3) as F2.
  assert (wa1 : derivable Sigma (j_ty (A0::T) (wk_ty 1 A0)))
    by exact (TypedRenaming.context_head _ _ _ F2).
  pose proof (equality_path_fixed_coordinate_typed Sigma T Gamma f p h A0 A a'
    checked path At at' af a_path) as one.
  pose proof (fixed_coordinate_keeps_type p A0 A a' a_path) as a_one.
  pose proof (fixed_coordinate_keeps_type p B0 B a' b_path) as b_one.
  pose proof (equality_path_fixed_coordinate_typed Sigma (A0::T) Gamma _ _ _
    (wk_ty 1 A0) A b' checked one wa1 bt') as two.
  rewrite weaken_through_fixed, zero_weakening in two. specialize (two af a_one).
  pose proof (fixed_coordinate_keeps_type _ _ _ b' b_one) as b_two.
  rewrite wk_ty_plus in b_two.
  pose proof (equality_path_fixed_coordinate_typed Sigma ([wk_ty 1 A0;A0]++T) Gamma _ _ _
    (wk_ty 2 B0) B a checked two wb2 atype) as three.
  rewrite !weaken_through_fixed,zero_weakening in three. specialize (three bf b_two).
  pose proof (fixed_coordinate_keeps_type _ _ _ a b_two) as b_three.
  rewrite wk_ty_plus in b_three.
  pose proof (equality_path_fixed_coordinate_typed Sigma ([wk_ty 2 B0;wk_ty 1 A0;A0]++T) Gamma _ _ _
    (wk_ty 3 B0) B b checked three wb3 btype) as four.
  rewrite !weaken_through_fixed,zero_weakening in four. specialize (four bf b_three).
  repeat rewrite map_map in four. exact four.
Qed.

Definition mover_boundary_source g d :=
  cell To g (wk_ty 4 (mover_source (directed_mover g d))) (var 3) (var 2).
Definition mover_boundary_target g d :=
  cell To g (wk_ty 4 (mover_target (directed_mover g d))) (var 1) (var 0).

Local Lemma append_mover_boundary_types g d f a' b' a b A B :
  sub_ty f (mover_source (directed_mover g d)) = A ->
  sub_ty f (mover_target (directed_mover g d)) = B ->
  let q := append_mover_boundary_assignment a' b' a b f in
  sub_ty q (mover_boundary_source g d) = cell To g A a' b' /\
  sub_ty q (mover_boundary_target g d) = cell To g B a b.
Proof.
  intros src tgt q. unfold q,mover_boundary_source,mover_boundary_target.
  change (cell To g (sub_ty (append_mover_boundary_assignment a' b' a b f)
    (wk_ty 4 (mover_source (directed_mover g d)))) a' b' = cell To g A a' b' /\
    cell To g (sub_ty (append_mover_boundary_assignment a' b' a b f)
    (wk_ty 4 (mover_target (directed_mover g d)))) a b = cell To g B a b).
  unfold append_mover_boundary_assignment.
  now rewrite !weaken_through_fixed, !zero_weakening, src, tgt.
Qed.

Lemma append_mover_boundary_constant g d p a' b' a b A B :
  equality_path_constant (mover_source (directed_mover g d)) A p ->
  equality_path_constant (mover_target (directed_mover g d)) B p ->
  let more := append_mover_boundary_path a' b' a b p in
  equality_path_constant (mover_boundary_source g d) (cell To g A a' b') more /\
  equality_path_constant (mover_boundary_target g d) (cell To g B a b) more.
Proof.
  intros src tgt more.
  unfold more,append_mover_boundary_path,equality_path_constant in *.
  rewrite !Forall_map, !Forall_forall in *.
  assert (shape : forall e, In e p ->
    let r := step_open e in
    let q := append_mover_boundary_assignment (wk 2 a') (wk 2 b') (wk 2 a) (wk 2 b) r in
    sub_ty q (mover_boundary_source g d) = wk_ty 2 (cell To g A a' b') /\
    sub_ty q (mover_boundary_target g d) = wk_ty 2 (cell To g B a b)).
  { intros e member. exact (append_mover_boundary_types g d (step_open e)
      (wk 2 a') (wk 2 b') (wk 2 a) (wk 2 b) (wk_ty 2 A) (wk_ty 2 B) (src _ member) (tgt _ member)). }
  split; intros e member; exact (Logic.proj1 (shape e member)) || exact (Logic.proj2 (shape e member)).
Qed.

Local Lemma mover_boundary_source_final g d :
  mover_source (directed_mover g (S d)) = wk_ty 2 (mover_boundary_source g d).
Proof.
  change (cell To g (wk_ty 6 (mover_source (directed_mover g d))) (var 5) (var 4) =
    cell To g (wk_ty 2 (wk_ty 4 (mover_source (directed_mover g d)))) (var 5) (var 4)).
  now rewrite wk_ty_plus.
Qed.

Local Lemma mover_boundary_target_final g d :
  mover_target (directed_mover g (S d)) = wk_ty 2 (mover_boundary_target g d).
Proof.
  change (cell To g (wk_ty 6 (mover_target (directed_mover g d))) (var 3) (var 2) =
    cell To g (wk_ty 2 (wk_ty 4 (mover_target (directed_mover g d)))) (var 3) (var 2)).
  now rewrite wk_ty_plus.
Qed.

Definition mover_first_bridge_type g d :=
  let F := directed_mover g d in
  cell Eq g (wk_ty 4 (mover_target F)) (directed_move_in_frame F (var 3) 4) (var 1).

Definition mover_second_bridge_type g d :=
  let F := directed_mover g d in
  cell Eq g (wk_ty 5 (mover_target F)) (directed_move_in_frame F (var 3) 5) (var 1).

Lemma mover_bridge_types_formed Sigma g d :
  definitions_ok Sigma -> g <= 1 ->
  let T := mover_path_boundary_frame g d in
  let C := mover_first_bridge_type g d in let D := mover_second_bridge_type g d in
  derivable Sigma (j_ty T C) /\ derivable Sigma (j_ty (C::T) D).
Proof.
  intros checked gap T C D.
  destruct (directed_mover_formed Sigma g (S d) checked gap) as [source _].
  pose proof (type_context _ _ _ source) as ctx.
  change (derivable Sigma (j_ctx (D::C::T))) in ctx. split.
  - exact (TypedRenaming.context_head _ _ _ (context_suffix Sigma [D] _ ctx)).
  - exact (TypedRenaming.context_head _ _ _ ctx).
Qed.

Lemma mover_bridge_types_instance g d s a' b' a b alpha :
  let F := directed_mover g d in
  length s = length (mover_context F) ->
  let B := (mover_target F)[^s] in
  (mover_first_bridge_type g d)[^[b;a;b';a']++s] =
    cell Eq g B (DirectedIdentityMover.mover_apply g d s a') a /\
  (mover_second_bridge_type g d)[^[alpha;b;a;b';a']++s] =
    cell Eq g B (DirectedIdentityMover.mover_apply g d s b') b.
Proof.
  intros F width B. unfold mover_first_bridge_type,mover_second_bridge_type.
  set (P4 := [b;a;b';a']). set (P5 := [alpha;b;a;b';a']).
  change (cell Eq g ((wk_ty (length P4) (mover_target F))[^P4++s])
    (sub (at_ (P4++s)) (directed_move_in_frame F (var 3) 4)) a =
    cell Eq g B (DirectedIdentityMover.mover_apply g d s a') a /\
    cell Eq g ((wk_ty (length P5) (mover_target F))[^P5++s])
    (sub (at_ (P5++s)) (directed_move_in_frame F (var 3) 5)) b =
    cell Eq g B (DirectedIdentityMover.mover_apply g d s b') b).
  now rewrite !ContractionReflexivityTyping.reflexivity_substitute_outer, !DirectedIdentityMover.mover_apply_instance
    by (try assumption; reflexivity || lia).
Qed.

Local Lemma append_mover_boundary_assignment_at a' b' a b s i :
  append_mover_boundary_assignment a' b' a b (at_ s) i = at_ ([b;a;b';a']++s) i.
Proof. destruct i as [|[|[|[|i]]]]; reflexivity. Qed.
