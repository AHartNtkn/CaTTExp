(* Extend the universal pair equality to a section of the absolute diagonal. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePropositionCone AbsolutePropositionDelta CompleteSubstitution ConeSubstitution
  ContractionReflexivity EqualityPathTransport EqualityTelescopeFormation Presupposition
  ProductProjectionTyping ResultTypeFormation RunSound SubstitutionJudgment TermFormation DiagonalIdentitySquare.
Import ListNotations.

Local Definition retract_leg P C s d l beta :=
  let ds := thenm P C P s d in let b := thenm C P C d l in
  glue (H1 P C)
    [thenm P P C ds l; thenm P C C s b; thenm P C C s (id_ob C); s]
    [(1,0,assoc P C P C s d l); (1,2,whisk_eq P C C s b (id_ob C) beta);
      (2,3,unit_r P C s)] 0 3.

Local Definition retract_leg_context :=
  [eqT (maps [var 3] (var 3)) (thenm (var 3) (var 4) (var 3) (var 0) (var 1)) (id_ob (var 3));
   maps [var 2] (var 3); maps [var 2] (var 1); maps [var 1] (var 0); star; star].
Local Definition retract_leg_template :=
  retract_leg (var 5) (var 4) (var 3) (var 1) (var 2) (var 0).
Local Definition retract_leg_template_type :=
  eqT (maps [var 5] (var 4))
    (thenm (var 5) (var 5) (var 4) (thenm (var 5) (var 4) (var 5) (var 3) (var 1)) (var 2)) (var 3).

Local Lemma retract_leg_template_typed :
  derivable [] (j_tm retract_leg_context retract_leg_template retract_leg_template_type).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.

Local Definition absolute_prop_retract_leg P C s d l beta :=
  sub (at_ [beta;d;l;s;C;P]) retract_leg_template.

Local Lemma absolute_prop_retract_leg_typed Sigma Gamma P C s d l beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (maps [P] C)) ->
  derivable Sigma (j_tm Gamma d (maps [C] P)) ->
  derivable Sigma (j_tm Gamma l (maps [P] C)) ->
  derivable Sigma (j_tm Gamma beta (eqT (maps [C] C) (thenm C P C d l) (id_ob C))) ->
  derivable Sigma (j_tm Gamma (absolute_prop_retract_leg P C s d l beta)
    (eqT (maps [P] C) (thenm P P C (thenm P C P s d) l) s)).
Proof.
  intros checked Pt Ct st dt lt bt.
  pose proof (derivable_registry_extension [] Sigma _ retract_leg_template_typed) as template.
  assert (args : derivable Sigma (j_sub Gamma [beta;d;l;s;C;P] retract_leg_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold retract_leg_context.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Pt). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args template) as actual.
  unfold retract_leg_template_type in actual. rewrite subst_eqT in actual.
  exact actual.
Qed.

Definition absolute_prop_section C := absolute_prop_leg true C.

Definition absolute_prop_section_equation C comparison :=
  let P := absolute_parallel_apex 1 1 C in
  let a := absolute_prop_section C in let b := absolute_prop_leg false C in
  let d := absolute_prop_delta C in let h := thenm P C P a d in
  let A := maps [P] C in let B := maps [P] P in
  let pa := absolute_prop_retract_leg P C a d a (absolute_prop_delta_projection true C) in
  let pb := absolute_prop_retract_leg P C a d b (absolute_prop_delta_projection false C) in
  let qb := equality_path_rebase true 1 A (thenm P P C h b) a b pb comparison in
  let up := absolute_prop_cone_comparison C P a b h pa qb in
  let down := absolute_prop_cone_comparison C P a b (id_ob P) (unit_l P C a) (unit_l P C b) in
  let center := absolute_prop_cone C P a b in
  let inv := equality_path_rebase false 1 B h h center (reflT B h) up in
  equality_path_rebase true 1 B h center (id_ob P) inv down.

Theorem absolute_prop_section_typed Sigma Gamma C comparison :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma comparison (absolute_parallel_cmp 1 1 C 0)) ->
  derivable Sigma (j_tm Gamma (absolute_prop_section C) (fst (trunc 1 1 C))) /\
  derivable Sigma (j_tm Gamma (absolute_prop_section_equation C comparison)
    (snd (trunc 1 1 C) (absolute_prop_section C))).
Proof.
  intros checked Ct ct.
  destruct (absolute_parallel_generators_typed Sigma Gamma 1 1 C checked ltac:(lia) Ct) as [Pt legs].
  destruct (legs 0 ltac:(lia)) as [left right].
  set (P := absolute_parallel_apex 1 1 C).
  set (a := absolute_prop_section C).
  set (b := absolute_prop_leg false C).
  set (A := maps [P] C). set (B := maps [P] P).
  change (derivable Sigma (j_tm Gamma a A)) in left.
  change (derivable Sigma (j_tm Gamma b A)) in right.
  change (derivable Sigma (j_tm Gamma comparison (cell Eq 1 A a b))) in ct.
  split; [exact left|].
  set (d := absolute_prop_delta C).
  set (h := thenm P C P a d).
  pose proof (absolute_prop_delta_typed Sigma Gamma C checked Ct) as dt.
  fold d in dt.
  assert (ht : derivable Sigma (j_tm Gamma h B)) by (unfold h; now apply thenm_typed).
  pose proof (object_identity_typed Sigma Gamma P Pt) as identity.
  pose proof (absolute_prop_retract_leg_typed Sigma Gamma P C a d a
    (absolute_prop_delta_projection true C) checked Pt Ct left dt left
    (absolute_prop_delta_projection_typed Sigma Gamma true C checked Ct)) as pa.
  pose proof (absolute_prop_retract_leg_typed Sigma Gamma P C a d b
    (absolute_prop_delta_projection false C) checked Pt Ct left dt right
    (absolute_prop_delta_projection_typed Sigma Gamma false C checked Ct)) as pb.
  fold h A in pa,pb.
  assert (At : derivable Sigma (j_ty Gamma A)) by exact (Logic.proj2 (term_presupposition _ _ _ _ checked left)).
  assert (Bt : derivable Sigma (j_ty Gamma B)) by exact (Logic.proj2 (term_presupposition _ _ _ _ checked ht)).
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. unfold A; cbn. lia. }
  assert (B_gap : derivable Sigma (j_side (s_gap Eq 1 B))).
  { eapply derive; [apply r_side|constructor]. unfold B; cbn. lia. }
  assert (qb : derivable Sigma (j_tm Gamma
     (equality_path_rebase true 1 A (thenm P P C h b) a b
       (absolute_prop_retract_leg P C a d b (absolute_prop_delta_projection false C)) comparison)
     (eqT A (thenm P P C h b) b))).
  { eapply equality_path_rebase_typed; try eassumption. now apply thenm_typed. }
  pose proof (absolute_prop_cone_comparison_typed Sigma Gamma C P a b h _ _
    checked Ct Pt left right ht pa qb) as up.
  pose proof (absolute_prop_cone_comparison_typed Sigma Gamma C P a b (id_ob P)
    (unit_l P C a) (unit_l P C b) checked Ct Pt left right identity
    (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked Pt Ct left)
    (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked Pt Ct right)) as down.
  assert (center : derivable Sigma (j_tm Gamma (absolute_prop_cone C P a b) B)).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked up)) as equation.
    change (derivable Sigma (j_ty Gamma (cell Eq 1 B (absolute_prop_cone C P a b) h))) in equation.
    inversion equation as [J premises rule all]; subst J.
    inversion rule; subst.
    exact (Forall_inv (Forall_inv_tail all)). }
  assert (id_t : derivable Sigma (j_tm Gamma (reflT B h) (eqT B h h))).
  { unfold reflT. apply (refl_at_typed Sigma Gamma 1 B h h).
    exact (equality_type_formation_at_last_gap Sigma Gamma B h h Bt ht ht). }
  unfold absolute_prop_section_equation. fold P a b d h A B.
  change (snd (trunc 1 1 C) a) with (cell Eq 1 B h (id_ob P)).
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.
