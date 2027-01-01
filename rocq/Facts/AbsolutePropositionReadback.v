(* Read the universal pair equality from the section of the absolute diagonal. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePropositionDelta
  CompleteSubstitution ContractionReflexivity EqualityPathTransport EqualityTelescopeFormation ConeSubstitution PasteSubstitution Presupposition ResultTypeFormation RunSound
  SelfPullDataSubstitution SphereBridgeTyping SphereTowerFormation PostcompositionSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition selected_right_projection P C s d l e beta :=
  let ds := thenm P C P s d in
  let b := thenm C P C d l in
  glue (H1 P C)
    [s; thenm P C C s (id_ob C); thenm P C C s b;
      thenm P P C ds l; thenm P P C (id_ob P) l; l]
    [(1,0,unit_r P C s); (2,1,whisk_eq P C C s b (id_ob C) beta);
      (2,3,assoc P C P C s d l); (3,4,term (postc (sphere_map_equation P P ds (id_ob P) e) C l));
      (4,5,unit_l P C l)] 0 5.

Local Definition projection_context :=
  [eqT (maps [var 5] (var 5)) (thenm (var 5) (var 4) (var 5) (var 3) (var 1)) (id_ob (var 5));
   eqT (maps [var 3] (var 3)) (thenm (var 3) (var 4) (var 3) (var 0) (var 1)) (id_ob (var 3));
   maps [var 2] (var 3); maps [var 2] (var 1); maps [var 1] (var 0); star; star].

Local Lemma selected_right_projection_template :
  derivable [] (j_tm projection_context
    (selected_right_projection (var 6) (var 5) (var 4) (var 2) (var 3) (var 0) (var 1))
    (eqT (maps [var 6] (var 5)) (var 4) (var 3))).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma selected_right_projection_substitution rho P C s d l e beta :
  sub rho (selected_right_projection P C s d l e beta) =
  selected_right_projection (sub rho P) (sub rho C) (sub rho s)
    (sub rho d) (sub rho l) (sub rho e) (sub rho beta).
Proof.
  unfold selected_right_projection. rewrite subst_glue.
  cbn [sub_args map fst snd].
  rewrite !subst_thenm, !subst_identity, subst_unit_r, subst_unit_l,
    SphereTowerFormation.sphere_assoc_substitution, SphereTowerFormation.sphere_whisk_eq_substitution.
  change (sub rho (term ?c)) with (term (sub_cel rho c)).
  unfold sphere_map_equation.
  rewrite postc_substitution by discriminate. reflexivity.
Qed.

Local Lemma selected_right_projection_typed Sigma Gamma P C s d l e beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (maps [P] C)) ->
  derivable Sigma (j_tm Gamma d (maps [C] P)) ->
  derivable Sigma (j_tm Gamma l (maps [P] C)) ->
  derivable Sigma (j_tm Gamma beta (eqT (maps [C] C) (thenm C P C d l) (id_ob C))) ->
  derivable Sigma (j_tm Gamma e (eqT (maps [P] P) (thenm P C P s d) (id_ob P))) ->
  derivable Sigma (j_tm Gamma (selected_right_projection P C s d l e beta)
    (eqT (maps [P] C) s l)).
Proof.
  intros checked Pt Ct st dt lt bt et.
  pose proof (derivable_registry_extension [] Sigma _ selected_right_projection_template) as template.
  assert (args : derivable Sigma (j_sub Gamma [e;beta;d;l;s;C;P] projection_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold projection_context.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Pt). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args template) as actual.
  rewrite selected_right_projection_substitution, subst_eqT in actual.
  exact actual.
Qed.

Definition absolute_prop_readback C s e :=
  let P := absolute_parallel_apex 1 1 C in
  let a := absolute_prop_leg true C in let b := absolute_prop_leg false C in
  let d := absolute_prop_delta C in let T := maps [P] C in
  let sa := selected_right_projection P C s d a e (absolute_prop_delta_projection true C) in
  let sb := selected_right_projection P C s d b e (absolute_prop_delta_projection false C) in
  let backwards := equality_path_rebase false 1 T a a s (reflT T a) sa in
  equality_path_rebase true 1 T a s b backwards sb.

Theorem absolute_prop_readback_typed Sigma Gamma C s e :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc 1 1 C))) ->
  derivable Sigma (j_tm Gamma e (snd (trunc 1 1 C) s)) ->
  derivable Sigma (j_tm Gamma (absolute_prop_readback C s e) (absolute_parallel_cmp 1 1 C 0)).
Proof.
  intros checked Ct st et.
  destruct (absolute_parallel_generators_typed Sigma Gamma 1 1 C checked ltac:(lia) Ct) as [Pt legs].
  destruct (legs 0 ltac:(lia)) as [left right].
  set (P := absolute_parallel_apex 1 1 C).
  set (a := absolute_prop_leg true C).
  set (b := absolute_prop_leg false C).
  set (T := maps [P] C).
  change (derivable Sigma (j_tm Gamma a T)) in left.
  change (derivable Sigma (j_tm Gamma b T)) in right.
  change (derivable Sigma (j_tm Gamma s T)) in st.
  pose proof (absolute_prop_delta_typed Sigma Gamma C checked Ct) as dt.
  pose proof (absolute_prop_delta_projection_typed Sigma Gamma true C checked Ct) as ba.
  pose proof (absolute_prop_delta_projection_typed Sigma Gamma false C checked Ct) as bb.
  pose proof (selected_right_projection_typed Sigma Gamma P C s (absolute_prop_delta C) a e
    (absolute_prop_delta_projection true C) checked Pt Ct st dt left ba et) as sa.
  pose proof (selected_right_projection_typed Sigma Gamma P C s (absolute_prop_delta C) b e
    (absolute_prop_delta_projection false C) checked Pt Ct st dt right bb et) as sb.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked st)) as Tt.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  assert (id_t : derivable Sigma (j_tm Gamma (reflT T a) (eqT T a a))).
  { unfold reflT. apply (refl_at_typed Sigma Gamma 1 T a a).
    exact (equality_type_formation_at_last_gap Sigma Gamma T a a Tt left left). }
  unfold absolute_prop_readback. fold P a b T.
  change (absolute_parallel_cmp 1 1 C 0) with (cell Eq 1 T a b).
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.
