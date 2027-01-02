(* Change a terminal field of an absolute parallel model along a native equality. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePositiveSectionCandidate CarrierSourceFormation CompleteSubstitution
  ConeSubstitution EqualityPointElimination EqualityTelescopeFormation MorphismTelescopeFormation
  AbsolutePositiveDiagonalComparison ContractionReflexivity ContractionReflexivityTyping RecordedSignatureSyntax RenamingSyntax ResultTypeFormation RenamingSound ResidualFormation RuleWidths SourceSubstitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition selected_pair (first : bool) (a b : tm) s :=
  if first then b :: a :: s else a :: b :: s.

Definition terminal_pair_lift first g k C s a b :=
  lft (parallel_sg g (S k) C) (selected_pair first a b s) 0.

Lemma terminal_pair_lift_typed Sigma Gamma first g k C s a b :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  derivable Sigma (j_tm Gamma a ((absolute_parallel_first_ty g k C)[^s])) ->
  derivable Sigma (j_tm Gamma b ((absolute_parallel_first_ty g k C)[^s])) ->
  derivable Sigma (j_tm Gamma (terminal_pair_lift first g k C s a b)
    (maps [last s (var 0)] (absolute_parallel_apex g (S k) C))).
Proof.
  intros checked gap Ct model atype btype.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width.
  change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  assert (nonempty : s <> []) by (intro nil; rewrite nil in width; discriminate).
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S k) C checked gap Ct) as formed.
  assert (complete : derivable Sigma (j_args Gamma (selected_pair first a b s)
    (sg_ctx (entries (parallel_sg g (S k) C))))) by
    (destruct first; now apply AbsolutePositiveDelta.pair_arguments).
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g (S k) C) as (later & shape & _).
  assert (whole : parallel_sg g (S k) C = Sg Last (later ++ [carrier])) by exact (f_equal (Sg Last) shape).
  rewrite shape in formed,complete.
  pose proof (carrier_tail_lift_typed Sigma Gamma later _ formed complete) as lift_t.
  unfold terminal_pair_lift,absolute_parallel_apex. rewrite whole.
  destruct s; [contradiction|].
  destruct first; exact lift_t.
Qed.

Local Lemma selected_pair_substitution rho first a b s :
  sub_args rho (selected_pair first a b s) =
  selected_pair first (sub rho a) (sub rho b) (sub_args rho s).
Proof. destruct first; reflexivity. Qed.

Lemma terminal_pair_lift_substitution rho first g k C s a b :
  sub rho (terminal_pair_lift first g k C s a b) =
  terminal_pair_lift first g k (sub rho C) (sub_args rho s) (sub rho a) (sub rho b).
Proof.
  unfold terminal_pair_lift.
  change (lft (sub_sg rho (parallel_sg g (S k) C)) (sub_args rho (selected_pair first a b s)) 0 =
    terminal_pair_lift first g k (sub rho C) (sub_args rho s) (sub rho a) (sub rho b)).
  now rewrite absolute_parallel_substitution,selected_pair_substitution.
Qed.

Definition terminal_pair_motive first g k C s a b :=
  let W := last s (var 0) in let Z := absolute_parallel_apex g (S k) C in
  eqT (maps [wk 1 W] (wk 1 Z))
    (wk 1 (terminal_pair_lift first g k C s a b))
    (terminal_pair_lift first g k (wk 1 C) (map (wk 1) s) (var 0) (wk 1 b)).

Local Lemma terminal_pair_motive_instance first g k C s a b x :
  (terminal_pair_motive first g k C s a b)[^ [x]] =
    eqT (maps [last s (var 0)] (absolute_parallel_apex g (S k) C))
      (terminal_pair_lift first g k C s a b) (terminal_pair_lift first g k C s x b).
Proof.
  unfold terminal_pair_motive. cbv zeta.
  rewrite subst_eqT, terminal_pair_lift_substitution.
  change (eqT (maps [sub (at_ [x]) (wk 1 (last s (var 0)))]
      (sub (at_ [x]) (wk 1 (absolute_parallel_apex g (S k) C))))
    (sub (at_ [x]) (wk 1 (terminal_pair_lift first g k C s a b)))
    (terminal_pair_lift first g k (sub (at_ [x]) (wk 1 C))
      (sub_args (at_ [x]) (map (wk 1) s)) x (sub (at_ [x]) (wk 1 b))) =
    eqT (maps [last s (var 0)] (absolute_parallel_apex g (S k) C))
      (terminal_pair_lift first g k C s a b) (terminal_pair_lift first g k C s x b)).
  assert (fixed : forall y, sub (at_ [x]) (wk 1 y) = y).
  { exact (SourceSubstitution.subst_args_cancel_wk [x]). }
  rewrite !fixed. unfold sub_args. rewrite map_map.
  assert (terms : forall y, sub (at_ [x]) (wk 1 y) = (fun y => y) y) by exact fixed.
  now rewrite (map_ext _ _ terms),map_id.
Qed.

Local Lemma terminal_pair_first_weaken g k C s :
  length s = 1+2*k ->
  (absolute_parallel_first_ty g k (wk 1 C))[^map (wk 1) s] =
    wk_ty 1 ((absolute_parallel_first_ty g k C)[^s]).
Proof.
  intro width.
  rewrite !AbsolutePositiveDelta.parallel_first_instance by (try rewrite length_map; assumption).
  unfold wk_ty. rewrite ren_ty_as_sub, AbsoluteParallelSyntax.level_type_substitution.
  assert (mapped : map (wk 1) s = sub_args (fun i => var (1+i)) s).
  { unfold sub_args. apply map_ext. intro x. apply wk_as_sub. }
  rewrite mapped, (wk_as_sub 1 C).
  rewrite SourceSubstitution.at_sub_args by lia.
  apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
  intros j inside. cbn [fst snd]. now rewrite !SourceSubstitution.at_sub_args by lia.
Qed.

Lemma last_weaken s :
  s <> [] -> last (map (wk 1) s) (var 0) = wk 1 (last s (var 0)).
Proof.
  induction s as [|x s IH]; [contradiction|].
  destruct s as [|y s]; [reflexivity|].
  intro nonempty. change (last (map (wk 1) (y::s)) (var 0) = wk 1 (last (y::s) (var 0))).
  apply IH. discriminate.
Qed.

Local Lemma terminal_pair_motive_formed Sigma Gamma first g k C s a b :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma a A) -> derivable Sigma (j_tm Gamma b A) ->
  derivable Sigma (j_ty (A::Gamma) (terminal_pair_motive first g k C s a b)).
Proof.
  intros checked gap Ct model A atype btype.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atype)) as Atype.
  assert (ctx : derivable Sigma (j_ctx (A::Gamma))) by now apply reflexivity_context_extend.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  pose proof (terminal_pair_lift_typed Sigma Gamma first g k C s a b checked gap Ct model atype btype) as lift_t.
  pose proof (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx Ct) as wC.
  pose proof (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx btype) as wb.
  pose proof (weaken_typed_term_aligned Sigma Gamma [A] _ _ checked ctx lift_t) as wl.
  pose proof (variable_derivable Sigma (A::Gamma) 0 A ctx eq_refl) as ztype.
  pose proof (weaken_relative_arguments Sigma Gamma [A] _ _ checked ctx model) as wm.
  change (derivable Sigma (j_args (A::Gamma) (map (wk 1) s)
    (sub_ctx (shift_variables 1) (sg_ctx (entries (parallel_sg g k C)))))) in wm.
  pose proof (weakened_operation_signature_context Last 1 (entries (parallel_sg g k C))
    (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C)) as display.
  change (Sg Last (entries (parallel_sg g k C))) with (parallel_sg g k C) in display.
  rewrite ConeSubstitution.wk_sg_as_sub,absolute_parallel_substitution, <- wk_as_sub in display.
  rewrite <- display in wm.
  assert (typed_z : derivable Sigma (j_tm (A::Gamma) (var 0)
    ((absolute_parallel_first_ty g k (wk 1 C))[^map (wk 1) s]))).
  { rewrite terminal_pair_first_weaken by exact width. exact ztype. }
  assert (typed_b : derivable Sigma (j_tm (A::Gamma) (wk 1 b)
    ((absolute_parallel_first_ty g k (wk 1 C))[^map (wk 1) s]))).
  { rewrite terminal_pair_first_weaken by exact width. exact wb. }
  pose proof (terminal_pair_lift_typed Sigma (A::Gamma) first g k (wk 1 C) _ _ _
    checked gap wC wm typed_z typed_b) as wr.
  rewrite last_weaken in wr by (intro nil; rewrite nil in width; discriminate).
  assert (apex : absolute_parallel_apex g (S k) (wk 1 C) =
    wk 1 (absolute_parallel_apex g (S k) C)).
  { unfold absolute_parallel_apex. rewrite (wk_as_sub 1 (gen (parallel_sg g (S k) C) 0)).
    change (gen (parallel_sg g (S k) (wk 1 C)) 0 =
      gen (sub_sg (fun i => var (1+i)) (parallel_sg g (S k) C)) 0).
    now rewrite absolute_parallel_substitution, <- wk_as_sub. }
  rewrite apex in wr.
  unfold terminal_pair_motive. cbv zeta. apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked wr)).
  - exact wl.
  - exact wr.
Qed.

Definition terminal_pair_congruence first g k C s a b x path :=
  let A := (absolute_parallel_first_ty g k C)[^s] in
  let L := terminal_pair_lift first g k C s a b in
  let B := maps [last s (var 0)] (absolute_parallel_apex g (S k) C) in
  equality_point_transport true g A a x path (terminal_pair_motive first g k C s a b) (reflT B L).

Theorem terminal_pair_congruence_typed Sigma Gamma first g k C s a b x path :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma a A) -> derivable Sigma (j_tm Gamma b A) ->
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma path (cell Eq g A a x)) ->
  derivable Sigma (j_tm Gamma (terminal_pair_congruence first g k C s a b x path)
    (eqT (maps [last s (var 0)] (absolute_parallel_apex g (S k) C))
      (terminal_pair_lift first g k C s a b) (terminal_pair_lift first g k C s x b))).
Proof.
  intros checked gap Ct model A atype btype xtype patht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atype)) as Atype.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked patht)) as pathtype.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ pathtype) as [_ [_ [_ gap_t]]].
  pose proof (terminal_pair_lift_typed Sigma Gamma first g k C s a b checked gap Ct model atype btype) as lt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as bt.
  unfold terminal_pair_congruence. fold A.
  rewrite <- terminal_pair_motive_instance.
  eapply (equality_point_transport_typed _ _ true); try eassumption.
  - eapply derive; [apply r_side|constructor]. exact gap_t.
  - now apply terminal_pair_motive_formed.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - rewrite terminal_pair_motive_instance. apply (refl_at_typed _ _ _ _ _ (terminal_pair_lift first g k C s a b)).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ bt lt lt).
Qed.
