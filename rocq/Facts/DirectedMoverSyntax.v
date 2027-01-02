(* Template frame for moving a directed cell between two directed boundary towers. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ContractionTrace FiniteSubstitution Presupposition RenamingSyntax SimultaneousWhiskDiskTyping
  ReflexivityTemplate RenamingInduction SourceSubstitution Substitution SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Record directed_mover_frame := DirectedMoverFrame {
  mover_context : list ty;
  mover_source : ty;
  mover_target : ty
}.

(* All types in the record live over its complete frame. *)
Definition directed_mover_base :=
  DirectedMoverFrame [star;star] (maps [var 1] (var 0)) (maps [var 1] (var 0)).

Definition directed_move_in_frame (F : directed_mover_frame) z offset :=
  let D := mover_source F :: mover_context F in
  coh D (wk_ty 1 (mover_target F)) (z :: vs offset (length (mover_context F))).

Definition directed_mover_extend g (F : directed_mover_frame) :=
  let A := mover_source F in
  let B := mover_target F in
  let first := directed_move_in_frame F (var 3) 4 in
  let second := directed_move_in_frame F (var 3) 5 in
  let p := cell Eq g (wk_ty 4 B) first (var 1) in
  let q := cell Eq g (wk_ty 5 B) second (var 1) in
  DirectedMoverFrame
    (q :: p :: wk_ty 3 B :: wk_ty 2 B :: wk_ty 1 A :: A :: mover_context F)
    (cell To g (wk_ty 6 A) (var 5) (var 4))
    (cell To g (wk_ty 6 B) (var 3) (var 2)).

Fixpoint directed_mover g depth :=
  match depth with
  | 0 => directed_mover_base
  | S depth => directed_mover_extend g (directed_mover g depth)
  end.

Local Lemma mover_drop_input B z s : (wk_ty 1 B)[^ (z::s)] = B[^ s].
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp B _ _ (at_ s)).
  - reflexivity.
  - intros i. change (at_ (z::s) (S i) = at_ s i). reflexivity.
Qed.

Theorem directed_move_instance_typed Sigma Gamma F z s :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (mover_context F) (mover_source F)) ->
  derivable Sigma (j_ty (mover_context F) (mover_target F)) ->
  coherent (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) ->
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_tm Gamma z ((mover_source F)[^ s])) ->
  derivable Sigma (j_tm Gamma
    (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (z::s))
    ((mover_target F)[^ s])).
Proof.
  intros checked source target coherent_frame args input.
  assert (ctx : derivable Sigma (j_ctx (mover_source F :: mover_context F))).
  { now apply reflexivity_context_extend. }
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma _ [mover_source F] _ checked ctx target) as raised.
  assert (with_input : derivable Sigma (j_sub Gamma (z::s) (mover_source F :: mover_context F))).
  { apply substitution_iff. split; [exact ctx|]. apply arguments_ext_iff.
    apply substitution_iff in args as [_ args]. now split. }
  rewrite <- (mover_drop_input _ z s).
  exact (reflexivity_apply_coherence Sigma Gamma _ _ _ raised coherent_frame with_input).
Qed.

Local Lemma mover_shifted_instance (F P : list ty) A :
  scoped_ty (length F) A ->
  A[^ vs (length P) (length F)] = wk_ty (length P) A.
Proof.
  intro scope. unfold wk_ty. rewrite ren_ty_as_sub.
  eapply sub_ty_agree; [exact scope|].
  intros i bound. now apply SubstitutionJudgment.variable_list_at.
Qed.

Theorem directed_move_slot_typed Sigma F P z :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (mover_context F) (mover_source F)) ->
  derivable Sigma (j_ty (mover_context F) (mover_target F)) ->
  coherent (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) ->
  let D := P ++ mover_context F in
  derivable Sigma (j_ctx D) ->
  derivable Sigma (j_tm D z (wk_ty (length P) (mover_source F))) ->
  derivable Sigma (j_tm D (directed_move_in_frame F z (length P))
    (wk_ty (length P) (mover_target F))).
Proof.
  intros checked source target coherent_frame D ctx input.
  pose proof (Logic.proj2 (checked_type_scope Sigma checked _ _ source)) as source_scope.
  pose proof (Logic.proj2 (checked_type_scope Sigma checked _ _ target)) as target_scope.
  pose proof (type_context _ _ _ source) as Fctx.
  pose proof (checked_context_scope Sigma checked _ Fctx) as Fscope.
  assert (args : derivable Sigma (j_sub D (vs (length P) (length (mover_context F))) (mover_context F))).
  { apply substitution_iff. split; [exact Fctx|].
    exact (SubstitutionJudgment.substitution_variable_suffix Sigma _ P ctx Fscope). }
  rewrite <- (mover_shifted_instance _ P _ target_scope).
  unfold directed_move_in_frame. apply directed_move_instance_typed; try eassumption.
  now rewrite mover_shifted_instance.
Qed.

Theorem directed_mover_extend_formed Sigma g F :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (mover_context F) (mover_source F)) ->
  derivable Sigma (j_ty (mover_context F) (mover_target F)) ->
  coherent (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) ->
  side_holds (s_gap To g (mover_source F)) ->
  side_holds (s_gap To g (mover_target F)) ->
  side_holds (s_gap Eq g (mover_target F)) ->
  let G := directed_mover_extend g F in
  derivable Sigma (j_ty (mover_context G) (mover_source G)) /\
  derivable Sigma (j_ty (mover_context G) (mover_target G)).
Proof.
  intros checked source target prev_coherent sgap tgap egap G.
  set (D := mover_context F).
  set (A := mover_source F). set (B := mover_target F).
  set (F2 := [wk_ty 1 A; A]).
  set (F3 := wk_ty 2 B :: F2).
  set (F4 := wk_ty 3 B :: F3).
  assert (D1 : derivable Sigma (j_ctx (A::D))) by now apply reflexivity_context_extend.
  assert (D2 : derivable Sigma (j_ctx (F2 ++ D))).
  { apply reflexivity_context_extend.
    exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D [A] A checked D1 source). }
  assert (D3 : derivable Sigma (j_ctx (F3 ++ D))).
  { apply reflexivity_context_extend.
    exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F2 B checked D2 target). }
  assert (D4 : derivable Sigma (j_ctx (F4 ++ D))).
  { apply reflexivity_context_extend.
    exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F3 B checked D3 target). }
  assert (x : derivable Sigma (j_tm (F4 ++ D) (var 3) (wk_ty 4 A))) by
    exact (variable_derivable Sigma _ 3 A D4 eq_refl).
  pose proof (directed_move_slot_typed Sigma F F4 (var 3)
    checked source target prev_coherent D4 x) as moved_x.
  assert (x' : derivable Sigma (j_tm (F4 ++ D) (var 1) (wk_ty 4 B))).
  { pose proof (variable_derivable Sigma _ 1 (wk_ty 2 B) D4 eq_refl) as t.
    change (derivable Sigma (j_tm (F4 ++ D) (var 1) (wk_ty 2 (wk_ty 2 B)))) in t.
    now rewrite wk_ty_plus in t. }
  set (p := cell Eq g (wk_ty 4 B) (directed_move_in_frame F (var 3) 4) (var 1)).
  assert (pt : derivable Sigma (j_ty (F4 ++ D) p)).
  { apply reflexivity_cell_formation; try assumption.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F4 B checked D4 target).
    - unfold wk_ty. now apply rename_gap. }
  set (F5 := p :: F4).
  assert (D5 : derivable Sigma (j_ctx (F5 ++ D))) by now apply reflexivity_context_extend.
  assert (y : derivable Sigma (j_tm (F5 ++ D) (var 3) (wk_ty 5 A))).
  { pose proof (variable_derivable Sigma _ 3 (wk_ty 1 A) D5 eq_refl) as t.
    change (derivable Sigma (j_tm (F5 ++ D) (var 3) (wk_ty 4 (wk_ty 1 A)))) in t.
    now rewrite wk_ty_plus in t. }
  pose proof (directed_move_slot_typed Sigma F F5 (var 3)
    checked source target prev_coherent D5 y) as moved_y.
  assert (y' : derivable Sigma (j_tm (F5 ++ D) (var 1) (wk_ty 5 B))).
  { pose proof (variable_derivable Sigma _ 1 (wk_ty 3 B) D5 eq_refl) as t.
    change (derivable Sigma (j_tm (F5 ++ D) (var 1) (wk_ty 2 (wk_ty 3 B)))) in t.
    now rewrite wk_ty_plus in t. }
  set (q := cell Eq g (wk_ty 5 B) (directed_move_in_frame F (var 3) 5) (var 1)).
  assert (qt : derivable Sigma (j_ty (F5 ++ D) q)).
  { apply reflexivity_cell_formation; try assumption.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F5 B checked D5 target).
    - unfold wk_ty. now apply rename_gap. }
  set (F6 := q :: F5).
  assert (D6 : derivable Sigma (j_ctx (F6 ++ D))) by now apply reflexivity_context_extend.
  change (derivable Sigma (j_ty (F6 ++ D) (cell To g (wk_ty 6 A) (var 5) (var 4))) /\
    derivable Sigma (j_ty (F6 ++ D) (cell To g (wk_ty 6 B) (var 3) (var 2)))).
  split; apply reflexivity_cell_formation.
  - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F6 A checked D6 source).
  - exact (variable_derivable Sigma _ 5 A D6 eq_refl).
  - pose proof (variable_derivable Sigma _ 4 (wk_ty 1 A) D6 eq_refl) as t.
    change (derivable Sigma (j_tm (F6 ++ D) (var 4) (wk_ty 5 (wk_ty 1 A)))) in t.
    now rewrite wk_ty_plus in t.
  - unfold wk_ty. now apply rename_gap.
  - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma D F6 B checked D6 target).
  - pose proof (variable_derivable Sigma _ 3 (wk_ty 2 B) D6 eq_refl) as t.
    change (derivable Sigma (j_tm (F6 ++ D) (var 3) (wk_ty 4 (wk_ty 2 B)))) in t.
    now rewrite wk_ty_plus in t.
  - pose proof (variable_derivable Sigma _ 2 (wk_ty 3 B) D6 eq_refl) as t.
    change (derivable Sigma (j_tm (F6 ++ D) (var 2) (wk_ty 3 (wk_ty 3 B)))) in t.
    now rewrite wk_ty_plus in t.
  - unfold wk_ty. now apply rename_gap.
Qed.

Local Lemma mover_slot_misses F y z offset :
  y < z -> y < offset -> misses y (directed_move_in_frame F (var z) offset).
Proof.
  intros above_z above_offset.
  destruct z as [|z], offset as [|offset]; try lia.
  exists (directed_move_in_frame F (var z) offset).
  unfold directed_move_in_frame, ren. cbn [tr_tm map].
  assert (z_shift : skip y z = S z).
  { unfold skip. destruct (Nat.ltb_spec z y); [lia|reflexivity]. }
  rewrite z_shift. f_equal.
  unfold vs. rewrite map_map.
  rewrite <- seq_shift, map_map. f_equal.
  apply map_ext_in. intros i inside.
  apply in_seq in inside.
  change (var (skip y i) = var (S i)).
  unfold skip. destruct (Nat.ltb_spec i y); [lia|reflexivity].
Qed.

Theorem directed_move_contract_alias D st F c y z offset g B :
  In c (rest st) -> In y (rest st) -> y < z -> y < offset ->
  now D st c = cell Eq g B (directed_move_in_frame F (var z) offset) (var y) ->
  (forall i, In i (rest st) -> is_eq (now D st i) ->
    contraction_dimension (now D st i) <= contraction_dimension (now D st c)) ->
  let u := directed_move_in_frame F (var z) offset in
  step D st (State (fun i => sub (contraction_update c y g B u) (kappa st i)) (without c y (rest st))).
Proof.
  intros c_present y_present below_z below_offset found maximum u.
  unfold contraction_update.
  apply (step_at _ _ c y u g B u (var y)); try assumption.
  - now left.
  - now apply mover_slot_misses.
  - unfold u,directed_move_in_frame. discriminate.
Qed.
