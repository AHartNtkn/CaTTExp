(* Extensionality at the native carrier of a formed absolute parallel cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta CarrierSourceFormation ConeSubstitution ContractionReflexivity EqualityCongruenceTyping
  EqualityPathTransport EqualityTelescopeFormation JudgmentPresentations LiftCarrierFormation OrdinaryLastLiftFormation Presupposition
  ResultTypeFormation RenamingSound RuleWidths SimultaneousWhiskDiskTyping SourceSubstitution StructuredSource SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition absolute_parallel_cone_eta g m C σ h :=
  let P := parallel_sg g m C in
  let A := maps [last σ (var 0)] (absolute_parallel_apex g m C) in
  let t := lft P σ 0 in let k := sg_mor P in
  con (ordinary_motive (eLift P σ))
    (eqT (wk_ty k A) (wk k t) (var (k-1)))
    (reflT A t) h.


Local Lemma absolute_parallel_morphism_carrier g m C σ :
  length σ = S (2*m) ->
  let P := parallel_sg g m C in
  nth_error (mor_ctx P σ (gens P) (one_mor Last (entries P) σ)) (sg_mor P - 1) =
  Some (maps [last σ (var 0)] (absolute_parallel_apex g m C)).
Proof.
  intros width P.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & shape & len & fields).
  assert (mor_later : total mor_size later = total entry_size later).
  { clear shape len. induction fields as [|e later tag fields IH]; [reflexivity|]. destruct e; cbn in *; try contradiction; congruence. }
  assert (mor_width : sg_mor P = S (2*m)).
  { unfold sg_mor, P. rewrite shape, CarrierSourceFormation.total_app, mor_later, len. cbn; lia. }
  replace (sg_mor P - 1) with (total mor_size later) by (rewrite mor_width, mor_later, len; lia).
  assert (shape_P : P = Sg Last (later ++ [carrier])).
  { exact (f_equal (Sg Last) shape). }
  rewrite shape_P at 1.
  rewrite (CarrierSourceFormation.mor_ctx_carrier_binding Last later [] σ (gens P) _).
  cbn [total mor_size]. rewrite !StructuredSource.map_wk_zero, len.
  rewrite (AbsolutePositiveDelta.nth_parallel_last _ _ width).
  unfold P. rewrite (AbsolutePositiveDelta.parallel_last_from_gen _ (2*m)); [reflexivity|].
  apply AbsoluteParallelTyping.parallel_size.
Qed.

Theorem absolute_parallel_cone_eta_typed Sigma Gamma g m C σ h :
  definitions_ok Sigma ->
  last_signature_over Sigma Gamma (entries (parallel_sg g m C)) ->
  derivable Sigma (j_args Gamma σ (sg_ctx (entries (parallel_sg g m C)))) ->
  let P := parallel_sg g m C in
  derivable Sigma (j_args Gamma h (mor_ctx P σ (gens P) (one_mor Last (entries P) σ))) ->
  derivable Sigma (j_tm Gamma (absolute_parallel_cone_eta g m C σ h)
    (eqT (maps [last σ (var 0)] (absolute_parallel_apex g m C)) (lft P σ 0) (last h (var 0)))).
Proof.
  intros checked formed model P morph.
  set (t := lft P σ 0).
  set (A := maps [last σ (var 0)] (absolute_parallel_apex g m C)).
  set (D := mor_ctx P σ (gens P) (one_mor Last (entries P) σ)).
  set (k := sg_mor P).
  set (B := eqT (wk_ty k A) (wk k t) (var (k-1))).
  assert (model_len : length σ = S (2*m)).
  { rewrite (arguments_length _ _ _ _ model), sg_ctx_length.
    change (sg_size P = S (2*m)). apply AbsoluteParallelTyping.parallel_size. }
  pose proof (absolute_parallel_morphism_carrier g m C σ model_len) as location.
  cbv zeta in location. fold P D k A in location.
  assert (lenD : length D = k) by apply mor_ctx_length.
  assert (positive : 0 < k).
  { pose proof (nth_error_Some D (k-1)) as bound.
    rewrite location, lenD in bound. assert (k-1 < k) by (apply (Logic.proj1 bound); discriminate). lia. }
  pose proof (AbsolutePositiveDelta.parallel_lift_carrier_typed Sigma Gamma g m C σ formed model) as tt.
  fold P t A in tt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) as At.
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last _) formed) as signature_premises.
  apply arguments_premises_iff in model as (ps & row & prem).
  fold P in row, prem.
  set (K := Contraction (j_side (s_signature P) :: sg_ok Gamma P ++ ps) D
    (lifts P σ k) (fun T => j_side (s_maps T))).
  assert (contract_row : contracts_to Gamma (eLift P σ) = Some K).
  { cbn [contracts_to]. now rewrite row. }
  assert (contract_prem : Forall (derivable Sigma) (premises K)).
  { unfold K. cbn [premises]. rewrite app_comm_cons, Forall_app. now split. }
  assert (contract : telescope_contracts Sigma Gamma (eLift P σ) D (lifts P σ k)).
  { exact (telescope_contraction Sigma Gamma _ K contract_row contract_prem). }
  destruct (lift_contraction_formation Sigma Gamma Last (entries P) σ D (lifts P σ k) checked contract)
    as [frame point].
  assert (motive : derivable Sigma (j_ty (D ++ Gamma) B)).
  { unfold B. rewrite <- lenD.
    apply equality_type_formation_at_last_gap.
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked _ _ _ _ checked frame At).
    - exact (weaken_typed_term_aligned _ _ _ _ _ checked frame tt).
    - rewrite lenD.
      assert (found : nth_error (D ++ Gamma) (k-1) = Some A).
      { rewrite nth_error_app1 by lia. exact location. }
      pose proof (variable_derivable _ _ _ A frame found) as vari.
      now replace (S (k-1)) with k in vari by lia. }
  assert (instance : forall l, length l = k ->
    B[^ l] = eqT A t (last l (var 0))).
  { intros l len. unfold B. rewrite subst_eqT.
    rewrite <- len at 1 2 3.
    rewrite EqualityCongruenceTyping.cancel_type_weakening, SourceSubstitution.subst_args_cancel_wk.
    assert (last_idx : length l = S (length l - 1)) by lia.
    change (eqT A t (at_ l (length l - 1)) = eqT A t (last l (var 0))).
    unfold at_. rewrite (nth_indep _ _ (var 0)) by lia.
    now apply (f_equal (eqT A t)), (AbsolutePositiveDelta.nth_parallel_last l), last_idx. }
  assert (lifts_last : last (lifts P σ k) (var 0) = t).
  { assert (len : length (lifts P σ k) = S (k-1)).
    { unfold lifts. rewrite length_map,length_rev,length_seq. lia. }
    rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ len).
    unfold lifts, t.
    rewrite (nth_indep _ _ (lft P σ 0)) by (rewrite length_map, length_rev, length_seq; lia).
    rewrite map_nth, rev_nth by (rewrite length_seq; lia).
    rewrite length_seq, seq_nth by lia. f_equal; lia. }
  assert (seed : derivable Sigma (j_tm Gamma (reflT A t) (B[^ lifts P σ k]))).
  { rewrite instance, lifts_last.
    - exact (refl_at_typed Sigma Gamma 1 A t t
        (equality_type_formation_at_last_gap Sigma Gamma A t t At tt tt)).
    - unfold lifts. now rewrite length_map,length_rev,length_seq. }
  change (derivable Sigma (j_tm Gamma (con (ordinary_motive (eLift P σ)) B (reflT A t) h)
    (eqT A t (last h (var 0))))).
  fold D in morph.
  rewrite <- instance by (now rewrite (arguments_length _ _ _ _ morph), lenD).
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite contract_row; reflexivity|].
  apply Forall_app. split; [exact contract_prem|].
  change (Forall (derivable Sigma) [j_ty (D ++ Gamma) B; j_side (s_maps B);
    j_tm Gamma (reflT A t) (B[^ lifts P σ k]); j_args Gamma h D]).
  constructor; [exact motive|]. constructor.
  - apply (derive Sigma _ []); [apply r_side|constructor]. exact I.
  - constructor; [exact seed|]. constructor; [exact morph|constructor].
Qed.

Definition absolute_parallel_universal_eta g m C :=
  let P := parallel_sg g m C in
  let σ := gens P in
  absolute_parallel_cone_eta g m C σ (one_mor Last (entries P) σ).

Local Lemma last_one_morphism later σ :
  Forall (fun e => match e with field _ _ => True | _ => False end) later ->
  length σ = S (total entry_size later) ->
  last (one_mor Last (later ++ [carrier]) σ) (var 0) = id_ob (last σ (var 0)).
Proof.
  intros fields. revert σ.
  induction fields as [|e later head fields IH]; intros σ width.
  - destruct σ as [|a [|b σ]]; try discriminate. reflexivity.
  - destruct e; try contradiction.
    destruct σ as [|a σ]; try discriminate.
    assert (tail_width : length σ = S (total entry_size later)) by (injection width; trivial).
    cbn [one_mor app entry_size skipn mor_size seq fold_left].
    assert (nonempty_σ : σ <> []) by (intro nil; rewrite nil in tail_width; discriminate).
    assert (nonempty_one : one_mor Last (later ++ [carrier]) σ <> []).
    { intro nil. pose proof (IH σ tail_width) as last_id. rewrite nil in last_id. discriminate. }
    destruct σ as [|b σ]; [contradiction|].
    pose proof (IH (b :: σ) tail_width) as last_id.
    destruct (one_mor Last (later ++ [carrier]) (b :: σ)); [contradiction|].
    exact last_id.
Qed.

Theorem absolute_parallel_universal_eta_typed Sigma Gamma g m C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g m C in
  let A := absolute_parallel_apex g m C in
  derivable Sigma (j_tm Gamma (absolute_parallel_universal_eta g m C)
    (eqT (maps [A] A) (lft P (gens P) 0) (id_ob A))).
Proof.
  intros checked gap Ct P A.
  set (es := entries P).
  set (σ := gens P).
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  fold P es in formed.
  pose proof (generated_structure_typed Sigma Gamma Last es formed) as generated.
  change (derivable Sigma (j_args Gamma σ (sg_ctx es))) in generated.
  pose proof (formed_signature_placement_in_any Sigma Gamma Last es formed) as placement.
  pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff Sigma Gamma Last es) formed)) as premises.
  pose proof (formed_signature_morphism_formation Sigma Gamma Last es checked formed Gamma σ σ
    placement premises generated generated) as [_ identity].
  fold P in identity.
  pose proof (absolute_parallel_cone_eta_typed Sigma Gamma g m C σ _ checked formed generated identity) as eta.
  fold P es in eta.
  assert (size : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  assert (len : length σ = S (2*m)).
  { unfold σ, gens. now rewrite length_map,length_rev,length_seq,size. }
  assert (carrier : last σ (var 0) = A).
  { rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ len).
    exact (AbsolutePositiveDelta.parallel_last_from_gen P (2*m) size). }
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as (later & shape & width & fields).
  fold P es in shape.
  assert (apex_identity : last (one_mor Last es σ) (var 0) = id_ob A).
  { rewrite shape, last_one_morphism, carrier; try assumption; try reflexivity. now rewrite width. }
  rewrite carrier, apex_identity in eta.
  exact eta.
Qed.

Definition absolute_parallel_morphism_to_identity g m C h :=
  let P := parallel_sg g m C in let σ := gens P in
  let A := absolute_parallel_apex g m C in let T := maps [A] A in
  let t := lft P σ 0 in let f := last h (var 0) in
  let first := absolute_parallel_cone_eta g m C σ h in
  let second := absolute_parallel_universal_eta g m C in
  let reverse := equality_path_rebase false 1 T f f t (reflT T f) first in
  equality_path_rebase true 1 T f t (id_ob A) reverse second.

Theorem absolute_parallel_morphism_to_identity_typed Sigma Gamma g m C h :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := parallel_sg g m C in let σ := gens P in
  derivable Sigma (j_args Gamma h (mor_ctx P σ σ (one_mor Last (entries P) σ))) ->
  let A := absolute_parallel_apex g m C in
  derivable Sigma (j_tm Gamma (absolute_parallel_morphism_to_identity g m C h)
    (eqT (maps [A] A) (last h (var 0)) (id_ob A))).
Proof.
  intros checked gap Ct P σ morph A.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  fold P in formed.
  pose proof (generated_structure_typed Sigma Gamma Last (entries P) formed) as generated.
  change (derivable Sigma (j_args Gamma σ (sg_ctx (entries P)))) in generated.
  pose proof (absolute_parallel_cone_eta_typed Sigma Gamma g m C σ _ checked formed generated morph) as first.
  pose proof (absolute_parallel_universal_eta_typed Sigma Gamma g m C checked gap Ct) as second.
  assert (size : sg_size P = S (2*m)) by apply AbsoluteParallelTyping.parallel_size.
  assert (len : length σ = S (2*m)).
  { unfold σ, gens. now rewrite length_map,length_rev,length_seq,size. }
  assert (carrier : last σ (var 0) = A).
  { rewrite <- (AbsolutePositiveDelta.nth_parallel_last _ _ len).
    exact (AbsolutePositiveDelta.parallel_last_from_gen P (2*m) size). }
  rewrite carrier in first. cbv zeta in second.
  fold P σ A in first,second.
  set (T := maps [A] A).
  set (t := lft P σ 0).
  set (f := last h (var 0)).
  set (a := absolute_parallel_cone_eta g m C σ h).
  set (b := absolute_parallel_universal_eta g m C).
  change (derivable Sigma (j_tm Gamma a (cell Eq 1 T t f))) in first.
  change (derivable Sigma (j_tm Gamma b (cell Eq 1 T t (id_ob A)))) in second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked first)) as first_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked second)) as second_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ first_type) as [tt ft].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ second_type) as [_ identity].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) as Tt.
  assert (valid : derivable Sigma (j_side (s_gap Eq 1 T))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  assert (at_f : derivable Sigma (j_tm Gamma (reflT T f) (cell Eq 1 T f f))).
  { exact (refl_at_typed Sigma Gamma 1 T f f
      (equality_type_formation_at_last_gap Sigma Gamma T f f Tt ft ft)). }
  unfold absolute_parallel_morphism_to_identity. fold P σ A T t f a b.
  change (eqT T f (id_ob A)) with (cell Eq 1 T f (id_ob A)).
  eapply equality_path_rebase_typed; try eassumption.
  eapply equality_path_rebase_typed; eassumption.
Qed.

Theorem absolute_positive_section_from_morphism Sigma Gamma g n C s h :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma s (fst (trunc g (S (S n)) C))) ->
  let m := S (S n) in
  let P := parallel_sg g m C in let σ := gens P in let A := absolute_parallel_apex g m C in
  derivable Sigma (j_args Gamma h (mor_ctx P σ σ (one_mor Last (entries P) σ))) ->
  last h (var 0) = thenm A (cell_object g n C) A s (delta g m C) ->
  derivable Sigma (j_tm Gamma (absolute_parallel_morphism_to_identity g m C h)
    (snd (trunc g m C) s)).
Proof.
  intros checked gap Ct st m P σ A morph apex.
  pose proof (absolute_parallel_morphism_to_identity_typed Sigma Gamma g m C h checked gap Ct morph) as eta.
  rewrite apex in eta.
  unfold trunc,m in *. replace (S (S n) - 2) with n by lia.
  exact eta.
Qed.
