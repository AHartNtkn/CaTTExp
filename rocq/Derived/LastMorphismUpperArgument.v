(* Read the top supplied morphism component in the unweakened signature. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes ConeSubstitution JudgmentPresentations
  MorphismTelescopeFormation OrdinaryLastLiftFormation RuleWidths SignatureScope SubstitutionJudgment.
Import ListNotations.

Theorem last_morphism_upper_argument Sigma Gamma es (source target tail : list tm) top n {m base} :
  let P := Sg Last es in
  let ones := one_mor Last es source in
  all_entries m [] [] base es ->
  scoped_sg (length Gamma) (Sg Last es) -> scoped_ctx (length Gamma) (sg_ctx es) ->
  derivable Sigma (j_args Gamma source (sg_ctx es)) ->
  derivable Sigma (j_args Gamma target (sg_ctx es)) ->
  derivable Sigma (j_args Gamma (top :: tail) (mor_ctx P source target ones)) ->
  sg_mor P = S n ->
  derivable Sigma (j_tm Gamma top (mor_ty Last es n source target tail ones)).
Proof.
  intros P ones placed scope context src tgt fields width.
  assert (tail_width : length tail = n).
  { pose proof (arguments_length _ _ _ _ fields) as widths.
    rewrite mor_ctx_length, width in widths. simpl in widths. lia. }
  unfold mor_ctx in fields. rewrite width, seq_S, rev_app_distr in fields.
  cbn [rev app map] in fields. rewrite Nat.add_0_l in fields.
  apply arguments_ext_iff in fields as [_ component].
  change (derivable Sigma (j_tm Gamma top
    ((mor_ty Last (entries (wk_sg n P)) n (map (wk n) source) (map (wk n) target) (vs 0 n) (map (wk n) ones))[^tail]))) in component.
  assert (index : n < total mor_size es) by (change (n < sg_mor P); lia).
  assert (source_width : length source = total entry_size es).
  { now rewrite (arguments_length _ _ _ _ src), sg_ctx_length. }
  assert (target_width : length target = total entry_size es).
  { now rewrite (arguments_length _ _ _ _ tgt), sg_ctx_length. }
  assert (ones_width : length ones = total mor_size es) by apply one_mor_length.
  pose proof (instantiate_indexed_morphism_type_at_placement (length Gamma) Last es n source target tail ones
    placed scope context index source_width target_width tail_width ones_width) as readout.
  fold P in readout.
  rewrite <- readout. exact component.
Qed.
