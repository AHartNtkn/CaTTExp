(* Reassemble the exact absolute zero section from its two universal comparisons. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelAppend AbsoluteParallelConeEta AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDelta AbsolutePropositionReassembly AbsoluteTruncationContractibleAppend RecordedSourceActions AbsoluteZeroConeSample AbsoluteZeroForward
  AbsolutePositiveForward AbsoluteZeroSectionArrow AbsoluteZeroSectionMorphism AbsoluteZeroSectionMorphismApply ProductProjectionTyping UnaryArrowTransport.
Import ListNotations.

Definition absolute_zero_section g C := absolute_parallel_left g 2 C 0.

Definition absolute_zero_section_morphism side C p q :=
  let g := gap_at side in
  let P := absolute_parallel_apex g 2 C in
  let a := absolute_zero_section g C in let b := absolute_parallel_right g 2 C 0 in
  let z := absolute_parallel_left g 2 C 1 in let t := absolute_parallel_right g 2 C 1 in
  let d := delta g 2 C in let h := thenm P C P a d in
  let I := moved_native_identity g P C a b p in
  let zc := absolute_zero_top_on_cone side P C a b z I q in
  let tc := absolute_zero_top_on_cone side P C a b t I q in
  let alpha := AbsolutePropositionReassembly.absolute_prop_retract_leg P C a d a
    (AbsoluteZeroForward.zero_delta_beta true g C) in
  zero_section_native_morphism side P C a b z t h p alpha zc tc.

Definition absolute_zero_section_equation side C p q :=
  absolute_parallel_morphism_to_identity (gap_at side) 2 C (absolute_zero_section_morphism side C p q).

Local Opaque zero_section_native_morphism absolute_zero_top_on_cone AbsolutePropositionReassembly.absolute_prop_retract_leg.

Theorem absolute_zero_section_typed Sigma Gamma side C p q :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma C star) ->
  let g := gap_at side in
  derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g 2 C 0)) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g 2 C 1)) ->
  derivable Sigma (j_tm Gamma (absolute_zero_section g C) (fst (trunc g 2 C))) /\
  derivable Sigma (j_tm Gamma (absolute_zero_section_equation side C p q)
    (snd (trunc g 2 C) (absolute_zero_section g C))).
Proof.
  intros checked Ct g pt qt.
  assert (gap : g <= 1) by (destruct side; cbn; lia).
  destruct (absolute_parallel_generators_typed Sigma Gamma g 2 C checked gap Ct) as [Pt legs].
  destruct (legs 0 ltac:(lia)) as [atyp bt].
  destruct (legs 1 ltac:(lia)) as [zt tt].
  set (P := absolute_parallel_apex g 2 C).
  set (a := absolute_zero_section g C).
  set (b := absolute_parallel_right g 2 C 0).
  set (z := absolute_parallel_left g 2 C 1).
  set (t := absolute_parallel_right g 2 C 1).
  set (d := delta g 2 C).
  set (h := thenm P C P a d).
  change (derivable Sigma (j_tm Gamma a (maps [P] C))) in atyp.
  change (derivable Sigma (j_tm Gamma b (maps [P] C))) in bt.
  change (derivable Sigma (j_tm Gamma z (unary_arrow g P C a b))) in zt.
  change (derivable Sigma (j_tm Gamma t (unary_arrow g P C a b))) in tt.
  change (derivable Sigma (j_tm Gamma p (eqT (maps [P] C) a b))) in pt.
  split; [exact atyp|].
  pose proof (absolute_positive_delta_typed Sigma Gamma g 0 C checked gap Ct) as dt.
  change (derivable Sigma (j_tm Gamma d (maps [C] P))) in dt.
  assert (ht : derivable Sigma (j_tm Gamma h (maps [P] P))).
  { unfold h. now apply thenm_typed. }
  pose proof (AbsolutePropositionReassembly.absolute_prop_retract_leg_typed Sigma Gamma P C a d a _
    checked Pt Ct atyp dt atyp (AbsoluteZeroForward.zero_delta_beta_typed Sigma Gamma true g C checked gap Ct)) as alpha.
  fold h in alpha.
  pose proof (moved_native_identity_typed Sigma Gamma g P C a b p checked gap Pt Ct atyp bt pt) as It.
  pose proof (absolute_zero_top_on_cone_typed Sigma Gamma side P C a b z _ q checked Pt Ct atyp bt zt It qt) as zc.
  pose proof (absolute_zero_top_on_cone_typed Sigma Gamma side P C a b t _ q checked Pt Ct atyp bt tt It qt) as tc.
  pose proof (zero_section_native_morphism_typed Sigma Gamma side P C a b z t h p _ _ _
    checked Pt Ct atyp bt zt tt ht pt alpha zc tc) as morph.
  assert (model : gens (parallel_sg g 2 C) = [t;z;b;a;P]).
  { unfold gens. rewrite AbsoluteParallelTyping.parallel_size. reflexivity. }
  rewrite <- model in morph.
  change (derivable Sigma (j_args Gamma (absolute_zero_section_morphism side C p q)
    (mor_ctx (parallel_sg g 2 C) (gens (parallel_sg g 2 C)) (gens (parallel_sg g 2 C))
      (one_mor Last (entries (parallel_sg g 2 C)) (gens (parallel_sg g 2 C)))))) in morph.
  unfold absolute_zero_section_equation. fold g.
  exact (absolute_positive_section_from_morphism Sigma Gamma g 0 C a _ checked gap Ct atyp morph eq_refl).
Qed.

Theorem absolute_zero_truncation_iff Sigma Gamma g C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  (exists s e, derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) /\
    derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s))) <->
  (exists p q, derivable Sigma (j_tm Gamma p (absolute_parallel_cmp g 2 C 0)) /\
    derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g 2 C 1))).
Proof.
  intros checked gap Ct. split.
  - intros (s & e & st & et).
    exists (AbsoluteZeroForward.absolute_zero_first_readback g C s e),
      (absolute_positive_directed_readback g 0 1 C s e).
    exact (absolute_zero_raw_to_fields Sigma Gamma g C s e checked gap Ct st et).
  - intros (p & q & pt & qt).
    destruct g as [|[|g]]; try lia.
    + exists (absolute_zero_section 0 C), (absolute_zero_section_equation Before C p q).
      exact (absolute_zero_section_typed Sigma Gamma Before C p q checked Ct pt qt).
    + exists (absolute_zero_section 1 C), (absolute_zero_section_equation After C p q).
      exact (absolute_zero_section_typed Sigma Gamma After C p q checked Ct pt qt).
Qed.

Theorem append_absolute_zero_truncation_iff Sigma Gamma es i g args :
  definitions_ok Sigma -> g <= 1 ->
  first_signature_over Sigma Gamma es -> carrier_at es i ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let C := at_ args i in
  (exists s e, derivable Sigma (j_tm Gamma s (fst (trunc g 2 C))) /\
    derivable Sigma (j_tm Gamma e (snd (trunc g 2 C) s))) <->
  (exists p q, derivable Sigma (j_args Gamma (q :: p :: args)
    (sg_ctx (append_absolute_parallel_pair es i g 0)))).
Proof.
  intros checked gap formed carrier model C. split.
  - intros (s & e & st & et).
    exists (AbsoluteZeroForward.absolute_zero_first_readback g C s e),
      (absolute_positive_directed_readback g 0 1 C s e).
    exact (append_absolute_zero_from_raw Sigma Gamma es i g args checked gap formed carrier model s e st et).
  - intros (p & q & ext).
    apply append_absolute_parallel_pair_arguments_iff in ext as [_ [pt qt]].
    pose proof (AbsoluteTruncationContractibleAppend.absolute_carrier_context Sigma Gamma es i formed carrier) as generic.
    pose proof (substitute_relative_term _ _ _ _ _ _ checked model generic) as Ct.
    change (derivable Sigma (j_tm Gamma C star)) in Ct.
    apply (Logic.proj2 (absolute_zero_truncation_iff Sigma Gamma g C checked gap Ct)).
    now exists p,q.
Qed.
