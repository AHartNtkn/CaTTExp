(* Contract both dependent inverse fields through the degeneracy lift. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveSectionComparison AbsolutePositiveDiagonalComparison
  OrdinaryMorphismFormation OrdinaryOpenMorphism RecordedSignatureSyntax PlanarPostcompositionTyping
  Presupposition ProductProjectionTyping ResidualFormation RelativeTruncationProjectedFields
  MorphismTelescopeFormation ResultTypeFormation RenamingSound RuleWidths SimultaneousWhiskTyping
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax NamedScope ReflexivityEquality
  ReflexivityTemplate SimultaneousWhiskArguments TypedRenaming AbsoluteParallelTyping AbsoluteParallelSyntax
  AbsolutePositiveDelta ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DirectedLevelPost
  DirectedIdentityTyping DirectedCellModel DirectedInverseProofTransport GenericTemplateInstantiation
  ArrowReflexivityComparison EqualityPathTransport PrefixedDirectedIdentity GroupoidEvaluation LiftRenaming
  PlacesAmbientSyntax RenamingSyntax SourceSubstitution Substitution VerticalCellPullback
  VerticalGroupoidDatum WhiskSubstitution StructureSourceSubstitution.
From CaTTExp.Facts Require Import VerticalDegeneracyFrame VerticalDegeneracySeed.
Import ListNotations.

Local Definition open_degeneracy_second_motive g k C W q :=
  let P := cell_sg g (S k) C in let a := cell_degeneracy_args g k C in
  let c := open_vertical_degeneracy_cell g k C W q in
  let M := inverse1 g c in let e := degeneracy_first_seed g k C W q in
  inverse2 g c (ordinary_open_morphism_section P a M e).

Definition vertical_degeneracy_inverse_pair g k C W q :=
  let P := cell_sg g (S k) C in let a := cell_degeneracy_args g k C in
  let M := inverse1 g (open_vertical_degeneracy_cell g k C W q) in
  let e := degeneracy_first_seed g k C W q in
  let D := ordinary_motive (eMor P a) in
  let x := con D M e (morphism_point P a) in
  let r := carried_degeneracy_second_seed g k C W q x (conb D M e) in
  let inst := lifts P a (sg_mor P) ++ gens P in
  (con D M e inst, con D (open_degeneracy_second_motive g k C W q) r inst).

Theorem vertical_degeneracy_inverse_pair_typed Sigma Gamma g k C W q :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma q (maps [W] (cell_object g k C))) ->
  let p := thenm W (cell_object g k C) (cell_object g (S k) C) q (cell_degeneracy_map g k C) in
  let '(f,r) := vertical_degeneracy_inverse_pair g k C W q in
  derivable Sigma (j_tm Gamma f (fst (restricted_groupoid_datum g k C W p))) /\
  derivable Sigma (j_tm Gamma r (snd (restricted_groupoid_datum g k C W p) f)).
Proof.
  intros checked gap Ct Wt qt p.
  set (m := cell_width (S k)).
  set (P := cell_sg g (S k) C). set (a := cell_degeneracy_args g k C).
  set (F := morphism_frame P a).
  set (point := morphism_point P a).
  set (inst := lifts P a (sg_mor P) ++ gens P).
  set (c := open_vertical_degeneracy_cell g k C W q).
  set (M := inverse1 g c).
  set (e := degeneracy_first_seed g k C W q).
  set (D := ordinary_motive (eMor P a)).
  set (x := con D M e point).
  set (o := ordinary_open_morphism_section P a M e).
  set (R := open_degeneracy_second_motive g k C W q).
  set (r := carried_degeneracy_second_seed g k C W q x (conb D M e)).
  pose proof (cell_degeneracy_args_typed Sigma Gamma g k C checked gap Ct) as args.
  fold P a in args.
  destruct (AbsolutePositiveSectionComparison.absolute_cell_frame Sigma Gamma g (S k) C a
    checked gap Ct args) as (contract & frame & pointed & lifted).
  cbv zeta in contract,frame,pointed,lifted. fold P F point inst in contract,frame,pointed,lifted.
  assert (P_width : sg_size P = m) by apply native_cell_width.
  assert (mor_width : sg_mor P = m) by apply AbsolutePositiveSectionComparison.absolute_cell_mor_width.
  assert (args_width : length a = m) by apply degeneracy_args_width.
  assert (F_width : length F = m+m).
  { unfold F. now rewrite morphism_frame_width,P_width,mor_width. }
  assert (plen : length point = length F).
  { unfold point,morphism_point. rewrite length_app,one_mor_length.
    change (sg_mor P + length a = length F). now rewrite mor_width,args_width,F_width. }
  assert (ilen : length inst = length F).
  { unfold inst,gens. now rewrite length_app,LiftRenaming.lifts_length,length_map,length_rev,length_seq,
      mor_width,P_width,F_width. }
  pose proof (open_vertical_degeneracy_typed Sigma Gamma g k C W q checked gap Ct Wt qt frame) as typed.
  cbv zeta in typed. fold P a F c in typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  pose proof (open_vertical_degeneracy_shape g k C W q gap) as shape.
  cbv zeta in shape. fold c in shape.
  destruct shape as [nonstar [raw type]].
  assert (Mt : derivable Sigma (j_ty (F++Gamma) M)).
  { unfold M. rewrite raw at 1. rewrite type in formed.
    now apply directed_cell_inverse_formed. }
  pose proof (open_vertical_inverse_bases g k C W q o gap) as bases.
  cbv zeta in bases. fold m c M in bases. destruct bases as [[maps base] [rmaps rbase]].
  pose proof (fixed_source_degeneracy_natural g k C W M maps base) as natural.
  cbv zeta in natural. fold P in natural.
  pose proof (open_vertical_inverse_actions g k C W q (at_ point) o gap) as point_action.
  cbv zeta in point_action. fold c M in point_action. destruct point_action as [point_M point_R].
  pose proof (open_vertical_degeneracy_point g k C W q) as seed_cell.
  cbv zeta in seed_cell. fold P a point c in seed_cell.
  assert (seed : derivable Sigma (j_tm Gamma e (M[^point]))).
  { rewrite point_M,seed_cell. fold (degeneracy_seed_prefix g k C W q).
    exact (degeneracy_first_seed_typed Sigma Gamma g k C W q checked gap Ct Wt qt). }
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P a M e contract Mt natural seed) as [beta first].
  assert (operation : operation_entries (entries P))
    by apply AbsolutePositiveSectionComparison.absolute_cell_operation_entries.
  assert (context : derivable Sigma (j_ctx (sg_ctx (entries P)++Gamma)))
    by exact (morphism_frame_context Sigma Gamma P a frame).
  assert (open_M : derivable Sigma (j_tm (F++Gamma) o M)).
  { apply (ordinary_open_morphism_section_typed Sigma Gamma Last (entries P) a M e);
      try assumption.
    cbv zeta. change (Sg Last (entries P)) with P. fold F.
    rewrite F_width. exact (open_source_degeneracy_natural g k C W M maps base). }
  assert (Rt : derivable Sigma (j_ty (F++Gamma) R)).
  { unfold R,open_degeneracy_second_motive. cbv zeta. fold P a c M e o.
    unfold M in open_M. rewrite raw at 1. rewrite raw in open_M.
    rewrite type in formed,typed.
    apply directed_cell_inverse_comparison_formed; assumption. }
  assert (Rpoint : R[^point] =
    inverse2 g (pre W (degeneracy_seed_prefix g k C W q) (idc (degeneracy_seed g k C))) x).
  { unfold R,open_degeneracy_second_motive. cbv zeta. fold P a c M e o.
    rewrite point_R,seed_cell. fold (degeneracy_seed_prefix g k C W q).
    unfold o. rewrite OrdinaryOpenMorphism.ordinary_open_morphism_section_instance by exact plen.
    reflexivity. }
  assert (rseed : derivable Sigma (j_tm Gamma r (R[^point]))).
  { rewrite Rpoint. unfold r.
    pose proof (first point pointed) as xt. fold D x in xt. fold D point x in beta.
    rewrite point_M,seed_cell in xt,beta.
    exact (carried_degeneracy_second_seed_typed Sigma Gamma g k C W q x (conb D M e)
      checked gap Ct Wt qt xt beta). }
  pose proof (fixed_source_degeneracy_natural g k C W (inverse2 g c o) rmaps rbase) as rn.
  cbv zeta in rn. fold P R in rn.
  destruct (ordinary_morphism_contraction_rules Sigma Gamma P a R r contract Rt rn rseed) as [_ second].
  specialize (first inst lifted). specialize (second inst lifted).
  pose proof (open_vertical_inverse_actions g k C W q (at_ inst) o gap) as action.
  cbv zeta in action. fold c M in action. destruct action as [first_M second_R].
  pose proof (open_vertical_degeneracy_lift g k C W q) as target.
  cbv zeta in target. fold P a inst c p in target.
  assert (compare : R[^inst] = snd (restricted_groupoid_datum g k C W p) (con D M e inst)).
  { unfold R,open_degeneracy_second_motive. cbv zeta. fold P a c M e o.
    rewrite second_R,target. unfold o.
    rewrite OrdinaryOpenMorphism.ordinary_open_morphism_section_instance by exact ilen.
    reflexivity. }
  unfold vertical_degeneracy_inverse_pair. cbv zeta. fold P a c M e D x inst r R.
  split; [now rewrite first_M,target in first|now rewrite compare in second].
Qed.
