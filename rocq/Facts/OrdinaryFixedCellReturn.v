(* Ordinary morphism elimination into a fixed carrier cell type, retaining beta. *)
From Stdlib Require Import List PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedIdentityMover DirectedMoverInstanceExtend DirectedMoverSyntax RenamingSound EqualityCongruenceTyping Presupposition RenamingInduction SimultaneousWhiskDiskTyping TypedRenaming CarrierSourceFormation ContractionReflexivityTyping
  OrdinaryMorphismFormation RenamingSyntax RuleWidths SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Local Lemma based_renaming r B :
  of_maps B ->
  of_maps (ren_ty r B) /\
  base_type (ren_ty r B) = (map (ren r) (fst (base_type B)), ren r (snd (base_type B))).
Proof.
  induction B as [|xs X|kind gap A IH a b]; cbn [of_maps base_type ren_ty tr_ty fst snd].
  - contradiction.
  - intuition.
  - exact IH.
Qed.

Definition ordinary_fixed_cell_return_motive P s g B x M :=
  let k := length (morphism_frame P s) in
  cell Eq g (wk_ty k B) M (wk k x).

Local Lemma ordinary_fixed_cell_return_natural P s g B x M :
  of_maps B -> displayed_natural P (ordinary_fixed_cell_return_motive P s g B x M) no_families.
Proof.
  intro based. set (D := length (morphism_frame P s)).
  destruct (based_renaming (Nat.add D) B based) as [maps shape].
  change (of_maps (wk_ty D B)) in maps.
  change (base_type (wk_ty D B) = (map (wk D) (fst (base_type B)), wk D (snd (base_type B)))) in shape.
  assert (vis_width : total entry_size (dummies (sg_mor P) ++ entries P) = D).
  { unfold D. rewrite morphism_frame_width, CarrierSourceFormation.total_app, morphism_dummies_width.
    change (sg_mor P + sg_size P = sg_size P + sg_mor P). apply Nat.add_comm. }
  unfold ordinary_fixed_cell_return_motive. fold D. apply displayed_maps; [exact maps| |].
  - cbn [base_type fst]. rewrite shape, vis_width. apply Forall_map, Forall_forall.
    intros y _. change (exists z, wk D z = wk D y). now exists y.
  - cbn [base_type snd]. rewrite shape. apply cov_fixed,fixed_over.
    rewrite app_nil_r,vis_width. now exists (snd (base_type B)).
Qed.

Local Lemma ordinary_fixed_cell_return_instance P s g B x M args :
  length args = length (morphism_frame P s) ->
  (ordinary_fixed_cell_return_motive P s g B x M)[^args] =
  cell Eq g B (M[!args]) x.
Proof.
  intro size. unfold ordinary_fixed_cell_return_motive.
  change (cell Eq g ((wk_ty (length (morphism_frame P s)) B)[^args]) (M[!args]) ((wk (length (morphism_frame P s)) x)[!args]) = cell Eq g B (M[!args]) x).
  rewrite <- size, EqualityCongruenceTyping.cancel_type_weakening, SourceSubstitution.subst_args_cancel_wk.
  reflexivity.
Qed.

Definition ordinary_fixed_cell_return_beta P s g B x M seed :=
  conb (ordinary_motive (eMor P s)) (ordinary_fixed_cell_return_motive P s g B x M) seed.

Definition ordinary_mover_return_beta P s g d B x args c seed :=
  ordinary_fixed_cell_return_beta P s g B x (DirectedIdentityMover.mover_apply g d args c) seed.

Local Lemma mover_apply_substitution r g d args c :
  sub r (DirectedIdentityMover.mover_apply g d args c) =
  DirectedIdentityMover.mover_apply g d (map (sub r) args) (sub r c).
Proof. reflexivity. Qed.
