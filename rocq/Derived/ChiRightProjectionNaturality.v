(* The right projection of a cone lift is the lift of its projected coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackArrowProjectionSubstitution ConeSubstitution FibrationSubstitution FibrationUnaryWhiskering JudgmentPresentations
  MorphismTelescopeFormation PasteSubstitution Presupposition RecordedSignatureSyntax PullbackFormation RenamingSound ResidualFormation
  ResultTypeFormation RuleWidths SourceSubstitution UnaryWhiskeringEquations Substitution.
From CaTTExp.Derived Require Import ChiRightRestrictionPoint ChiRightConeTopChange ChiConeStructures ChiForwardNaturality ChiRestrictionTermSubstitution ChiRightProjectionFrame
  ChiRightProjectionSubstitution ChiRightRestrictionNaturality
  ChiSourceChange LastMapNaturality LastRelativeMapNaturality.
Import ListNotations.

Section Naturality.
Context (v : sign) (s : side) (E S X p t V u a ell uE aE ellE src dst cmp : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition R := Rsg v s U S q V u a ell.
Local Definition H := Rsg v s E X p V uE aE ellE.
Local Definition frame := sg_ctx (entries R).
Local Definition body :=
  let w := wk 6 in
  pullback_chi_project_cone v s (w E) (w S) (w X) (w p) (w t) (w V) (w u) (w a) (w ell) (w uE) (w aE) (w ellE)
    (w src) (w dst) (w cmp) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma body_at W h z m k r :
  body[! [r;k;m;z;h;W]] =
  pullback_chi_project_cone v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r.
Proof.
  unfold body. cbv zeta. rewrite pullback_projected_right_cone_substitution.
  change 6 with (length [r;k;m;z;h;W]) at 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Definition frame_typed Σ Γ :=
  derivable Σ (j_tm Γ E star) /\ derivable Σ (j_tm Γ S star) /\ derivable Σ (j_tm Γ X star) /\
  derivable Σ (j_tm Γ p (mapT E X)) /\ derivable Σ (j_tm Γ t (mapT S X)) /\
  derivable Σ (j_tm Γ V star) /\ derivable Σ (j_tm Γ u (mapT V U)) /\ derivable Σ (j_tm Γ a (mapT V U)) /\
  derivable Σ (j_tm Γ ell (arrv v s V U u a)) /\
  derivable Σ (j_tm Γ uE (mapT V E)) /\ derivable Σ (j_tm Γ aE (mapT V E)) /\
  derivable Σ (j_tm Γ ellE (arrv v s V E uE aE)) /\
  derivable Σ (j_tm Γ src (eqm V E (thenm V U E u e) uE)) /\
  derivable Σ (j_tm Γ dst (eqm V E (thenm V U E a e) aE)) /\
  derivable Σ (j_tm Γ cmp (prefix_agreement_type v s E S X p t V u a ell uE aE ellE src dst)).

Local Lemma body_typed Σ Γ :
  definitions_ok Σ -> frame_typed Σ Γ -> derivable Σ (j_ctx (frame ++ Γ)) ->
  derivable Σ (j_tm (frame ++ Γ) body (mapT (var 5) (wk 6 (gen H 0)))).
Proof.
  intros checked (Et & St & Xt & pt & tt & Vt & ut & atype & ellt & uEt & aEt & ellEt & srct & dstt & cmpt) formed.
  assert (width : length frame = 6) by (unfold frame, R; rewrite right_cone_shape, ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (fun z A typed => weaken_typed_term_aligned Σ Γ frame z A checked formed typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ Et) as E'.
  pose proof (weaken _ _ St) as S'.
  pose proof (weaken _ _ Xt) as X'.
  pose proof (weaken _ _ pt) as p'.
  pose proof (weaken _ _ tt) as t'.
  pose proof (weaken _ _ Vt) as V'.
  pose proof (weaken _ _ ut) as u'.
  pose proof (weaken _ _ atype) as a'.
  pose proof (weaken _ _ ellt) as ell'.
  pose proof (weaken _ _ uEt) as source'.
  pose proof (weaken _ _ aEt) as target'.
  pose proof (weaken _ _ ellEt) as arrow'.
  pose proof (weaken _ _ srct) as src'.
  pose proof (weaken _ _ dstt) as dst'.
  pose proof (weaken _ _ cmpt) as cmp'.
  unfold wk_ty in u',a',ell',arrow',src',dst',cmp'.
  rewrite !ren_ty_as_sub in u',a',ell',arrow',src',dst',cmp'.
  unfold prefix_agreement_type in cmp'.
  rewrite subst_eqT, FibrationUnaryWhiskering.whisker_type_substitution, UnaryWhiskeringEquations.post_lift_cell_substitution, move_arrow_substitution in cmp'.
  rewrite subst_eqm in src',dst'.
  repeat rewrite subst_thenm in src'.
  repeat rewrite subst_thenm in dst'.
  repeat rewrite subst_thenm in cmp'.
  rewrite FibrationUnaryWhiskering.whisker_type_substitution in ell',arrow'.
  change (sub_ty (fun i => var (6 + i)) (mapT V U)) with
    (mapT (sub (fun i => var (6 + i)) V) (sub (fun i => var (6 + i)) U)) in u',a'.
  unfold U, e, P in u',a',ell',src',dst',cmp'.
  unfold ChiRightProjectionFrame.U, ChiRightProjectionFrame.e, ChiRightProjectionFrame.P in cmp'.
  repeat rewrite generator_substitution in u'.
  repeat rewrite generator_substitution in a'.
  repeat rewrite generator_substitution in ell'.
  repeat rewrite generator_substitution in src'.
  repeat rewrite generator_substitution in dst'.
  repeat rewrite generator_substitution in cmp'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in u'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in a'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in ell'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in arrow'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in src'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in dst'.
  repeat rewrite <- SourceSubstitution.wk_as_sub in cmp'.
  pose proof (variables_of_weakened_telescope Σ Γ frame [] formed) as values.
  change (derivable Σ (j_args (frame ++ Γ) (vs 0 (length frame))
    (sub_ctx (shift_variables (length frame)) frame))) in values.
  rewrite width in values. change (vs 0 6) with [var 0;var 1;var 2;var 3;var 4;var 5] in values.
  unfold frame at 2 in values.
  rewrite <- (weakened_operation_signature_context Last 6 (entries R)) in values by apply right_cone_operations.
  assert (R_shape : Sg Last (entries R) = R) by (unfold R; rewrite right_cone_shape; reflexivity).
  rewrite R_shape in values.
  unfold R at 1 in values.
  rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution in values.
  unfold U,q,P in values.
  rewrite !generator_substitution, <- !SourceSubstitution.wk_as_sub in values.
  set (U' := gen (pull_sg (wk 6 E) (wk 6 S) (wk 6 X) (wk 6 p) (wk 6 t)) 0).
  set (q' := gen (pull_sg (wk 6 E) (wk 6 S) (wk 6 X) (wk 6 p) (wk 6 t)) 2).
  destruct (read_right_cone Σ (frame ++ Γ) v s U' (wk 6 S) q' (wk 6 V) (wk 6 u) (wk 6 a) (wk 6 ell)
    (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) values) as (left & kt & rt).
  destruct (read_left_cone Σ (frame ++ Γ) v s U' (wk 6 V) (wk 6 u) (var 5) (var 4) (var 3) (var 2) left)
    as (Wt & ht & zt & mt).
  destruct (pullback_chi_project_cone_coordinates_typed v s (wk 6 E) (wk 6 S) (wk 6 X) (wk 6 p) (wk 6 t) (wk 6 V)
    (wk 6 u) (wk 6 a) (wk 6 ell) (wk 6 uE) (wk 6 aE) (wk 6 ellE) (wk 6 src) (wk 6 dst) (wk 6 cmp)
    (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) Σ (frame ++ Γ)
    checked E' S' X' p' t' V' u' a' ell' source' target' arrow' src' dst' cmp' Wt ht zt mt kt rt) as (_ & _ & _ & point).
  assert (H_wk : wk_sg 6 H = Rsg v s (wk 6 E) (wk 6 X) (wk 6 p) (wk 6 V) (wk 6 uE) (wk 6 aE) (wk 6 ellE)).
  { unfold H. rewrite ConeSubstitution.wk_sg_as_sub, rsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (wk 6 (gen H 0)) with (gen (wk_sg 6 H) 0).
  rewrite H_wk. exact point.
Qed.

Definition projected_right_cone_naturality W h z m k r :=
  let args := [r;k;m;z;h;W] in
  natural_last_map R args (gens R) (lifts R args 6) (gen H 0) body.

Theorem projected_right_cone_naturality_typed Σ Γ W h z m k r :
  definitions_ok Σ -> frame_typed Σ Γ -> derivable Σ (j_args Γ [r;k;m;z;h;W] frame) ->
  derivable Σ (j_tm Γ (projected_right_cone_naturality W h z m k r)
    (eqm W (gen H 0)
      (thenm W (gen R 0) (gen H 0) (lft R [r;k;m;z;h;W] 0)
        (pullback_chi_project_cone v s E S X p t V u a ell uE aE ellE src dst cmp
          (gen R 0) (gen R 1) (gen R 2) (gen R 3) (gen R 4) (gen R 5)))
      (pullback_chi_project_cone v s E S X p t V u a ell uE aE ellE src dst cmp W h z m k r))).
Proof.
  intros checked typed args.
  destruct typed as (Et & St & Xt & pt & tt & Vt & ut & atype & ellt & uEt & aEt & ellEt & srct & dstt & cmpt).
  pose proof (PullbackFormation.pull_typed Σ Γ E S X p t checked Et St Xt pt tt) as Ut.
  destruct (PullbackFormation.pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt _].
  destruct (chi_right_structure Σ Γ v s U S q V u a ell checked Ut St qt Vt ut atype ellt) as (signature & _).
  destruct (read_right_cone Σ Γ v s U S q V u a ell W h z m k r args) as (left & kt & rt).
  destruct (read_left_cone Σ Γ v s U V u W h z m left) as (Wt & ht & zt & mt).
  destruct (pullback_chi_project_cone_coordinates_typed v s E S X p t V u a ell uE aE ellE src dst cmp
    W h z m k r Σ Γ checked Et St Xt pt tt Vt ut atype ellt uEt aEt ellEt srct dstt cmpt Wt ht zt mt kt rt) as (_ & _ & _ & point).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen H 0))
    (Logic.proj2 (term_presupposition _ _ _ _ checked point))) as (_ & Ht & _).
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signature) as formed_signature.
  pose proof (Forall_inv (Forall_inv_tail formed_signature)) as formed.
  pose proof (body_typed Σ Γ checked ltac:(repeat split; assumption) formed) as relative.
  set (later := firstn 5 (entries R)).
  assert (shape : Sg Last (later ++ [carrier]) = R)
    by (unfold later, R; rewrite right_cone_shape, ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (last_relative_map_naturality later Σ Γ [r;k;m;z;h;W] (gen H 0) body checked) as natural.
  rewrite shape in natural.
  destruct (ChiRightRestrictionNaturality.right_cone_widths v s U S q V u a ell) as [width_R width_mor].
  fold R in width_R, width_mor.
  rewrite width_R, width_mor in natural.
  pose proof (right_cone_operations v s U S q V u a ell) as ops. fold R in ops.
  assert (term : derivable Σ (j_tm Γ (projected_right_cone_naturality W h z m k r)
    (eqm W (gen H 0) (thenm W (gen R 0) (gen H 0) (lft R [r;k;m;z;h;W] 0) (body[! gens R]))
      (body[! [r;k;m;z;h;W]])))).
  { unfold projected_right_cone_naturality.
    apply natural; try assumption.
    now rewrite body_at. }
  assert (known : gens R = [gen R 5;gen R 4;gen R 3;gen R 2;gen R 1;gen R 0]) by (unfold gens; now rewrite width_R).
  rewrite known in term. rewrite !body_at in term. exact term.
Qed.
End Naturality.
