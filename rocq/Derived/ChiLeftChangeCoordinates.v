(* The arrow-only change of a left cone respects both canonical coordinate equations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping FibrationCommaFormation FibrationSubstitution
  JudgmentPresentations Presupposition RenamingSound SignatureOverCellPartsSubstitution SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiSourceChange EqualityMapCongruence FibrationCommaTyping
  RelativeMapPathEquations.
Import ListNotations.

Section Change.
Context (v : sign) (s : side) (E T u W h z : tm) (first : bool).
Local Definition L := Lsg v s T E u.
Local Definition A := arrv v s W E (thenm W T E h u) z.
Local Definition C := if first then T else E.
Local Definition p := gen L (if first then 1 else 2).
Local Definition coord := if first then h else z.
Local Definition body := ChiSourceChange.chi_left_body v s E T u W h z.
Local Definition beta := left_coordinate_beta v s E T u first W h z.
Local Definition beta_body :=
  left_coordinate_beta v s (wk 1 E) (wk 1 T) (wk 1 u) first (wk 1 W) (wk 1 h) (wk 1 z) (var 0).
Local Definition cone m := lft L [m;z;h;W] 0.

Definition chi_left_change_coordinate m n path :=
  map_path_projection_naturality (gap_at s) W (gen L 0) C A p body coord beta_body m n path.
Definition chi_left_change_coordinate_type m n path :=
  map_path_projection_type W (gen L 0) C p (cone m) (cone n) coord (beta m) (beta n)
    (chi_left_change v s E T u W h z m n path).

Local Lemma beta_body_at m : beta_body[! [m]] = beta m.
Proof.
  unfold beta_body, beta, left_coordinate_beta. destruct first.
  - rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
    cbn [sub_args map]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
  - rewrite SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity.
    cbn [sub_args map]. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_left_change_coordinate_typed Σ Γ m n path :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ m A) -> derivable Σ (j_tm Γ n A) ->
  derivable Σ (j_tm Γ path (eqT A m n)) ->
  derivable Σ (j_tm Γ (chi_left_change_coordinate m n path) (chi_left_change_coordinate_type m n path)).
Proof.
  intros checked Et Tt ut Wt ht zt formed mt nt patht.
  destruct (lax_comma_generators_typed Σ Γ v s T E u checked Tt Et ut) as (Lt & pt & qt & _).
  pose proof (reflexivity_context_extend Σ Γ A formed) as ctx.
  change (derivable Σ (j_ctx (A :: Γ))) in ctx.
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ [A] x B checked ctx typed) as weak.
  pose proof (weak _ _ Et) as Ew.
  pose proof (weak _ _ Tt) as Tw.
  pose proof (weak _ _ ut) as uw.
  pose proof (weak _ _ Wt) as Ww.
  pose proof (weak _ _ ht) as hw.
  pose proof (weak _ _ zt) as zw.
  pose proof (variable_derivable Σ (A :: Γ) 0 A ctx eq_refl) as entry.
  assert (arrow_wk : wk_ty 1 A = arrv v s (wk 1 W) (wk 1 E)
    (thenm (wk 1 W) (wk 1 T) (wk 1 E) (wk 1 h) (wk 1 u)) (wk 1 z)).
  { unfold A, wk_ty. rewrite ren_ty_as_sub, !SourceSubstitution.wk_as_sub.
    set (f := fun i => var (1 + i)).
    destruct v.
    - change (cellT s (sub f W) (sub f E) (sub f (thenm W T E h u)) (sub f z) =
        cellT s (sub f W) (sub f E) (thenm (sub f W) (sub f T) (sub f E) (sub f h) (sub f u)) (sub f z)).
      now rewrite PasteSubstitution.subst_thenm.
    - change (cellT s (sub f W) (sub f E) (sub f z) (sub f (thenm W T E h u)) =
        cellT s (sub f W) (sub f E) (sub f z) (thenm (sub f W) (sub f T) (sub f E) (sub f h) (sub f u))).
      now rewrite PasteSubstitution.subst_thenm. }
  rewrite arrow_wk in entry.
  pose proof (chi_into_left_typed Σ (A :: Γ) v s (wk 1 E) (wk 1 T) (wk 1 u)
    (wk 1 W) (wk 1 h) (wk 1 z) (var 0) checked Ew Tw uw Ww hw zw entry) as lifted.
  cbv zeta in lifted.
  pose proof (left_lift_coordinate_pair_typed v s (wk 1 E) (wk 1 T) (wk 1 u)
    Σ (A :: Γ) (wk 1 W) (wk 1 h) (wk 1 z) (var 0) checked Tw Ew uw lifted) as equations.
  assert (Lw : wk_sg 1 L = Lsg v s (wk 1 T) (wk 1 E) (wk 1 u)).
  { unfold L. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  assert (gap : side_holds (s_gap Eq (gap_at s) A)) by (unfold A; destruct v, s; split; solve [discriminate | reflexivity]).
  assert (path_t : derivable Σ (j_tm Γ path (equality_path_type true (gap_at s) A m n)))
    by (unfold A in *; destruct v, s; exact patht).
  assert (body_t : derivable Σ (j_tm (A :: Γ) body (wk_ty 1 (mapT W (gen L 0))))).
  { change (derivable Σ (j_tm (A :: Γ) body (mapT (wk 1 W) (gen (wk_sg 1 L) 0)))).
    rewrite Lw. exact lifted. }
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C, p, coord; destruct first; assumption).
  assert (proj_t : derivable Σ (j_tm Γ p (mapT (gen L 0) C))) by (unfold C, p, coord; destruct first; assumption).
  assert (coord_t : derivable Σ (j_tm Γ coord (mapT W C))) by (unfold C, p, coord; destruct first; assumption).
  assert (beta_t : derivable Σ (j_tm (A :: Γ) beta_body
    (eqm (wk 1 W) (wk 1 C) (thenm (wk 1 W) (wk 1 (gen L 0)) (wk 1 C) body (wk 1 p)) (wk 1 coord)))).
  { unfold C, p, coord, beta_body. destruct first.
    - change (derivable Σ (j_tm (A :: Γ) (left_coordinate_beta v s (wk 1 E) (wk 1 T) (wk 1 u) true (wk 1 W) (wk 1 h) (wk 1 z) (var 0))
        (eqm (wk 1 W) (wk 1 T) (thenm (wk 1 W) (gen (wk_sg 1 L) 0) (wk 1 T) body (gen (wk_sg 1 L) 1)) (wk 1 h)))).
      rewrite Lw. exact (Logic.proj1 equations).
    - change (derivable Σ (j_tm (A :: Γ) (left_coordinate_beta v s (wk 1 E) (wk 1 T) (wk 1 u) false (wk 1 W) (wk 1 h) (wk 1 z) (var 0))
        (eqm (wk 1 W) (wk 1 E) (thenm (wk 1 W) (gen (wk_sg 1 L) 0) (wk 1 E) body (gen (wk_sg 1 L) 2)) (wk 1 z)))).
      rewrite Lw. exact (Logic.proj2 equations). }
  pose proof (map_path_projection_naturality_typed (gap_at s) W (gen L 0) C A p body coord beta_body m
    Σ Γ n path checked formed mt nt gap path_t Wt Lt Ct proj_t coord_t body_t beta_t) as result.
  unfold RelativeMapPathEquations.source, RelativeMapPathEquations.source_equation, body in result.
  rewrite !ChiSourceChange.chi_left_body_instance, !beta_body_at in result.
  exact result.
Qed.
End Change.
