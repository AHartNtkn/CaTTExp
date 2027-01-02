(* The equality-frame coherence for the directed evaluation of a map path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedPrecompositionReadoutNaturality EqualityTelescopeFormation
  PasteSubstitution ConeSubstitution DirectedPostcompositionEquality UnaryWhiskeringEquations Presupposition ResultTypeFormation RenamingSound RenamingSyntax SourceSubstitution TypedRenaming.
From CaTTExp.Derived Require Import EqualityMapCongruence.
Import ListNotations.

Module R := DirectedPrecompositionReadoutNaturality.
Local Lemma arrv_substitution rho variance side W X a b :
  sub_ty rho (arrv variance side W X a b) =
  arrv variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b).
Proof. now destruct variance. Qed.
Section Naturality.
Context (v : sign) (s : side) (W U X f g a b o z gamma arrow left right old p : tm).
Local Definition A := eqm W U f g.
Local Definition D := equality_path_frame true 1 A p.
Local Definition motive :=
  let w := wk 2 in
  directed_precomposition_readout_naturality_type v s (w W) (w U) (w X) (w f) (w g)
    (w a) (w b) (w o) (w z) (w gamma) (w arrow) (w left) (w right) (w old) (w p) (var 1) (var 0).

Definition directed_precomposition_path_naturality q e :=
  con (ordinary_motive (ePt true 1 A p)) motive
    (directed_precomposition_readout_naturality_centre v s W U X f g a b o z gamma arrow left right old p) [e;q].

Local Lemma motive_at q e :
  motive[^ [e;q]] = directed_precomposition_readout_naturality_type v s W U X f g a b o z gamma arrow left right old p q e.
Proof.
  unfold motive. cbv zeta.
  rewrite directed_precomposition_readout_naturality_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [e;q]).
Qed.

Theorem directed_precomposition_path_naturality_typed Σ Γ q e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) ->
  derivable Σ (j_tm Γ o (mapT W X)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ gamma (arrv v s U X a b)) ->
  derivable Σ (j_tm Γ arrow (arrv v s W X o z)) ->
  derivable Σ (j_tm Γ left (eqm W X (R.ga W U X g a) o)) ->
  derivable Σ (j_tm Γ right (eqm W X (R.gb W U X g b) z)) ->
  derivable Σ (j_tm Γ old (eqT (arrv v s W X (R.ga W U X g a) (R.gb W U X g b))
    (R.at_g v s W U X g a b gamma) (R.base v s W U X g a b o z arrow left right))) ->
  derivable Σ (j_tm Γ p A) -> derivable Σ (j_tm Γ q A) -> derivable Σ (j_tm Γ e (eqq W U f g p q)) ->
  derivable Σ (j_tm Γ (directed_precomposition_path_naturality q e)
    (directed_precomposition_readout_naturality_type v s W U X f g a b o z gamma arrow left right old p q e)).
Proof.
  intros registry Wt Ut Xt ft gt atype bt ot zt gammat mt lt rt oldt pt qt ht.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pt)) as formed.
  assert (gap : side_holds (s_gap Eq 1 A)) by (unfold A; split; [discriminate|reflexivity]).
  pose proof (equality_path_contraction Σ Γ true 1 A p formed pt gap) as contract.
  destruct (equality_telescope_formation Σ Γ true 1 A p _ _ registry contract) as [frame _].
  change (derivable Σ (j_ctx (D ++ Γ))) in frame.
  pose proof (fun x B typed => weaken_typed_term_aligned Σ Γ D x B registry frame typed) as weak.
  change (length D) with 2 in weak.
  assert (shape : wk_ty 2 A = eqm (wk 2 W) (wk 2 U) (wk 2 f) (wk 2 g)).
  { unfold A, wk_ty. rewrite ren_ty_as_sub, subst_eqm.
    now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) as var1_t.
  pose proof (variable_derivable Σ (D ++ Γ) 0
    (equality_path_type true 1 (wk_ty 1 A) (wk 1 p) (var 0)) frame eq_refl) as var0_t.
  change (derivable Σ (j_tm (D ++ Γ) (var 0) (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 p)) (var 1)))) in var0_t.
  rewrite wk_ty_plus, wk_add in var0_t.
  change (wk_ty (1 + 1) A) with (wk_ty 2 A) in var0_t.
  rewrite shape in var0_t,var1_t.
  pose proof (weak _ _ pt) as weak_p.
  rewrite shape in weak_p.
  assert (motive_t : derivable Σ (j_ty (D ++ Γ) motive)).
  { unfold motive. cbv zeta.
    pose proof (weak _ _ gammat) as wg.
    pose proof (weak _ _ mt) as wm.
    pose proof (weak _ _ oldt) as wold.
    unfold wk_ty in wg, wm, wold.
    unfold R.at_g, R.base, R.ga, R.gb, R.move in wold.
    rewrite !ren_ty_as_sub in wg, wm, wold.
    rewrite !subst_eqT, !arrv_substitution, ?UnaryWhiskeringEquations.pre_lift_cell_substitution,
      ?DirectedPostcompositionEquality.move_lift_leg_substitution, ?subst_thenm in wold.
    rewrite arrv_substitution in wg, wm.
    rewrite <- !SourceSubstitution.wk_as_sub in wg, wm, wold.
    repeat rewrite <- SourceSubstitution.wk_as_sub in wold.
    specialize (R.readout_naturality_data v s (wk 2 W) (wk 2 U) (wk 2 X) (wk 2 f) (wk 2 g)
      (wk 2 a) (wk 2 b) (wk 2 o) (wk 2 z) (wk 2 gamma) (wk 2 arrow) (wk 2 left)
      (wk 2 right) (wk 2 old) (wk 2 p) (var 1) (var 0) Σ (D ++ Γ)
      registry (weak _ _ Wt) (weak _ _ Ut) (weak _ _ Xt) (weak _ _ ft) (weak _ _ gt)
      (weak _ _ atype) (weak _ _ bt) (weak _ _ ot) (weak _ _ zt)) as data.
    destruct v, s; exact (Logic.proj1 (data wg wm (weak _ _ lt) (weak _ _ rt) wold weak_p var1_t var0_t)). }
  pose proof (directed_precomposition_readout_naturality_centre_typed v s W U X f g a b o z gamma arrow left right old p Σ Γ
    registry Wt Ut Xt ft gt atype bt ot zt gammat mt lt rt oldt pt) as point.
  assert (point_t : derivable Σ (j_tm Γ
    (directed_precomposition_readout_naturality_centre v s W U X f g a b o z gamma arrow left right old p)
    (motive[^ equality_path_point 1 A p]))).
  { unfold equality_path_point. rewrite motive_at. exact point. }
  assert (cells : side_holds (s_cells motive)) by (destruct v, s; discriminate).
  pose proof (equality_path_eliminate_typed Σ Γ true 1 A p motive
    (directed_precomposition_readout_naturality_centre v s W U X f g a b o z gamma arrow left right old p)
    q e formed pt gap motive_t cells point_t qt ht) as proof.
  rewrite motive_at in proof. exact proof.
Qed.
End Naturality.
