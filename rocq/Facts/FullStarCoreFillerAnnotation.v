(* Formation of the ordinary Core annotation of e (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping ConeSubstitution EqualityTelescopeFormation FibrationUnaryWhiskering
  FullStarCoreEquationPost FullStarCoreFillerComparison PasteSubstitution Presupposition ProductProjectionTyping
  RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation SourceSubstitution TypedRenaming UnaryWhiskeringEquations.
Import ListNotations.

Local Strategy 1 [post_lift_cell].

Local Lemma shifted_post_lift_arrow_equation_type s W X C p a b u v :
  wk_ty 1 (post_lift_arrow_equation_type Cocart s W X C p a b u v) =
  post_lift_arrow_equation_type Cocart s (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 u) (wk 1 v).
Proof.
  unfold wk_ty, post_lift_arrow_equation_type. rewrite ren_ty_as_sub, subst_eqT,
    !UnaryWhiskeringEquations.post_lift_cell_substitution.
  assert (base : forall f a b,
    sub_ty f (arrv Cocart s W C (thenm W X C a p) (thenm W X C b p)) =
    arrv Cocart s (sub f W) (sub f C)
      (thenm (sub f W) (sub f X) (sub f C) (sub f a) (sub f p))
      (thenm (sub f W) (sub f X) (sub f C) (sub f b) (sub f p))).
  { intros f a0 b0. unfold arrv, cellT; cbn [sub_ty tr_ty]; fold sub; now rewrite !subst_thenm. }
  rewrite base, <- !wk_as_sub. reflexivity.
Qed.

Local Lemma followed_core_equation_term s W X C p a b u v :
  term (followed (eqT (arrv Cocart s W X a b) u v) C p) =
  FullStarCoreEquationPost.core_equation_post s (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 u) (wk 1 v) (var 0).
Proof.
  assert (shape : wk_ty 1 (eqT (arrv Cocart s W X a b) u v) =
    eqT (arrv Cocart s (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b)) (wk 1 u) (wk 1 v))
    by (destruct s; reflexivity).
  exact (f_equal (fun A => term (postc (Cel (view A) (var 0)) (wk 1 C) (wk 1 p))) shape).
Qed.

Theorem core_filler_annotation_context_formed Σ Γ s W X C p a b u v w q o :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  let A := arrv Cocart s W X a b in
  derivable Σ (j_tm Γ u A) -> derivable Σ (j_tm Γ v A) ->
  derivable Σ (j_tm Γ w (post_lift_arrow_equation_type Cocart s W X C p a b u v)) ->
  derivable Σ (j_tm Γ q (mapT W C)) ->
  derivable Σ (j_tm Γ o (eqm W C (thenm W X C a p) q)) ->
  let E := eqT A u v in let posted := followed E C p in
  let value := based (hom_of posted) (wk 1 w) (wk 1 q) (wk 1 o) in
  let O := eqT (ty_of (hom_of posted)) (term posted) value in
  derivable Σ (j_ctx (O :: E :: Γ)).
Proof.
  intros checked Wt Xt Ct pt atype btype A ut vt wt qt ot E posted value O.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as At.
  assert (Et : derivable Σ (j_ty Γ E)) by now apply equality_type_formation_at_last_gap.
  pose proof (reflexivity_context_extend Σ Γ E Et) as context.
  pose proof (variable_derivable Σ (E :: Γ) 0 E context eq_refl) as e_type.
  pose proof (fun t T h => weaken_typed_term_aligned Σ Γ [E] t T checked context h) as shift.
  pose proof (shift _ _ Wt) as W'. pose proof (shift _ _ Xt) as X'. pose proof (shift _ _ Ct) as C'.
  pose proof (shift _ _ pt) as p'. pose proof (shift _ _ atype) as a'. pose proof (shift _ _ btype) as b'.
  pose proof (shift _ _ ut) as u'. pose proof (shift _ _ vt) as v'. pose proof (shift _ _ wt) as w'.
  pose proof (shift _ _ qt) as q'. pose proof (shift _ _ ot) as o'.
  pose proof (core_equation_post_typed Σ (E :: Γ) s (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 u) (wk 1 v) (var 0)
    checked W' X' C' p' a' b' u' v' e_type) as projected.
  rewrite shifted_post_lift_arrow_equation_type in w'.
  set (aC := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 p)).
  set (bC := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 b) (wk 1 p)).
  pose proof (thenm_typed _ _ _ _ _ _ _ W' X' C' a' p') as aCt.
  pose proof (thenm_typed _ _ _ _ _ _ _ W' X' C' b' p') as bCt.
  pose proof (post_lift_cell_typed Σ (E :: Γ) Cocart s _ _ _ _ _ _ _ checked W' X' C' a' b' u' p') as uc.
  pose proof (post_lift_cell_typed Σ (E :: Γ) Cocart s _ _ _ _ _ _ _ checked W' X' C' a' b' v' p') as vc.
  pose proof (core_equality_based_typed Σ (E :: Γ) s (wk 1 W) (wk 1 C) aC bC _ _ (wk 1 w) (wk 1 q) (wk 1 o)
    W' C' aCt bCt uc vc w' q' o') as based_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked based_type)) as base_type.
  unfold O, value, posted, E, A.
  rewrite (followed_core_equation_term s W X C p a b u v),
    (FullStarCoreFillerComparison.equality_followed_hom s W X C p a b u v).
  change (wk_ty 1 (eqT (arrv Cocart s W C (thenm W X C a p) (thenm W X C b p))
      (post_lift_cell Cocart s W X C a b u p) (post_lift_cell Cocart s W X C a b v p))) with
    (wk_ty 1 (post_lift_arrow_equation_type Cocart s W X C p a b u v)).
  rewrite (shifted_post_lift_arrow_equation_type s W X C p a b u v).
  assert (base : forall s W X C p a b u v,
    let T := post_lift_arrow_equation_type Cocart s W X C p a b u v in ty_of (view T) = T).
  { intros side W0 X0 C0 p0 a0 b0 u0 v0. destruct side; reflexivity. }
  rewrite base.
  exact (reflexivity_context_extend _ _ _
    (equality_type_formation_at_last_gap _ _ _ _ _ base_type projected based_type)).
Qed.
