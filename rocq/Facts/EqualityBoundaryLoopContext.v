(* Two endpoint loops equipped with comparisons to their identities. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping EqualityIndependentPoints
  EqualityPointElimination EqualityTelescopeFormation Presupposition RenamingInduction RenamingSound RenamingSyntax
  RenamingSubstitution ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.

Definition boundary_loop_context g A x y :=
  second_point_frame false g (cell Eq g A y y) (refl (inverse_hom g A) y) ++
  [eq_point_type false g (cell Eq g A x x) (refl (inverse_hom g A) x); cell Eq g A x x].

Section Frame.
Context (g : nat) (A : ty) (x y : tm).
Local Definition lx := cell Eq g A x x.
Local Definition ly := cell Eq g A y y.
Local Definition ix := refl (inverse_hom g A) x.
Local Definition iy := refl (inverse_hom g A) y.
Local Definition F := boundary_loop_context g A x y.

Theorem boundary_loop_context_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_ctx (F ++ Gamma)).
Proof.
  intros checked A_type gap x_type y_type.
  assert (X : derivable Sigma (j_ty Gamma lx)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (Y : derivable Sigma (j_ty Gamma ly)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (gap_x : derivable Sigma (j_side (s_gap Eq g lx)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_y : derivable Sigma (j_side (s_gap Eq g ly)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (refl_at_typed Sigma Gamma g A x x X) as x0.
  pose proof (refl_at_typed Sigma Gamma g A y y Y) as y0.
  exact (equality_independent_points_context_typed Sigma Gamma false false g g lx ly ix iy
    checked X Y x0 y0 gap_x gap_y).
Qed.

Theorem boundary_loop_context_arguments Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (F ++ Gamma)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm (F ++ Gamma) (wk 4 x) (wk_ty 4 A)) /\
  derivable Sigma (j_tm (F ++ Gamma) (wk 4 y) (wk_ty 4 A)) /\
  derivable Sigma (j_tm (F ++ Gamma) (var 3) (cell Eq g (wk_ty 4 A) (wk 4 x) (wk 4 x))) /\
  derivable Sigma (j_tm (F ++ Gamma) (var 1) (cell Eq g (wk_ty 4 A) (wk 4 y) (wk 4 y))) /\
  derivable Sigma (j_tm (F ++ Gamma) (var 2)
    (cell Eq g (cell Eq g (wk_ty 4 A) (wk 4 x) (wk 4 x)) (var 3) (wk 4 ix))) /\
  derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq g (cell Eq g (wk_ty 4 A) (wk 4 y) (wk 4 y)) (var 1) (wk 4 iy))).
Proof.
  intros checked frame x_type y_type.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame x_type) as x'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame y_type) as y'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 3 lx frame eq_refl) as l'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 (wk_ty 2 ly) frame eq_refl) as r'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 2 (eq_point_type false g lx ix) frame eq_refl) as c'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 (eq_point_type false g (wk_ty 2 ly) (wk 2 iy)) frame eq_refl) as d'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 1)
    (cell Eq g (wk_ty 2 (wk_ty 2 A)) (wk 2 (wk 2 y)) (wk 2 (wk 2 y))))) in r'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 2)
    (cell Eq g (cell Eq g (wk_ty 3 (wk_ty 1 A)) (wk 3 (wk 1 x)) (wk 3 (wk 1 x))) (var 3) (wk 3 (wk 1 ix))))) in c'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq g (cell Eq g (wk_ty 1 (wk_ty 1 (wk_ty 2 A))) (wk 1 (wk 1 (wk 2 y))) (wk 1 (wk 1 (wk 2 y))))
      (var 1) (wk 1 (wk 1 (wk 2 iy)))))) in d'.
  repeat progress (rewrite ?wk_ty_plus, ?wk_add in r',c',d').
  rewrite (wk_add 3 1 ix) in c'.
  rewrite (wk_add 1 1 (wk 2 iy)) in d'.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq g (cell Eq g (wk_ty 2 (wk_ty 2 A)) (wk 2 (wk 2 y)) (wk 2 (wk 2 y))) (var 1) (wk 2 (wk 2 iy))))) in d'.
  rewrite (wk_ty_plus 2 2 A), (wk_add 2 2 y), (wk_add 2 2 iy) in d'.
  exact (conj x' (conj y' (conj l' (conj r' (conj c' d'))))).
Qed.
End Frame.
