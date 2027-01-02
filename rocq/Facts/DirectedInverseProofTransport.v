(* Change the first witness while retaining the same directed cell. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping
  EqualityPointElimination GroupoidEvaluation RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution TypedRenaming.
Import ListNotations.

Local Definition inv_cell g A x y z := Cel (view (cell To g A x y)) z.

Local Definition proof_change_motive g A x y z :=
  inverse2 g (inv_cell g (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 z)) (var 0).

Definition directed_inverse_proof_transport left g A x y z u v path proof :=
  equality_point_transport left g (inverse1 g (inv_cell g A x y z)) u v path
    (proof_change_motive g A x y z) proof.

Local Lemma proof_change_instance g A x y z e :
  (proof_change_motive g A x y z)[^ [e]] = inverse2 g (inv_cell g A x y z) e.
Proof.
  unfold proof_change_motive,inv_cell.
  rewrite (Logic.proj2 (directed_inverse_pair_substitution
    (at_ [e]) g (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 z) (var 0))).
  change (inverse2 g (Cel (sub_hom (at_ [e]) (view (cell To g (wk_ty 1 A) (wk 1 x) (wk 1 y))))
    (sub (at_ [e]) (wk 1 z))) e = inverse2 g (Cel (view (cell To g A x y)) z) e).
  rewrite <- view_substitution.
  change (sub_ty (at_ [e]) (cell To g (wk_ty 1 A) (wk 1 x) (wk 1 y))) with
    (cell To g ((wk_ty 1 A)[^ [e]]) (sub (at_ [e]) (wk 1 x)) (sub (at_ [e]) (wk 1 y))).
  change ((wk_ty 1 A)[^ [e]]) with ((wk_ty (length [e]) A)[^ [e]++[]]).
  rewrite reflexivity_substitute_outer.
  rewrite (sub_ty_ext A (at_ []) var).
  - rewrite sub_ty_identity by (intros i; reflexivity). now rewrite !SourceSubstitution.subst_args_cancel_wk.
  - intros i. unfold at_. cbn [length Nat.sub]. destruct i; reflexivity.
Qed.

Theorem directed_inverse_proof_transport_typed Sigma Gamma (left : bool) g A x y z u v path proof :
  definitions_ok Sigma -> A <> star ->
  derivable Sigma (j_tm Gamma z (cell To g A x y)) ->
  let c := inv_cell g A x y z in let E := inverse1 g c in
  derivable Sigma (j_tm Gamma u E) -> derivable Sigma (j_tm Gamma v E) ->
  derivable Sigma (j_tm Gamma path (if left then cell Eq g E u v else cell Eq g E v u)) ->
  derivable Sigma (j_tm Gamma proof (inverse2 g c u)) ->
  derivable Sigma (j_tm Gamma (directed_inverse_proof_transport left g A x y z u v path proof)
    (inverse2 g c v)).
Proof.
  intros checked nonstar zt c E ut vt ht rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as Et.
  assert (frame : derivable Sigma (j_ctx (E :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned Sigma Gamma [E] _ _ checked frame zt) as z'.
  change (derivable Sigma (j_tm (E :: Gamma) (wk 1 z)
    (cell To g (wk_ty 1 A) (wk 1 x) (wk 1 y)))) in z'.
  pose proof (variable_derivable Sigma (E::Gamma) 0 E frame eq_refl) as inv'.
  unfold E,c,inv_cell in inv'.
  assert (shift : wk_ty 1 (inverse1 g (inv_cell g A x y z)) =
    inverse1 g (inv_cell g (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 z))).
  { unfold wk_ty,inv_cell. rewrite ren_ty_as_sub.
    rewrite (Logic.proj1 (directed_inverse_pair_substitution
      (fun i => var (1+i)) g A x y z (var 0))).
    change (inverse1 g (Cel (sub_hom (fun i => var (1+i)) (view (cell To g A x y)))
      (sub (fun i => var (1+i)) z)) =
      inverse1 g (Cel (view (cell To g (ren_ty (Nat.add 1) A) (wk 1 x) (wk 1 y))) (wk 1 z))).
    rewrite <- view_substitution, ren_ty_as_sub, !wk_as_sub.
    reflexivity. }
  change (derivable Sigma (j_tm (E::Gamma) (var 0) (wk_ty 1 (inverse1 g (inv_cell g A x y z))))) in inv'.
  rewrite shift in inv'.
  assert (nonstar' : wk_ty 1 A <> star) by (destruct A; intuition discriminate).
  pose proof (directed_cell_inverse_comparison_formed Sigma (E::Gamma) g
    (wk_ty 1 A) (wk 1 x) (wk 1 y) (wk 1 z) (var 0) nonstar'
    (Logic.proj2 (term_presupposition _ _ _ _ checked z')) z' inv') as motive.
  unfold directed_inverse_proof_transport. fold c E.
  unfold c.
  rewrite <- (proof_change_instance g A x y z v).
  apply equality_point_transport_typed; try assumption.
  - eapply derive; [apply r_side|constructor].
    unfold E,c,inv_cell. rewrite (Logic.proj1 (directed_cell_inverse_shape g A x y z)).
    split; [discriminate|reflexivity].
  - eapply derive; [apply r_side|constructor].
    unfold proof_change_motive,inv_cell,inverse2,eq_,wk_ty. discriminate.
  - rewrite proof_change_instance. exact rt.
Qed.
