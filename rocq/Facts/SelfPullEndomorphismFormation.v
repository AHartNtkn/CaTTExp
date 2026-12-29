(* Assemble the reverse composite from the three pullback comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution ProductProjectionTyping
  PullbackFormation PullbackMorphismFormation SelfPullFormation SelfPullMorphismFormation
  SelfPullUnitFormation SourceSubstitution.
Import ListNotations.

Section PullbackRows.
Context (E X p : tm).
Let P := pull_sg E X X p (id_ob X).
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let υ := gens P.
Let A1 := maps [var 0] (wk 1 E).
Let A2 := maps [var 1] (wk 2 X).
Let A3 := eqm (var 2) (wk 3 X)
  (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p))
  (thenm (var 2) (wk 3 X) (wk 3 X) (var 0) (wk 3 (id_ob X))).
Let field_of A := field A [Some 1].
Let es1 := [carrier].
Let es2 := [field_of A1; carrier].
Let es3 := [field_of A2; field_of A1; carrier].
Let ones := one_mor Last (entries P) υ.
Local Abbreviation m := (self_m E X p).
Local Abbreviation k := (thenm B E B u m).
Local Abbreviation h1 := (self_e E X p).
Local Abbreviation h2 := (self_x E X p).

Local Lemma self_e_row :
  mor_ty Last (entries P) 1 υ υ [k] ones =
  eqm B E (carried_ (part_at P υ 1) [k; B]) (thenm B B E k u).
Proof.
  change (mor_ty Last (entries P) 1 υ υ [k] ones) with
    (comp_at self_pull Last es1 (atom_of A1 [Some 1]) [B] [B] [k] (one_mor Last es1 [B]) u u).
  pose proof (carrier_cone_endomorphism_comparison [field_of A3; field_of A2] [i; q] [] A1 (wk 1 E)
    u [B] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es1 in row. rewrite row.
  assert (A : A1[^ [B]] = maps [B] E).
  { change (maps [B] ((wk (length [B]) E)[! [B]]) = maps [B] E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Local Lemma self_x_row :
  mor_ty Last (entries P) 2 υ υ [h1; k] ones =
  eqm B X (carried_ (part_at P υ 2) [h1; k; u; B]) (thenm B B X k q).
Proof.
  change (mor_ty Last (entries P) 2 υ υ [h1; k] ones) with
    (comp_at self_pull Last es2 (atom_of A2 [Some 1]) [u; B] [u; B] [h1; k] (one_mor Last es2 [u; B]) q q).
  pose proof (carrier_cone_field [] A1 (wk 1 E) carrier_cone_base
    eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_endomorphism_comparison [field_of A3] [i] [field_of A1] A2 (wk 2 X)
    q [u; B] [h1; k] eq_refl first eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es2 in row. rewrite row.
  assert (A : A2[^ [u; B]] = maps [B] X).
  { change (maps [B] ((wk (length [u; B]) X)[! [u; B]]) = maps [B] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Let f := thenm B E X u p.
Let g := thenm B X X q (id_ob X).
Local Lemma self_i_row :
  mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones =
  eqq B X (thenm B B X k f) (thenm B B X k g)
    (carried_ (part_at P υ 3) [h2; h1; k; q; u; B]) (wh B B X k f g i).
Proof.
  change (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones) with
    (comp_at self_pull Last es3 (atom_of A3 [Some 1]) [q; u; B] [q; u; B] [h2; h1; k]
      (one_mor Last es3 [q; u; B]) i i).
  pose proof (pull_signature_tail_carrier_cone E X X p (id_ob X)) as prefix.
  change (carrier_cone ([field_of A2; field_of A1] ++ [carrier])) in prefix.
  pose proof (carrier_cone_endomorphism_comparison [] [] [field_of A2; field_of A1] A3 (wk 3 X)
    i [q; u; B] [h2; h1; k] eq_refl prefix eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es3 in row. rewrite row.
  assert (A : A3[^ [q; u; B]] = eqm B X f g).
  { unfold A3, eqm. rewrite subst_eqT. repeat rewrite subst_thenm.
    change (eqm B ((wk (length [q; u; B]) X)[! [q; u; B]])
      (thenm B ((wk (length [q; u; B]) E)[! [q; u; B]]) ((wk (length [q; u; B]) X)[! [q; u; B]])
        u ((wk (length [q; u; B]) p)[! [q; u; B]]))
      (thenm B ((wk (length [q; u; B]) X)[! [q; u; B]]) ((wk (length [q; u; B]) X)[! [q; u; B]])
        q ((wk (length [q; u; B]) (id_ob X))[! [q; u; B]])) = eqm B X f g).
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [q; u; B]). }
  now rewrite A.
Qed.

Theorem self_pull_right_unit_typed_from_cell Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ (self_i E X p) (eqq B X (thenm B B X k f) (thenm B B X k g)
    (carried_ (part_at P υ 3) [h2; h1; k; q; u; B]) (wh B B X k f g i))) ->
  derivable Σ (j_tm Γ (self_pull_right_unit E X p) (eqm B B k (id_ob B))).
Proof.
  intros registry total base projection cell_typed.
  apply self_pull_right_unit_typed_from_morphism; try assumption.
  apply pullback_endomorphism_arguments; [exact registry| | | | |].
  - unfold P. now apply pull_signature_formed; try apply object_identity_typed.
  - change (derivable Σ (j_tm Γ k (maps [B] B))).
    assert (B_typed : derivable Σ (j_tm Γ B star)).
    { unfold B, P. now apply pull_typed; try apply object_identity_typed. }
    unfold k. apply thenm_typed; try assumption.
    + unfold u, B, P. now apply pull_first_projection_typed; try apply object_identity_typed.
    + now apply self_m_typed.
  - change (derivable Σ (j_tm Γ h1 (mor_ty Last (entries P) 1 υ υ [k] ones))).
    rewrite self_e_row. exact (self_e_typed Σ Γ E X p registry total base projection).
  - change (derivable Σ (j_tm Γ h2 (mor_ty Last (entries P) 2 υ υ [h1; k] ones))).
    rewrite self_x_row. exact (self_x_typed Σ Γ E X p registry total base projection).
  - change (derivable Σ (j_tm Γ (self_i E X p) (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones))).
    now rewrite self_i_row.
Qed.
End PullbackRows.
