(* Assemble the reverse composite from the three pullback comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution ProductProjectionTyping
  PullbackFormation PullbackMorphismFormation SelfPullFormation SelfPullMorphismFormation
  SelfPullUnitFormation SourceSubstitution.
Import ListNotations.

Section PullbackRows.
Context (E X p W a b i U t s j k h1 h2 : tm).
Let P := pull_sg E X X p (id_ob X).
Let σ := [i; b; a; W]. Let τ := [j; s; t; U].
Let A1 := maps [var 0] (wk 1 E).
Let A2 := maps [var 1] (wk 2 X).
Let A3 := eqm (var 2) (wk 3 X)
  (thenm (var 2) (wk 3 E) (wk 3 X) (var 1) (wk 3 p))
  (thenm (var 2) (wk 3 X) (wk 3 X) (var 0) (wk 3 (id_ob X))).
Let field_of A := field A [Some 1].
Let es1 := [carrier].
Let es2 := [field_of A1; carrier].
Let es3 := [field_of A2; field_of A1; carrier].
Let ones := one_mor Last (entries P) σ.

Lemma pullback_first_morphism_row :
  mor_ty Last (entries P) 1 σ τ [k] ones =
  eqm W E (carried_ (part_at P σ 1) [k; U]) (thenm W U E k t).
Proof.
  change (mor_ty Last (entries P) 1 σ τ [k] ones) with
    (comp_at self_pull Last es1 (atom_of A1 [Some 1]) [W] [U] [k] (one_mor Last es1 [W]) a t).
  pose proof (carrier_cone_morphism_comparison [field_of A3; field_of A2] [i; b] [] A1 (wk 1 E)
    a [W] t [U] [k] eq_refl carrier_cone_base eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es1 in row. rewrite row.
  assert (A : A1[^ [U]] = maps [U] E).
  { change (maps [U] ((wk (length [U]) E)[! [U]]) = maps [U] E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Lemma pullback_second_morphism_row :
  mor_ty Last (entries P) 2 σ τ [h1; k] ones =
  eqm W X (carried_ (part_at P σ 2) [h1; k; t; U]) (thenm W U X k s).
Proof.
  change (mor_ty Last (entries P) 2 σ τ [h1; k] ones) with
    (comp_at self_pull Last es2 (atom_of A2 [Some 1]) [a; W] [t; U] [h1; k] (one_mor Last es2 [a; W]) b s).
  pose proof (carrier_cone_field [] A1 (wk 1 E) carrier_cone_base
    eq_refl (Nat.le_0_l _) (Nat.le_0_l _)) as first.
  pose proof (carrier_cone_morphism_comparison [field_of A3] [i] [field_of A1] A2 (wk 2 X)
    b [a; W] s [t; U] [h1; k] eq_refl first eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es2 in row. rewrite row.
  assert (A : A2[^ [t; U]] = maps [U] X).
  { change (maps [U] ((wk (length [t; U]) X)[! [t; U]]) = maps [U] X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  now rewrite A.
Qed.

Let f := thenm U E X t p.
Let g := thenm U X X s (id_ob X).
Lemma pullback_cell_morphism_row :
  mor_ty Last (entries P) 3 σ τ [h2; h1; k] ones =
  eqq W X (thenm W U X k f) (thenm W U X k g)
    (carried_ (part_at P σ 3) [h2; h1; k; s; t; U]) (wh W U X k f g j).
Proof.
  change (mor_ty Last (entries P) 3 σ τ [h2; h1; k] ones) with
    (comp_at self_pull Last es3 (atom_of A3 [Some 1]) [b; a; W] [s; t; U] [h2; h1; k]
      (one_mor Last es3 [b; a; W]) i j).
  pose proof (pull_signature_tail_carrier_cone E X X p (id_ob X)) as prefix.
  change (carrier_cone ([field_of A2; field_of A1] ++ [carrier])) in prefix.
  pose proof (carrier_cone_morphism_comparison [] [] [field_of A2; field_of A1] A3 (wk 3 X)
    i [b; a; W] j [s; t; U] [h2; h1; k] eq_refl prefix eq_refl eq_refl eq_refl) as row.
  cbv zeta in row. cbn [app] in row. fold es3 in row. rewrite row.
  assert (A : A3[^ [s; t; U]] = eqm U X f g).
  { unfold A3. rewrite subst_eqm. repeat rewrite subst_thenm.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [s; t; U]). }
  now rewrite A.
Qed.
End PullbackRows.

Section SelfPullRows.
Context (E X p : tm).
Let P := pull_sg E X X p (id_ob X).
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let υ := gens P.
Let ones := one_mor Last (entries P) υ.
Local Abbreviation m := (self_m E X p).
Local Abbreviation k := (thenm B E B u m).
Local Abbreviation h1 := (self_e E X p).
Local Abbreviation h2 := (self_x E X p).
Let f := thenm B E X u p.
Let g := thenm B X X q (id_ob X).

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
    replace (mor_ty Last (entries P) 1 υ υ [k] ones) with
      (eqm B E (carried_ (part_at P υ 1) [k; B]) (thenm B B E k u)).
    + exact (self_e_typed Σ Γ E X p registry total base projection).
    + symmetry. exact (pullback_first_morphism_row E X p B u q i B u q i k).
  - change (derivable Σ (j_tm Γ h2 (mor_ty Last (entries P) 2 υ υ [h1; k] ones))).
    replace (mor_ty Last (entries P) 2 υ υ [h1; k] ones) with
      (eqm B X (carried_ (part_at P υ 2) [h1; k; u; B]) (thenm B B X k q)).
    + exact (self_x_typed Σ Γ E X p registry total base projection).
    + symmetry. exact (pullback_second_morphism_row E X p B u q i B u q i k h1).
  - change (derivable Σ (j_tm Γ (self_i E X p) (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones))).
    replace (mor_ty Last (entries P) 3 υ υ [h2; h1; k] ones) with
      (eqq B X (thenm B B X k f) (thenm B B X k g)
        (carried_ (part_at P υ 3) [h2; h1; k; q; u; B]) (wh B B X k f g i)).
    + exact cell_typed.
    + symmetry. exact (pullback_cell_morphism_row E X p B u q i B u q i k h1 h2).
Qed.
End SelfPullRows.
