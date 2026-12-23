(* The clauses of Core/SurfaceClauses.v for cells of type ≡, in the table of
   ContractExamples.v, over x, y, c : x ≡ y, z, d : y ≡ z *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.SurfaceTheory Core.SurfaceClauses Core.SortedWords.
From CaTTExp Require Core.Words Core.ContractExamples.
Module E := CaTTExp.Core.ContractExamples.
Import ListNotations.
Local Abbreviation K := E.name.
Local Abbreviation T := E.T.
Local Abbreviation v := (@var K).
Local Abbreviation G := E.C2.
Local Abbreviation join := (join E.rule_).
Local Abbreviation refl_cell := (refl_cell E.rule_).
Local Abbreviation bar := (bar E.rule_).
Definition x : Words.cell := (star, v 0).
Definition c : Words.cell := (E.e (v 0) (v 1), v 2).
Definition d : Words.cell := (E.e (v 1) (v 3), v 4).

(* On arrows [join] is the composite of Core/Words.v. *)
Example join_arrows : join 0 (Words.one x) (E.o (v 0) (v 1), v 2) = Words.comp 0 (Words.one x) (E.o (v 0) (v 1), v 2).
Proof. vm_compute. reflexivity. Qed.
Section Examples.
Context (comparable : K -> Data K -> Data K -> Prop) (comparable_refl : forall k ix, comparable k ix ix).
Local Abbreviation surface := (surface K T comparable (fun _ _ _ => False) E.rule_).
Local Abbreviation typed := (typed_with K T comparable surface G).
Lemma T_in t A : checks K T 40 G t A = true -> typed t A.
Proof. intros h. constructor. apply T_tm. exact (snd (checks_sound K T 40 G t A h)). Qed.
Local Ltac kernel := cbv beta; apply T_in; vm_compute; reflexivity.
Lemma G_ok : context_with K T comparable surface G.
Proof. constructor. apply T_ctx. exact (fst (checks_sound K T 40 G (v 2) (E.e (v 0) (v 1)) eq_refl)). Qed.
Lemma at_x : word E.rule_ G x. Proof. now apply word_variable. Qed.
Lemma at_c : word E.rule_ G c. Proof. now apply word_variable. Qed.
Lemma at_d : word E.rule_ G d. Proof. now apply word_variable. Qed.
Lemma meet_cd : composable 0 c d. Proof. cbv; auto. Qed.
Lemma unit_c : composable 0 (refl_cell x) c. Proof. cbv; auto. Qed.
Lemma by_words a b : sorted_over K E.rule_ (typed_with K T comparable surface) G a b -> surface (snd a) (snd b).
Proof.
  intros e. rewrite <- (proj1 (proj2 (subst_ids 5)) (snd a)), <- (proj1 (proj2 (subst_ids 5)) (snd b)).
  apply surface_fixed. apply (clause_sorted _ _ _ _ _ _ _ G); [exact G_ok|reflexivity|exact e|reflexivity].
Qed.
(* refl_x · c ≈ c *)
Lemma unit_law : surface (snd (join 0 (refl_cell x) c)) (snd c).
Proof.
  apply by_words, eq_law; [apply word_join; [exact unit_c|exact (word_unit _ _ false x at_x)|exact at_c]|exact at_c|kernel|kernel|].
  exact (law_unit_left E.rule_ false 0 c unit_c).
Qed.
(* (u): |refl_x| ≈ 1_x *)
Example bar_refl : surface (snd (bar (refl_cell x))) (snd (Words.one x)).
Proof.
  apply by_words, eq_law; [apply word_bar; [reflexivity|exact (word_unit _ _ false x at_x)]|exact (word_unit _ _ true x at_x)|kernel|kernel|apply law_bar_refl; reflexivity].
Qed.
(* (i≡): |c · d| ≈ |c| ; |d| *)
Example bar_join : surface (snd (bar (join 0 c d))) (snd (join 0 (bar c) (bar d))).
Proof.
  apply by_words, eq_law; [apply word_bar; [reflexivity|]; apply word_join; auto using meet_cd, at_c, at_d
    |apply word_join; [cbv; auto|apply word_bar; auto using at_c|apply word_bar; auto using at_d]|kernel|kernel|].
  apply law_bar_join; [reflexivity|reflexivity|exact meet_cd|reflexivity].
Qed.
(* (ii) at type ≡: the coherence refl_x · c ≡ c is refl. *)
Definition ends : Ty K := between K false (E.e (v 0) (v 1)) (snd (join 0 (refl_cell x) c)) (snd c).
Definition unitor : Tm K := E.c_ G ends (ids 5).
Example unitor_trivial : surface unitor (snd (refl_cell (join 0 (refl_cell x) c))).
Proof.
  apply surface_fixed.
  assert (same : approx K T surface comparable G (E.e (v 0) (v 1)) (snd (join 0 (refl_cell x) c)) (snd c)).
  { apply approx_next with (snd c); [kernel|apply step_clause, unit_law|constructor; kernel]. }
  assert (good : checks K T 40 G unitor ends = true) by (vm_compute; reflexivity).
  destruct (checks_sound K T 40 G unitor ends good) as [g t].
  pose proof (clause_plain K T (fun _ _ _ => False) E.rule_ (context_with K T comparable surface) (typed_with K T comparable surface) (approx K T surface comparable) false G
    (E.e (v 0) (v 1)) (snd (join 0 (refl_cell x) c)) (snd c)) as clause.
  destruct (full_contraction E.rule_ G) as [[[G0 k] keep]|] eqn:here; [|vm_compute in here; discriminate].
  assert (form : unitor = former (E.rule_ plain_name) (index G ends G0 (subst_ty ends k) keep) (ids 5)).
  { unfold unitor, coh_, coherence. unfold full_contraction, contraction in here. now rewrite here. }
  specialize (clause G0 (subst_ty ends k) keep (ids 5)). cbv zeta in clause. rewrite form in *.
  specialize (clause (inhabits g) (inhabits t) same (fun _ => eq_refl) eq_refl).
  unfold trivial in clause. now rewrite (proj1 (subst_ids 5)), (proj1 (proj2 (subst_ids 5))) in clause.
Qed.
End Examples.
