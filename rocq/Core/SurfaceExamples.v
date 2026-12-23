(* T_≈ of Core/SurfaceClauses.v in the table of ContractExamples.v (the kernel without structures), over x, y, f : x → y *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.SurfaceTheory Core.SurfaceClauses.
From CaTTExp Require Core.Words Core.ContractExamples.
Module E := CaTTExp.Core.ContractExamples.
Module C := CaTTExp.Core.Words.
Import ListNotations.
Local Abbreviation K := E.name.
Local Abbreviation T := E.T.
Local Abbreviation v := (@var K).
Section Examples.
(* Any condition on indices, and no value in V_∞ *)
Context (comparable : K -> Data K -> Data K -> Prop) (comparable_refl : forall k ix, comparable k ix ix).
Local Abbreviation surface := (surface K T comparable (fun _ _ _ => False) E.rule_).
Local Abbreviation approx := (approx K T surface comparable).

Definition G : Ctx K := E.ctx [star; star; E.o (v 0) (v 1)].
Definition x : C.cell := (star, v 0).
Definition f : C.cell := (E.o (v 0) (v 1), v 2).
Definition xf : C.cell := C.comp 0 (C.one x) f.
Lemma T_in t A : checks K T 40 G t A = true -> inhabited (sf_tm K T surface comparable G t A).
Proof. intros h. constructor. apply T_tm. exact (snd (checks_sound K T 40 G t A h)). Qed.
Lemma same_type : fst xf = fst f. Proof. reflexivity. Qed.

(* (i): 1_x ; f ≈ f *)
Lemma unit_clause : surface (snd xf) (snd f).
Proof.
  rewrite <- (proj1 (proj2 (subst_ids 3)) (snd xf)), <- (proj1 (proj2 (subst_ids 3)) (snd f)).
  apply surface_fixed. apply (clause_word _ _ _ _ _ _ _ G); [constructor; apply T_ctx; exact (fst (checks_sound K T 40 G (v 2) (E.o (v 0) (v 1)) eq_refl))| |reflexivity]. unfold equal_over.
  assert (at_x : C.W.word (C.W.variable (C.in_ctx G)) (C.in_cell x)) by (apply C.W.word_atom; exists 0; split; reflexivity).
  assert (at_f : C.W.word (C.W.variable (C.in_ctx G)) (C.in_cell f)) by (apply C.W.word_atom; exists 2; split; reflexivity).
  assert (comp0 : C.W.composable 0 (C.W.one (C.in_cell x)) (C.in_cell f)) by (unfold C.W.composable; cbn; auto).
  assert (read : C.in_cell xf = C.W.comp 0 (C.W.one (C.in_cell x)) (C.in_cell f)) by (unfold xf; rewrite C.in_comp, C.in_one; reflexivity).
  apply C.W.word_law.
  - rewrite read. apply C.W.word_comp; [exact comp0|now apply C.W.word_one|exact at_f].
  - exact at_f.
  - exists xf. split; [reflexivity|]. apply T_in. vm_compute. reflexivity.
  - exists f. split; [reflexivity|]. apply T_in. vm_compute. reflexivity.
  - rewrite read. exact (C.W.law_unit_left 0 (C.in_cell f) comp0).
Qed.
Lemma unit_law : approx G (E.o (v 0) (v 1)) (snd xf) (snd f).
Proof.
  apply approx_next with (snd f); [apply T_in; vm_compute; reflexivity|apply step_clause, unit_clause|constructor; apply T_in; vm_compute; reflexivity].
Qed.
(* (ii): so the coherence 1_x ; f → f is the identity. Its condition is ≈, and not equality of words. *)
Definition unitor : Tm K := coh G (arr (E.o (v 0) (v 1)) (snd xf) (snd f)) (ids 3).
Example unitor_trivial : surface unitor (snd (C.one xf)).
Proof.
  apply surface_fixed. rewrite <- (proj1 (proj2 (subst_ids 3)) (snd (C.one xf))).
  apply (clause_unit K T _ _ _ _ _ G (E.o (v 0) (v 1)) (snd xf) (snd f) (ids 3)); [|exact unit_law|reflexivity].
  constructor. refine (snd (checks_sound K T 40 G _ _ _)). vm_compute. reflexivity.
Qed.
(* T_≈ types more than T: the identity of f has the type 1_x ; f → f there. *)
Definition wanted : Ty K := arr (E.o (v 0) (v 1)) (snd xf) (snd f).
Example more_typed : inhabited (sf_tm K T surface comparable G (snd (C.one f)) wanted).
Proof.
  constructor. apply sf_convert with (arr (E.o (v 0) (v 1)) (snd f) (snd f)).
  - apply T_tm. refine (snd (checks_sound K T 40 G _ _ _)). vm_compute. reflexivity.
  - apply T_ty. exact (coh_type K T G G wanted (ids 3) wanted (snd (checks_sound K T 40 G unitor wanted ltac:(vm_compute; reflexivity)))).
  - constructor; [apply step_refl; exact comparable_refl|apply step_back, unit_clause|apply step_refl; exact comparable_refl].
Qed.
Example less_typed : ~ inhabited (ok_tm K T G (snd (C.one f)) wanted).
Proof.
  intros [d]. assert (e : ok_tm K T G (snd (C.one f)) (arr (E.o (v 0) (v 1)) (snd f) (snd f))) by (refine (snd (checks_sound K T 40 G _ _ _)); vm_compute; reflexivity).
  pose proof (ok_unique K T G _ _ _ d e) as same. discriminate same.
Qed.
End Examples.
