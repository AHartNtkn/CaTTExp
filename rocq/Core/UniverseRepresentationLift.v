(* The representation lift commutes with projection to the test base.
   Its comparison is the ordinary last lift cell at the projection entry. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep
  Core.StructureNames Core.Structures Core.Kernel Core.FibData
  Core.UniverseEquivalences.
From CaTTExp Require Core.Fill.

Local Abbreviation K := Fill.K.
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation same := (same_head Fill.fill_eqb).
Local Abbreviation mm := (@multimap Fill.fill_name).
Local Abbreviation E := representation_signature.
Local Abbreviation ix := (sig_ix E).

Lemma representation_signature_ok : ok_ctx K Fill.base E.
Proof. exact (fst (checks_sound K Fill.base 60 _ _ _ representation_lift_checked)). Qed.

Definition representation_lift_projection := representation_head s_lift_cell 7 (ids (len E)).

Definition representation_lift_projection_type :=
  comp_ty st cell same mm 6 E 7 (hom (var 6) (var 1)) (ids (len E))
    (gen_sub st false 6 ix E)
    (fun j => representation_head s_lift j (ids (len E)))
    (fun j => representation_head s_lift_cell j (ids (len E))).

Lemma representation_lift_projection_checked :
  checks K Fill.base 60 E representation_lift_projection representation_lift_projection_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem representation_lift_projection_ok :
  ok_tm K Fill.base E representation_lift_projection representation_lift_projection_type.
Proof. exact (snd (checks_sound K Fill.base 60 _ _ _ representation_lift_projection_checked)). Qed.

Theorem representation_lift_projection_at D s :
  ok_sub K Fill.base D s E ->
  ok_tm K Fill.base D (subst_tm representation_lift_projection s)
    (subst_ty representation_lift_projection_type s).
Proof.
  intros test.
  exact (tm_subst K Fill.base _ _ _ test (ctx_scope K Fill.base _ representation_signature_ok)
    _ _ representation_lift_projection_ok).
Qed.

Print Assumptions representation_lift_projection_at.
