(* The representation lift commutes with projection to the test base.
   Its comparison is the ordinary last lift cell at the projection entry. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep
  Core.StructureNames Core.Structures Core.Kernel Core.FibData
  Core.UniverseEquivalences Core.StructuresGenerated.
From CaTTExp Require Core.Desc Core.Fill.

Local Abbreviation K := Fill.K.
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation same := (same_head Fill.fill_eqb).
Local Abbreviation mm := (@multimap Fill.fill_name).
Local Abbreviation E := representation_signature.
Local Abbreviation ix := (sig_ix E).

Lemma representation_signature_ok : ok_ctx K Fill.base E.
Proof. exact (fst (checks_sound K Fill.base 60 _ _ _ representation_lift_checked)). Qed.

Lemma representation_signature_read :
  structure_sig st cell same mm false 6 ix = Some E.
Proof. vm_compute. reflexivity. Qed.

Theorem representation_generators_ok :
  ok_sub K Fill.base (Brep.take 6 E) (gen_sub st false 6 ix E) E.
Proof.
  apply ordinary_signature_generators_typed.
  - exact representation_signature_read.
  - vm_compute. repeat constructor.
  - exact representation_signature_ok.
Qed.

Theorem representation_generators_at D s :
  ok_sub K Fill.base D s (Brep.take 6 E) ->
  ok_sub K Fill.base D (compose (gen_sub st false 6 ix E) s) E.
Proof.
  intros parameters.
  apply (sub_subst K Fill.base (Brep.take 6 E) D s parameters).
  - apply (ctx_scope K Fill.base), Desc.take_ok, representation_signature_ok.
  - exact representation_generators_ok.
  - exact (ctx_scope K Fill.base _ representation_signature_ok).
Qed.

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

Print Assumptions representation_generators_at.
Print Assumptions representation_lift_projection_at.
