(* A section of a map into a fixed leg, over an extension of the test
   domain. The last signature uses the ordinary comma extension. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Subst Core.Structures Core.StructureNames Core.StructuresGenerated.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation B := (v 0).
Local Abbreviation R := (v 1).
Local Abbreviation u := (v 2).
Local Abbreviation M := (v 3).
Local Abbreviation m := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation w := (v 6).
Local Definition extension := ext_head st true R B u W w.
Local Definition extension_projection :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [R; B; u; W; w]).

Definition extension_sections_signature : Ctx K :=
  ctx_of [star; star; ob 1 0; star; ob 3 1; star; ob 5 0; hom extension M;
    eqv (hom extension R) (comp extension M (v 7) R m) extension_projection].
Local Abbreviation E := extension_sections_signature.
Local Abbreviation index := (sig_ix E).

Lemma extension_sections_signature_ok : ok_ctx K bare_kernel E.
Proof.
  apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Theorem extension_sections_generators_ok :
  ok_sub K bare_kernel (Brep.take 5 E) (gen_sub st false 5 index E) E.
Proof.
  apply ordinary_signature_generators_typed.
  - vm_compute. reflexivity.
  - vm_compute. repeat constructor.
  - exact extension_sections_signature_ok.
Qed.

Definition extension_sections_lift : Tm K :=
  at_head st s_lift false 5 5 index (ids (len E)).
Definition extension_sections_object : Tm K := at_head st s_form false 5 5 index (ids 5).

Theorem extension_sections_lift_ok :
  ok_tm K bare_kernel E extension_sections_lift (hom W extension_sections_object).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions extension_sections_generators_ok.
Print Assumptions extension_sections_lift_ok.

Definition extension_sections_projection : Tm K :=
  at_head st s_gen false 5 6 index (ids 5).

Definition extension_sections_lift_over_base : Tm K :=
  usual_lift_cell st cell bare_same (@multimap Empty_set) false 5 6 index.

Theorem extension_sections_lift_over_base_ok :
  ok_tm K bare_kernel E extension_sections_lift_over_base
    (eqv (hom W B) w
      (comp W extension_sections_object extension_sections_lift B extension_sections_projection)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions extension_sections_lift_over_base_ok.

(* Evaluation of the universal section and its comparison over R. *)
Local Abbreviation args := (ids 5).
Local Definition generator i := at_head st s_gen false 5 i (sig_ix E) args.
Definition extension_sections_parameters : Ctx K := Brep.take 5 E.
Definition section_evaluation_domain : Tm K :=
  ext_head st true R B u extension_sections_object extension_sections_projection.
Definition section_evaluation_domain_projection : Tm K :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true))
    (subs [R; B; u; extension_sections_object; extension_sections_projection]).
Definition section_evaluation : Tm K := generator 7.
Definition section_evaluation_over_domain : Tm K := generator 8.

Theorem extension_sections_object_ok :
  ok_tm K bare_kernel extension_sections_parameters extension_sections_object star.
Proof.
  exact (var_subst K bare_kernel _ _ _ extension_sections_generators_ok
    (ctx_scope K bare_kernel _ extension_sections_signature_ok) 5 star eq_refl).
Qed.

Theorem extension_sections_projection_ok :
  ok_tm K bare_kernel extension_sections_parameters extension_sections_projection
    (hom extension_sections_object B).
Proof.
  exact (var_subst K bare_kernel _ _ _ extension_sections_generators_ok
    (ctx_scope K bare_kernel _ extension_sections_signature_ok) 6 (ob 5 0) eq_refl).
Qed.

Local Definition extended_test : Tm K := ext_head st true R B u (v 5) (v 6).
Local Definition test_projection : Tm K :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [R; B; u; v 5; v 6]).

Theorem section_evaluation_ok :
  ok_tm K bare_kernel extension_sections_parameters section_evaluation
    (hom section_evaluation_domain M).
Proof.
  exact (var_subst K bare_kernel _ _ _ extension_sections_generators_ok
    (ctx_scope K bare_kernel _ extension_sections_signature_ok) 7 (hom extended_test M) eq_refl).
Qed.

Theorem section_evaluation_over_domain_ok :
  ok_tm K bare_kernel extension_sections_parameters section_evaluation_over_domain
    (eqv (hom section_evaluation_domain R)
      (comp section_evaluation_domain M section_evaluation R m)
      section_evaluation_domain_projection).
Proof.
  exact (var_subst K bare_kernel _ _ _ extension_sections_generators_ok
    (ctx_scope K bare_kernel _ extension_sections_signature_ok) 8
    (eqv (hom extended_test R) (comp extended_test M (v 7) R m) test_projection) eq_refl).
Qed.

Print Assumptions extension_sections_object_ok.
Print Assumptions extension_sections_projection_ok.
Print Assumptions section_evaluation_ok.
Print Assumptions section_evaluation_over_domain_ok.
