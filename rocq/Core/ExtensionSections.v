(* A section of a map into a fixed leg, over an extension of the test
   domain. The last signature uses the ordinary comma extension. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Structures Core.StructureNames Core.StructuresGenerated.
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
Local Definition extension_sections := at_head st s_form false 5 5 index (ids 5).

Theorem extension_sections_lift_ok :
  ok_tm K bare_kernel E extension_sections_lift (hom W extension_sections).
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
      (comp W extension_sections extension_sections_lift B extension_sections_projection)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions extension_sections_lift_over_base_ok.
