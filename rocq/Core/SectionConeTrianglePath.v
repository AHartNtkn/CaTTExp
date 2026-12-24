(* Changing the last triangle of a section cone by a path changes its
   ordinary lift by a path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Telescope Core.ContractInduction Core.Cells Core.FibData Core.Subst
  Core.Structures Core.StructureNames Core.ExtensionSections.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation P := extension_sections_signature.
Local Abbreviation J := extension_sections_object.
Local Abbreviation W := (v 5).
Local Definition triangle_type : Ty K := entry P 8.
Local Definition lift_with (triangle : Tm K) :=
  subst_tm extension_sections_lift (sub_extend (ids 8) triangle).
Local Definition motive := eqv (hom W J) extension_sections_lift (lift_with (v 9)).
Local Definition refl_lift := refl_ cell (hom W J) extension_sections_lift.

Definition section_triangle_path_context :=
  extend (extend P triangle_type) (eqv triangle_type (v 8) (v 9)).
Definition section_triangle_path :=
  ind cell P triangle_type (v 8) motive false (sub_extend (ids 11) refl_lift).
Theorem section_triangle_path_ok :
  ok_tm K bare_kernel section_triangle_path_context section_triangle_path motive.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions section_triangle_path_ok.
