(* Slot-reader regressions and a nonconstant fibre diagram. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.Structures
  Core.FibData Core.Subst Core.Contract Core.StructureNames Core.UniverseDeclarations Core.UniverseClosure
  Core.UniverseClosureChecking.
From CaTTExp Require Core.Desc Core.Multimap Core.Products Core.CarrierData
  Core.TopGroupoid Core.GroupoidFibrations Core.FibDataExamples.
Import ListNotations.

Local Abbreviation K := (head declaration_name).

Local Abbreviation st := (@structure declaration_name).
Local Abbreviation mm := (@multimap declaration_name).
Local Abbreviation v := (@var K).

Example nullary_first_carrier_typed :
  Typing.checks K (declaration_table []) 60 empty (Products.unit_obj st mm) star = true.
Proof. vm_compute. reflexivity. Qed.

Example nullary_source_has_no_slots :
  external_objects 60 0 (SignatureObject (Products.unit_obj st mm)) = Some [].
Proof. vm_compute. reflexivity. Qed.

Definition diagonal_product (X : Tm K) : Tm K :=
  at_head st s_form false 2 2 (sig_ix (@prod_sig K)) (subs [X; X]).

Definition based_prefix : Ctx K :=
  ctx_of [star; arr star (v 0) (diagonal_product (v 0));
          star; arr star (v 2) (diagonal_product (v 2))].

Definition based_index : Data K :=
  d_ctx based_prefix [] (d_sub (subs [v 0; v 1; v 0; v 1]) d_nil).

Definition based_first_carrier : Tm K :=
  at_head st s_form true 2 2 based_index (ids 2).

Example based_prefix_accepts_covariant_target :
  Typing.checks K (declaration_table []) 60 (Brep.take 2 based_prefix)
    based_first_carrier star = true.
Proof. vm_compute. reflexivity. Qed.

Example dependent_target_reads_only_external_base :
  external_objects 60 2 (SignatureObject based_first_carrier) =
    Some [v 0; diagonal_product (v 0)].
Proof. vm_compute. reflexivity. Qed.

Definition escaped_open_argument : Tm K :=
  at_head st s_form false 1 1 (sig_ix (ctx_of [star; star])) (subs [v 500]).

Example escaped_open_argument_is_rejected :
  external_objects 60 0 (SignatureObject escaped_open_argument) = None.
Proof. vm_compute. reflexivity. Qed.

Definition shadowed_open_argument : Tm K :=
  at_head st s_form false 1 1 (sig_ix (ctx_of [star; star])) (subs [v 0]).

(* A reader admitting the malformed argument as bound against the future
   allocation emits no slots here. *)
Example shadowed_open_argument_is_rejected :
  external_objects 60 0 (SignatureObject shadowed_open_argument) = None.
Proof. vm_compute. reflexivity. Qed.

Definition open_unary_signature : Ctx K := ctx_of [star; star; ob 1 0].
Definition open_unary (X : Tm K) : Tm K :=
  at_head st s_form false 1 1 (sig_ix open_unary_signature) (subs [X]).

Definition nested_open_signature : Ctx K :=
  ctx_of [star; hom (v 0) (open_unary (open_unary (v 0)))].
Definition nested_open_object : Tm K :=
  at_head st s_form false 0 0 (sig_ix nested_open_signature) sub_empty.

Example nested_open_is_typed :
  Typing.checks K (declaration_table []) 60 empty nested_open_object star = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_open_has_no_external_slots :
  external_objects 60 0 (SignatureObject nested_open_object) = Some [].
Proof. vm_compute. reflexivity. Qed.

Definition fixed_coefficient : Tm K := diagonal_product unit_object.
Definition fixed_multimap_source : Tm K :=
  former (mm (Multimap.mm_list 0)) d_nil (subs [v 0; fixed_coefficient]).
Definition fixed_multimap_signature : Ctx K :=
  ctx_of [star; hom fixed_multimap_source (v 0)].
Definition fixed_multimap_object : Tm K :=
  at_head st s_form false 0 0 (sig_ix fixed_multimap_signature) sub_empty.

Example fixed_multimap_is_typed :
  Typing.checks K (declaration_table []) 60 empty fixed_multimap_object star = true.
Proof. vm_compute. reflexivity. Qed.

Example fixed_multimap_coefficient_is_atomic :
  external_objects 60 0 (SignatureObject fixed_multimap_object) = Some [fixed_coefficient].
Proof. vm_compute. reflexivity. Qed.

(* A dependency in the type of a later parameter makes A fixed. *)
Definition dependent_parameter_signature : Ctx K :=
  ctx_of [star; ob 0 0; star; ob 2 0].
Definition dependent_parameter_object (X f : Tm K) : Tm K :=
  at_head st s_form false 2 2 (sig_ix dependent_parameter_signature) (subs [X; f]).
Definition invalid_fixed_arg_signature : Ctx K :=
  ctx_of [star; ob 0 0; hom (v 0) (dependent_parameter_object (v 0) (v 1))].
Definition invalid_fixed_arg_object : Tm K :=
  at_head st s_form false 0 0 (sig_ix invalid_fixed_arg_signature) sub_empty.

Example enclosing_carrier_cannot_fill_fixed_argument :
  external_objects 60 0 (SignatureObject invalid_fixed_arg_object) = None.
Proof. vm_compute. reflexivity. Qed.

Example enclosing_carrier_in_fixed_argument_is_ill_formed :
  Typing.checks K (declaration_table []) 60 empty invalid_fixed_arg_object star = false.
Proof. vm_compute. reflexivity. Qed.

(* The inclusion of the first point of a discrete pair. The base for
   closure is terminal, while the second projection is this inclusion.
   Its groupoid fibration data are obtained by ordinary substitution. *)
Section DiscretePair.
Context {L : Type} (structure_head : st_name -> L) (cell_head : coh_name -> L).

Definition pair_signature : Ctx L := ctx_of [star; star; ob 0 1; ob 0 1].
Definition pair_index : Data L :=
  d_ctx pair_signature []
    (d_ctx (ctx_of (CarrierData.grpd1 structure_head cell_head (var 1) 4)) [] d_nil).
Definition pair_generator (point : Tm L) kind j : Tm L :=
  at_head structure_head kind true 1 j pair_index (subs [point]).
End DiscretePair.

Local Abbreviation cell := (@rule declaration_name).
Definition discrete_pair := pair_generator st cell unit_object s_form 1.
Definition first_point := pair_generator st cell unit_object s_gen 2.
Definition second_point := pair_generator st cell unit_object s_gen 3.

Local Abbreviation bare := (head Empty_set).
Local Abbreviation pair_entry :=
  (pair_generator (@structure Empty_set) (@rule Empty_set) TopGroupoid.top_).

Definition point_inclusion_data : Sub bare :=
  subs [pair_entry s_form 1; pair_entry s_gen 4; pair_entry s_gen 5;
    TopGroupoid.top_; pair_entry s_gen 2].

Definition point_inclusion_fibration : Sub bare :=
  compose GroupoidFibrations.fibration point_inclusion_data.

Theorem point_inclusion_fibration_ok :
  ok_sub bare bare_kernel empty point_inclusion_fibration FibDataExamples.F.
Proof.
  assert (args : ok_sub bare bare_kernel empty point_inclusion_data GroupoidFibrations.Ge).
  { apply (check_sub_sound bare bare_kernel (check_premises bare bare_kernel 60)
      (check_premises_sound bare bare_kernel 60)).
    vm_compute. reflexivity. }
  assert (source : ok_ctx bare bare_kernel GroupoidFibrations.Ge).
  { apply (check_ctx_sound bare bare_kernel (check_premises bare bare_kernel 60)
      (check_premises_sound bare bare_kernel 60)).
    vm_compute. reflexivity. }
  exact (sub_subst bare bare_kernel _ _ _ args (ctx_scope bare bare_kernel _ source)
    _ _ GroupoidFibrations.groupoid_fibration
    (ctx_scope bare bare_kernel _ FibDataExamples.fib_ok)).
Qed.

Print Assumptions point_inclusion_fibration_ok.

Definition varying_closure_diagram : Sub K :=
  let grp := map (fun t => relabel_tm include_fill (Fill.in_tm t))
    [TopGroupoid.top_c; TopGroupoid.top_r] in
  let over_pair := relabel_sub include_fill (Fill.in_sub point_inclusion_fibration) in
  subs ([unit_object] ++ grp ++
    [discrete_pair; subst_tm map_to_unit (subs [discrete_pair])] ++
    skipn 1 (sub_list over_pair)).

Example varying_fibre_reads_the_two_totals_and_point :
  external_objects 60 1 (SignatureObject (fibre_at varying_closure_diagram total_fibre)) =
    Some [unit_object; discrete_pair; unit_object].
Proof. vm_compute. reflexivity. Qed.

Example graded_pair_has_no_external_slots :
  external_objects 60 0 (SignatureObject discrete_pair) = Some [].
Proof. vm_compute. reflexivity. Qed.

Example discrete_pair_points_are_typed :
  Typing.checks K (declaration_table []) 60 empty first_point (hom unit_object discrete_pair) = true /\
  Typing.checks K (declaration_table []) 60 empty second_point (hom unit_object discrete_pair) = true.
Proof. vm_compute. split; reflexivity. Qed.

Definition fixed_pullback_leg := Products.unit_obj st mm.
Definition fixed_leg_signature : Ctx K :=
  ctx_of [star; hom (v 0) unit_object;
    hom (v 0) (Desc.pull st fixed_pullback_leg unit_object
      (subst_tm map_to_unit (subs [fixed_pullback_leg])) (v 0) (v 1))].
Definition fixed_leg_presentation :=
  at_head st s_form false 0 0 (sig_ix fixed_leg_signature) sub_empty.

Example fixed_pullback_leg_is_typed :
  Typing.checks K (declaration_table []) 60 empty fixed_leg_presentation star = true.
Proof. vm_compute. reflexivity. Qed.

Example fixed_pullback_reads_its_leg_and_base :
  external_objects 60 0 (SignatureObject fixed_leg_presentation) =
    Some [fixed_pullback_leg; unit_object].
Proof. vm_compute. reflexivity. Qed.

Definition fibre_at_pair_point (point : Tm K) :=
  subst_tm (fibre_at varying_closure_diagram total_fibre) (subs [point]).

Example varying_fibre_specializes_at_both_points :
  Typing.checks K (declaration_table []) 60 empty (fibre_at_pair_point first_point) star = true /\
  Typing.checks K (declaration_table []) 60 empty (fibre_at_pair_point second_point) star = true.
Proof. vm_compute. split; reflexivity. Qed.
