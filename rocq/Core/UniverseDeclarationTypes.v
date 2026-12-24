(* The conclusions of the two S139 declaration schemes, as dependent
   contexts. Their image terms still use the image row of Core/Fill.v.
   Admission of declarations will also check their scope and premises. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames
  Core.FibData Core.Kernel Core.Fill Core.UniverseRepresentations Core.UniverseEquivalences
  Core.UniverseClosure Core.UniverseMembership.
Import ListNotations.

Local Abbreviation term := (Tm Fill.K).
Local Abbreviation v := (@var Fill.K).
Local Abbreviation st := (@structure Fill.fill_name).

Definition add_membership (prefix : Ctx Fill.K) (P : term)
    (families : Sub Fill.K) : Ctx Fill.K :=
  let R := representations families in
  let r := representation_projection families in
  extend (extend prefix (image_comparison_type R P r))
    (image_arrow_type R P r (v (len prefix))).

(* A; K, Inv(ev_K), F, and the generating map F → K. *)
Definition seed_parameters : Ctx Fill.K :=
  instantiate (ctx [star]) 0 sub_empty generator_context.

Definition terminal_map (A : term) : term :=
  at_head st s_lift false 0 0 (sig_ix (ctx [star])) (subs [A]).

Definition generator_conclusion : Ctx Fill.K :=
  add_membership seed_parameters point
    (subs [v 0; point; terminal_map (v 0); v 4; v 1; v 5]).

(* The closed closure diagram is followed by a lookup of the chosen
   generation. Only the two image witnesses are appended to the prefix. *)
Definition closure_parameters : Ctx Fill.K :=
  instantiate closure_diagram 0 sub_empty generator_context.

Definition closure_conclusion : Ctx Fill.K :=
  let k := len closure_diagram in
  add_membership closure_parameters (v 0)
    (subs [v 5; v 0; composite; v (k + 3); v k; v (k + 4)]).

Lemma generator_conclusion_ok : ok_ctx Fill.K Fill.T generator_conclusion.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.

Lemma closure_conclusion_ok : ok_ctx Fill.K Fill.T closure_conclusion.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.
