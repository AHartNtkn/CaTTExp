(* S139. The raw generating-family entries and the data tested by the
   representation projection. Everything is written in the old syntax.
   In the representation test U and V are pullbacks over W. A map U → V
   over W which is invertible on totals is an equivalence over W. The
   passage from this test to a representing last structure is a later step. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Cells Core.Contract
  Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.Equations
  Core.Fill.
Import ListNotations.

Local Abbreviation term := (Tm Fill.K).
Local Abbreviation v := (@var Fill.K).
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).

(* The universal arrow, as in Core/CotensorsExamples.v, specialized to the
   table with the image. *)
Definition arrow_cone : Ctx Fill.K :=
  ctx [star; star; ob 1 0; ob 1 0; arr (ob 1 0) (v 2) (v 3)].

Definition arrow_entry k j (C : term) : term :=
  at_head st k false 1 j (sig_ix arrow_cone) (subs [C]).

Definition arrow_object := arrow_entry s_form 1.
Definition arrow_source := arrow_entry s_gen 2.
Definition arrow_target := arrow_entry s_gen 3.
Definition universal_arrow := arrow_entry s_gen 4.

Definition label_hom (C : term) := hom (arrow_object C) C.

Definition groupoid_entries (C witness : term) : list (Ty Fill.K) :=
  let H := label_hom C in
  let src := arrow_source C in
  let tgt := arrow_target C in
  [eqv H src tgt;
   eqv (arr H src tgt) (arrow_of cell H src tgt witness) (universal_arrow C)].

(* K, Inv(ev_K), F, π. The seed appendage will use the representation
   projection at the point for the earlier closed argument. *)
Definition generator_context : Ctx Fill.K :=
  ctx ([star] ++ groupoid_entries (v 0) (v 1) ++ [star; ob 3 0]).

Lemma generator_context_ok : ok_ctx Fill.K Fill.T generator_context.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.

(* After the generator add P, T, t : T → P, W, x : W → P, a : W → K.
   The maps x and a, including their dependence on W, are retained. *)
Definition representation_parameters : Ctx Fill.K :=
  extend (extend (extend (extend (extend (extend generator_context
    star) star) (ob 6 5)) star) (ob 8 5)) (ob 8 0).

Definition test_source : term := pull st (v 6) (v 5) (v 7) (v 8) (v 9).
Definition test_target : term := pull st (v 3) (v 0) (v 4) (v 8) (v 10).
Definition source_label : term := p_down st (v 6) (v 5) (v 7) (v 8) (v 9).
Definition target_label : term := p_down st (v 3) (v 0) (v 4) (v 8) (v 10).

Definition representation_test : Ctx Fill.K :=
  let U := test_source in let V := test_target in
  let W := v 8 in let f := v 11 in let c := v 13 in
  extend (extend (extend (extend representation_parameters
    (hom U V))
    (eqv (hom U W) (comp U V f W target_label) source_label))
    (eqv star U V))
    (eqv (hom U V) (bar_ U V c) f).

Lemma representation_test_ok : ok_ctx Fill.K Fill.T representation_test.
Proof.
  apply (check_ctx_sound Fill.K Fill.T (check_premises Fill.K Fill.T 60)
    (check_premises_sound Fill.K Fill.T 60)).
  vm_compute. reflexivity.
Qed.
