(* Cone maps comparing consecutive restrictions with restriction along
   their composite in the ordinary pullback syntax. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Definition consecutive_restriction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 3].

Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation S := (v 5).
Local Abbreviation w := (v 6).
Local Abbreviation ru := (mp R B u).
Local Abbreviation sw := (mp S R w).
Local Abbreviation P := (pull st A B p R u).
Local Abbreviation a := (p_up st A B p R u).
Local Abbreviation r := (p_down st A B p R u).
Local Abbreviation Q := (pull st P R r S w).
Local Abbreviation q := (p_up st P R r S w).
Local Abbreviation s := (p_down st P R r S w).
Local Abbreviation composite := (tm (cmp sw ru)).
Local Abbreviation F := (pull st A B p S composite).
Local Abbreviation f := (p_up st A B p S composite).
Local Abbreviation z := (p_down st A B p S composite).

Local Definition consecutive_cone : eq_ (K := K) :=
  let left := mp Q P q in
  let right := mp Q S s in
  let pa := mp P A a in
  let pr := mp P R r in
  let ap := mp A B p in
  let top := eqn P B (tm (cmp pa ap)) (tm (cmp pr ru))
    (p_cell st A B p R u) in
  let bottom := eqn Q R (tm (cmp left pr)) (tm (cmp right sw))
    (p_cell st P R r S w) in
  path cell (assoc cell left pa ap)
    [pre_ cell left top; turn cell (assoc cell left pr ru);
      post_ cell bottom ru; assoc cell right sw ru].

Local Definition consecutive_left := comp Q P q A a.

Definition consecutive_restriction_map : Tm K :=
  pair_ st A B p S composite Q consecutive_left s (pf consecutive_cone).

Local Abbreviation to_R := (tm (cmp (mp F S z) sw)).

Local Definition composite_cone : Tm K :=
  let right := mp F S z in
  let cone := eqn F B (tm (cmp (mp F A f) (mp A B p)))
    (tm (cmp right (cmp sw ru))) (p_cell st A B p S composite) in
  pf (path cell cone [turn cell (assoc cell right sw ru)]).

Definition composite_restriction_first_leg : Tm K :=
  pair_ st A B p R u F f to_R composite_cone.

Definition composite_restriction_first_over_right : Tm K :=
  pair_down st cell A B p R u F f to_R composite_cone.

Local Definition composite_over_R : Tm K :=
  pf (turn cell (eqn F R to_R
    (comp F P composite_restriction_first_leg R r) composite_restriction_first_over_right)).

Definition composite_restriction_map : Tm K :=
  pair_ st P R r S w F composite_restriction_first_leg z composite_over_R.

Theorem consecutive_restriction_map_ok :
  ok_tm K bare_kernel consecutive_restriction_context consecutive_restriction_map (hom Q F).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Theorem composite_restriction_map_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_map (hom F Q).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions consecutive_restriction_map_ok.
Print Assumptions composite_restriction_map_ok.

Definition consecutive_restriction_over_base : Tm K :=
  pair_down st cell A B p S composite Q consecutive_left s (pf consecutive_cone).

Definition composite_restriction_over_base : Tm K :=
  pair_down st cell P R r S w F composite_restriction_first_leg z composite_over_R.

Theorem consecutive_restriction_over_base_ok :
  ok_tm K bare_kernel consecutive_restriction_context consecutive_restriction_over_base
    (eqv (hom Q S) s (comp Q F consecutive_restriction_map S z)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Theorem composite_restriction_over_base_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_over_base
    (eqv (hom F S) z (comp F Q composite_restriction_map S s)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions consecutive_restriction_over_base_ok.
Print Assumptions composite_restriction_over_base_ok.

Definition consecutive_restriction_over_left : Tm K :=
  pair_up st cell A B p S composite Q consecutive_left s (pf consecutive_cone).

Definition composite_restriction_first_over_left : Tm K :=
  pair_up st cell A B p R u F f to_R composite_cone.

Definition composite_restriction_over_intermediate : Tm K :=
  pair_up st cell P R r S w F composite_restriction_first_leg z composite_over_R.

Theorem consecutive_restriction_over_left_ok :
  ok_tm K bare_kernel consecutive_restriction_context consecutive_restriction_over_left
    (eqv (hom Q A) consecutive_left (comp Q F consecutive_restriction_map A f)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Theorem composite_restriction_first_over_left_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_first_over_left
    (eqv (hom F A) f (comp F P composite_restriction_first_leg A a)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Theorem composite_restriction_first_leg_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_first_leg (hom F P).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem composite_restriction_first_over_right_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_first_over_right
    (eqv (hom F R) to_R (comp F P composite_restriction_first_leg R r)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions composite_restriction_first_leg_ok.
Print Assumptions composite_restriction_first_over_right_ok.

Theorem composite_restriction_over_intermediate_ok :
  ok_tm K bare_kernel consecutive_restriction_context composite_restriction_over_intermediate
    (eqv (hom F P) composite_restriction_first_leg (comp F Q composite_restriction_map P q)).
Proof.
  refine (snd (checks_sound K bare_kernel 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Print Assumptions consecutive_restriction_over_left_ok.
Print Assumptions composite_restriction_first_over_left_ok.
Print Assumptions composite_restriction_over_intermediate_ok.

Definition generic_pullback_context : Ctx K := ctx_of [star; star; ob 0 1; star; ob 3 1].
Local Definition generic_pullback := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition generic_left := p_up st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition generic_right := p_down st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition generic_cell := p_cell st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition generic_cell_type :=
  eqv (hom generic_pullback (v 1))
    (comp generic_pullback (v 0) generic_left (v 1) (v 2))
    (comp generic_pullback (v 3) generic_right (v 1) (v 4)).
Local Lemma generic_pullback_data :
  (ok_tm K bare_kernel generic_pullback_context generic_pullback star *
   ok_tm K bare_kernel generic_pullback_context generic_left (hom generic_pullback (v 0)) *
   ok_tm K bare_kernel generic_pullback_context generic_right (hom generic_pullback (v 3)) *
   ok_tm K bare_kernel generic_pullback_context generic_cell generic_cell_type)%type.
Proof.
  repeat split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity.
Qed.

Theorem pullback_generators_at D s :
  ok_sub K bare_kernel D s generic_pullback_context ->
  (ok_tm K bare_kernel D (subst_tm generic_pullback s) star *
   ok_tm K bare_kernel D (subst_tm generic_left s) (subst_ty (hom generic_pullback (v 0)) s) *
   ok_tm K bare_kernel D (subst_tm generic_right s) (subst_ty (hom generic_pullback (v 3)) s) *
   ok_tm K bare_kernel D (subst_tm generic_cell s) (subst_ty generic_cell_type s))%type.
Proof.
  intros args.
  assert (scope : ctx_in generic_pullback_context = true) by (vm_compute; reflexivity).
  destruct generic_pullback_data as [[[carrier_typed left_typed] right_typed] cell_typed].
  repeat split.
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ carrier_typed).
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ left_typed).
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ right_typed).
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ cell_typed).
Qed.

Print Assumptions pullback_generators_at.
