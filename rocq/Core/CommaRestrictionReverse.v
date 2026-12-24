(* Over a groupoid base, the comma before restriction also maps to the
   comma of the pulled-back family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Structures Core.StructureNames
  Core.GroupoidFibrations Core.CarrierData Core.Equations.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation W := (v 3).
Local Abbreviation R := (v 4).
Local Abbreviation u := (v 5).
Local Abbreviation x := (v 6).

Definition reverse_comma_restriction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; star; ob 4 1; ob 3 4; datum_c st B; datum_r st cell B 7].
Local Definition index := sig_ix (ext_sig true (K := K)).
Local Definition F := pull st A B f R u.
Local Definition F_R := p_down st A B f R u.
Local Definition x_B := cmp (mp W R x) (mp R B u).
Local Definition U := ext_head st true F R F_R W x.
Local Definition V := ext_head st true A B f W (tm x_B).
Local Definition old_entry j :=
  at_head st s_gen false 5 j index (subs [A; B; f; W; tm x_B]).
Local Definition left := mp V A (old_entry 6).
Local Definition right := mp V W (old_entry 7).
Local Definition right_R := cmp right (mp W R x).
Local Definition old_triangle :=
  let from_base := tm (cmp left (mp A B f)) in
  let to_base := tm (cmp right x_B) in
  let args := subs [B; v 7; v 8; V; from_base; to_base; old_entry 8] in
  eqn V B from_base to_base (subst_tm phi_bar args).
Local Definition new_triangle :=
  thn cell old_triangle (turn cell (assoc cell right (mp W R x) (mp R B u))).
Local Definition lifted_left :=
  pair_ st A B f R u V (tm left) (tm right_R) (pf new_triangle).
Local Definition new_source := comp V F lifted_left R F_R.
Local Definition new_path :=
  turn cell (eqn V R (tm right_R) new_source
    (pair_down st cell A B f R u V (tm left) (tm right_R) (pf new_triangle))).
Local Definition reverse_arguments :=
  subs [F; R; F_R; W; x; V; lifted_left; tm right;
    arrow_of cell (hom V R) new_source (tm right_R) (pf new_path)].

Definition reverse_comma_restriction :=
  at_head st s_lift false 5 5 index reverse_arguments.
Definition reverse_comma_restriction_label :=
  usual_lift_cell_at st cell bare_same (@multimap Empty_set) false 5 7 index reverse_arguments.
Local Definition restricted_label :=
  at_head st s_gen false 5 7 index (subs [F; R; F_R; W; x]).

Theorem reverse_comma_restriction_ok :
  ok_tm K bare_kernel reverse_comma_restriction_context reverse_comma_restriction (hom V U).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem reverse_comma_restriction_label_ok :
  ok_tm K bare_kernel reverse_comma_restriction_context reverse_comma_restriction_label
    (eqv (hom V W) (tm right) (comp V U reverse_comma_restriction W restricted_label)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions reverse_comma_restriction_ok.
Print Assumptions reverse_comma_restriction_label_ok.
