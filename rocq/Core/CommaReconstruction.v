(* A map into a comma object agrees with the lift of any compatible
   displayed cone. The last premise records comparison of the comma arrows. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Structures Core.StructureNames
  Core.FamilyMaps.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).

Local Definition signature := ext_sig true (K := K).
Local Definition span := [A; B; p; R; u].
Local Definition E := ext_head st true A B p R u.
Local Definition a := mp W A (v 6).
Local Definition r := mp W R (v 7).
Local Definition cone := [W; tm a; tm r; v 8].
Local Definition map := mp W E (v 9).
Local Definition left := mp E A (leg signature span 6).
Local Definition right := mp E R (leg signature span 7).
Local Definition left_comparison := eqn W A (tm (cmp map left)) (tm a) (v 10).
Local Definition right_comparison := eqn W R (tm (cmp map right)) (tm r) (v 11).

Local Definition entry j :=
  match lookup signature j with Some T => T | None => star end.
Local Definition image_inputs := [E; tm left; tm right; leg signature span 8].
Local Definition op_left :=
  legc signature span cone map 6 (entry 6) A [tm map] [E] left_comparison.
Local Definition op_right :=
  legc signature span cone map 7 (entry 7) R [tm map; op_left] [E; tm left] right_comparison.
Local Definition generated := subs (span ++ image_inputs).
Local Definition op_arrow_type :=
  subst_ty
    (comp_ty st cell bare_same (@multimap Empty_set) 5 signature 8 (entry 8)
      (ids 9) generated (fun j => v (j + 4)) (fun j => v (j + 4)))
    (subs (span ++ cone ++ [tm map; op_left; op_right])).

Definition comma_reconstruction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3;
    arr (hom W B) (comp W A (tm a) B p) (comp W R (tm r) B u);
    hom W E; eq_ty left_comparison; eq_ty right_comparison; op_arrow_type].

Definition comma_reconstruction :=
  pf (is_into signature span (fun _ _ _ _ _ => v 12) map A R
    (tm a) (tm r) (v 8) left_comparison right_comparison).

Definition comma_cone_lift := at_head st s_lift false 5 5 (sig_ix signature) (subs (span ++ cone)).

Theorem comma_reconstruction_ok :
  ok_tm K bare_kernel comma_reconstruction_context comma_reconstruction
    (eqv (hom W E) (tm map) comma_cone_lift).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_reconstruction_ok.
