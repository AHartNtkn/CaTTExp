(* Postcompose a nullary generator and its ordinary unit recursor. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.StructureNames Core.Structures Core.Products Core.TensorFunctoriality.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.NullaryUnitRecursor.
Import ListNotations.
Module Rec := NullaryUnitRecursor.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation L := (ConeLists.lst mm []).
Local Abbreviation U := (unit_obj st mm).
Local Abbreviation E := (unit_sig mm).
Local Abbreviation A0 := (hom L (v 0)).
Local Abbreviation nat_ix := (nat_head st cell bare_same mm 0 E 1 A0).
Local Abbreviation nat_name := (st (mk_st s_nat true 0 0)).
Local Definition post_point A B p h := ConeLists.after mm cell 0 [] [] [] A B p h.
Local Definition literal_unit := post_point (v 0) (v 0) (v 1) (unit_ star (v 0)).
Local Definition pure_unit := post_point (v 0) (v 0) (v 1) (TensorFunctoriality.pure_identity (v 0)).
Local Definition pure_unit_path := coh_ cell E (eqv A0 (v 1) pure_unit) (ids 2).
Local Definition unit_change :=
  let a := v 0 in let p := v 1 in
  let operation h := post_point a a p h in
  let G := ctx_of [star; A0; ob 0 0; ob 0 0; eqv (ob 0 0) (v 2) (v 3)] in
  subst_tm (coh_ cell G (eqv A0 (operation (v 2)) (operation (v 3))) (ids 5))
    (subs [a; p; TensorFunctoriality.pure_identity a; unit_ star a; TensorFunctoriality.identity_change a]).
Local Definition planar_unit :=
  pf (thn cell (eqn L (v 0) (v 1) pure_unit pure_unit_path) (eqn L (v 0) pure_unit literal_unit unit_change)).

Definition nullary_postcomposition_context := extend (extend E star) (ob 0 2).
Local Definition old := comp L (v 0) (v 1) (v 2) (v 3).
Local Definition new := post_point (v 0) (v 2) (v 1) (v 3).
Local Definition carrier := fun _ : nat => v 3.
Local Definition moved := former nat_name nat_ix
  (prefix_args 0 E 1 (ids 2) (subs [v 2]) carrier carrier Rec.center).
Local Definition args center := prefix_args 0 E 2 (ids 2)
  (subs [v 2; moved]) carrier (fun _ => refl_ cell (hom L (v 2)) moved) center.
Local Definition raw_comparison :=
  former nat_name (usual_index st cell bare_same mm 0 E 1 A0) (args Rec.generator_unit).
Local Definition planar_index :=
  match usual_index st cell bare_same mm 0 E 1 A0 with
  | d_ctx E ls (d_ty (eqv H lhs0 _) tail) =>
      d_ctx E ls (d_ty (eqv H lhs0 (post_point (v 0) (v 2) (v 1) (v 4))) tail)
  | ix => ix
  end.
Local Definition center_to_planar :=
  let raw_unit := one_r cell (mp L (v 0) (v 1)) in
  let first := eqn L (v 0) Rec.initial (lhs raw_unit) Rec.generator_unit in
  pf (path cell first [raw_unit; eqn L (v 0) (v 1) literal_unit planar_unit]).
Local Definition planar_comparison :=
  former nat_name planar_index (args center_to_planar).
Local Lemma center_to_planar_ok :
  ok_tm K bare_kernel E center_to_planar (eqv A0 Rec.initial literal_unit).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma planar_comparison_ok : ok_tm K bare_kernel nullary_postcomposition_context planar_comparison
  (eqv (hom L (v 2)) moved new).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Definition nullary_postcomposition := back_eq cell L (v 2) old moved new raw_comparison planar_comparison.
Theorem nullary_postcomposition_ok :
  ok_tm K bare_kernel nullary_postcomposition_context nullary_postcomposition (eqv (hom L (v 2)) old new).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition f := mp U (v 0) (nullary_recursor (v 0) (v 1)).
Local Definition h := mp (v 0) (v 2) (v 3).
Local Definition gen := mp L U nullary_generator.
Local Definition gen_compare :=
  eqn L (v 0) (tm (cmp gen f)) (v 1) (nullary_recursor_generator (v 0) (v 1)).
Local Definition steps :=
  path cell (turn cell (assoc cell gen f h))
    [post_ cell gen_compare h; eqn L (v 2) old new nullary_postcomposition].
Definition nullary_recursor_postcomposition :=
  subst_tm nullary_recognition (subs [v 2; new; tm (cmp f h); pf steps]).
Theorem nullary_recursor_postcomposition_ok :
  ok_tm K bare_kernel nullary_postcomposition_context nullary_recursor_postcomposition
    (eqv (hom U (v 2)) (tm (cmp f h)) (nullary_recursor (v 2) new)).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions nullary_postcomposition_ok.
Print Assumptions nullary_recursor_postcomposition_ok.
