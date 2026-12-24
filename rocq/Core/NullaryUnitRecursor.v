(* The ordinary tensor unit recursor, with recognition at the nullary
   generator and comparison for postcomposition. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.StructureNames Core.Structures Core.Products Core.TensorFunctoriality.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation L := (ConeLists.lst mm []).
Local Abbreviation U := (unit_obj st mm).
Local Abbreviation E := (unit_sig mm).
Local Abbreviation ix := (sig_ix E).

Definition nullary_generator := at_head st s_gen true 0 1 ix sub_empty.
Definition nullary_recursor A p := at_head st s_lift true 0 0 ix (subs [A; p]).
Definition nullary_recursor_generator A p :=
  usual_lift_cell_at st cell bare_same mm true 0 1 ix (subs [A; p]).
Local Definition gen := mp L U nullary_generator.
Local Definition value := mp L (v 0) (v 1).
Local Definition f := mp U (v 0) (v 2).
Local Definition evaluation := eqn L (v 0) (tm (cmp gen f)) (v 1) (v 3).
Definition nullary_recognition_context := extend (extend E (hom U (v 0))) (eq_ty evaluation).

Local Abbreviation src := (gen_sub st true 0 ix E).
Local Abbreviation tgt := (ids (K := K) 2).
Local Abbreviation A0 := (hom L (v 0)).
Local Abbreviation nat_ix := (nat_head st cell bare_same mm 0 E 1 A0).
Local Abbreviation nat_name := (st (mk_st s_nat true 0 0)).
Local Abbreviation beta_name := (st (mk_st s_nat_beta true 0 0)).
Local Abbreviation one := (fun k => unit_ star (v k)).
Local Abbreviation ones := (one_at st cell bare_same mm).
Local Abbreviation carrier := (fun _ : nat => v 2).

Local Definition center := whisk st cell bare_same mm 0 E tgt tgt one (ones 0 E) A0 (v 1).
Local Definition initial := former nat_name nat_ix
  (sub_extend (one_sub st cell bare_same mm 0 E 1) center).
Local Definition center_beta := former beta_name nat_ix (sub_extend (ids 1) center).
Local Definition generator_unit :=
  let S1 := shat st bare_same mm 0 E tgt tgt one (ones 0 E) L in
  let T1 := shat st bare_same mm 0 E tgt tgt one (ones 0 E) (v 0) in
  trans_eq cell L (v 0) initial center (post L (v 0) (v 1) (v 0) T1)
    center_beta (unit_swap_at cell S1 T1 (one_cell st bare_same mm 0 E L)
      (one_cell st bare_same mm 0 E (v 0)) L (v 0) (v 1)).
Local Definition moved_generator := former nat_name nat_ix
  (prefix_args 0 E 1 src tgt carrier carrier
    (whisk st cell bare_same mm 0 E src src (fun k => unit_ star (subst_tm (v k) src))
      (fun k => subst_tm (ones 0 E k) src) A0 (subst_tm (v 1) src))).
Local Definition generator_naturality :=
  former nat_name (usual_index st cell bare_same mm 0 E 1 A0)
    (prefix_args 0 E 2 src (sub_extend (ids 1) moved_generator) carrier
      (fun _ => refl_ cell A0 moved_generator) (subst_tm generator_unit src)).
Local Definition generator_component :=
  trans_eq cell L (v 0) moved_generator (lhs evaluation) (v 1) generator_naturality (v 3).
Local Definition recursor := nullary_recursor (v 0) (v 1).
Local Definition motivation := eqv (hom U (v 0)) (v 2) recursor.
Definition nullary_recognition :=
  former (st (mk_st s_unit true 0 0)) (d_ctx E [] (d_ty motivation d_nil))
    (subs [v 0; v 1; v 2; generator_component; refl_ cell (hom U (v 0)) recursor]).
Theorem nullary_recognition_ok :
  ok_tm K bare_kernel nullary_recognition_context nullary_recognition motivation.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem nullary_recursor_generator_ok :
  (ok_tm K bare_kernel E recursor (hom U (v 0)) *
   ok_tm K bare_kernel E (nullary_recursor_generator (v 0) (v 1))
     (eqv (hom L (v 0)) (comp L U nullary_generator (v 0) recursor) (v 1)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions nullary_recognition_ok.
Print Assumptions nullary_recursor_generator_ok.
