(* The map of binary tensors induced by maps of their inputs. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.StructureNames Core.Structures.
From CaTTExp Require Import Core.Equations.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.TensorLabelProjection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Local Abbreviation tensor_signature := TensorLabelProjection.tensor_signature.
Local Abbreviation ix := (sig_ix tensor_signature).

Definition tensor_generator A B := at_head st s_gen true 2 3 ix (subs [A; B]).
Definition tensor_rec A B X m := at_head st s_lift true 2 2 ix (subs [A; B; X; m]).
Definition tensor_rec_cell A B X m :=
  usual_lift_cell_at st cell bare_same mm true 2 3 ix (subs [A; B; X; m]).

Local Definition tensor_rec_context : Ctx K :=
  ctx_of [star; star; star; hom (inputs [v 0; v 1]) (v 2)].
Local Definition T := binary_tensor (v 0) (v 1).

Theorem tensor_rec_ok :
  (ok_tm K bare_kernel tensor_rec_context (tensor_rec (v 0) (v 1) (v 2) (v 3)) (hom T (v 2)) *
   ok_tm K bare_kernel tensor_rec_context (tensor_rec_cell (v 0) (v 1) (v 2) (v 3))
     (let L := inputs [v 0; v 1] in
      eqv (hom L (v 2))
        (comp L T (tensor_generator (v 0) (v 1)) (v 2) (tensor_rec (v 0) (v 1) (v 2) (v 3))) (v 3)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition tensor_map_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3].
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation Ap := (v 2).
Local Abbreviation Bp := (v 3).
Local Abbreviation f := (v 4).
Local Abbreviation g := (v 5).
Local Definition Tp := binary_tensor Ap Bp.
Local Definition after_left :=
  ConeLists.after mm cell 1 [A] [] [Bp] Ap Tp f (tensor_generator Ap Bp).
Definition tensor_map_generator :=
  ConeLists.after mm cell 1 [B] [A] [] Bp Tp g after_left.

Definition tensor_map := tensor_rec A B Tp tensor_map_generator.
Definition tensor_map_triangle := tensor_rec_cell A B Tp tensor_map_generator.

Theorem tensor_map_ok :
  (ok_tm K bare_kernel tensor_map_context tensor_map (hom (binary_tensor A B) Tp) *
   ok_tm K bare_kernel tensor_map_context tensor_map_triangle
      (let L := inputs [A; B] in
        eqv (hom L Tp) (comp L (binary_tensor A B) (tensor_generator A B) Tp tensor_map)
          tensor_map_generator))%type.
Proof.
  assert (args : ok_sub K bare_kernel tensor_map_context
    (subs [A; B; Tp; tensor_map_generator]) tensor_rec_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  destruct tensor_rec_ok as [map triangle].
  split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ map).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ triangle).
Qed.

Print Assumptions tensor_rec_ok.
Print Assumptions tensor_map_ok.

(* The unit reconstructs a map from any path giving its value on the
   generator. The raw component is the supplied path preceded by the
   same naturality comparison used by usual_lift_cell. *)
Definition tensor_recognition_context :=
  let eta := tensor_generator (v 0) (v 1) in
  extend (extend tensor_rec_context (hom T (v 2)))
    (eqv (hom (inputs [v 0; v 1]) (v 2))
      (comp (inputs [v 0; v 1]) T eta (v 2) (v 4)) (v 3)).
Local Abbreviation src := (gen_sub st true 2 ix tensor_signature).
Local Abbreviation tgt := (ids (K := K) 4).
Local Abbreviation prefix := (Brep.take 4 tensor_signature).
Local Abbreviation E := tensor_signature.
Local Abbreviation Sr := (inputs [v 0; v 1]).
Local Abbreviation A0 := (hom Sr (v 2)).
Local Abbreviation one_at := (one_at st cell bare_same mm).
Local Abbreviation one_cell := (one_cell st bare_same mm).
Local Abbreviation whisk := (whisk st cell bare_same mm).
Local Abbreviation shat := (shat st bare_same mm).
Local Abbreviation pref := prefix_args.
Local Abbreviation at_id := (fun k => unit_ star (v k)).
Local Abbreviation at_h := (fun k => v (k + 2)).
Local Abbreviation nat_ix := (nat_head st cell bare_same mm 2 E 3 A0).
Local Abbreviation nat_name := (st (mk_st s_nat true 2 0)).
Local Abbreviation beta_name := (st (mk_st s_nat_beta true 2 0)).

Local Definition center := whisk 2 prefix tgt tgt at_id (one_at 2 prefix) A0 (v 3).
Local Definition initial := former nat_name nat_ix
  (sub_extend (one_sub st cell bare_same mm 2 E 3) center).
Local Definition center_beta := former beta_name nat_ix (sub_extend (ids 3) center).
Local Definition generator_unit :=
  let S1 := shat 2 prefix tgt tgt at_id (one_at 2 prefix) Sr in
  let T1 := shat 2 prefix tgt tgt at_id (one_at 2 prefix) (v 2) in
  trans_eq cell Sr (v 2) initial center (post Sr (v 2) (v 3) (v 2) T1)
    center_beta (unit_swap_at cell S1 T1 (one_cell 2 prefix Sr) (one_cell 2 prefix (v 2)) Sr (v 2) (v 3)).
Local Definition moved_generator := former nat_name nat_ix
  (pref 2 E 3 src tgt at_h at_h
    (whisk 2 E src src (fun k => unit_ star (subst_tm (v k) src))
      (fun k => subst_tm (one_at 2 E k) src) A0 (subst_tm (v 3) src))).
Local Definition generator_naturality :=
  former nat_name (usual_index st cell bare_same mm 2 E 3 A0)
    (pref 2 prefix 4 src (sub_extend (ids 3) moved_generator) at_h
      (fun _ => refl_ cell A0 moved_generator) (subst_tm generator_unit src)).
Local Definition generator_map :=
  comp Sr T (tensor_generator (v 0) (v 1)) (v 2) (v 4).
Local Definition generator_component :=
  trans_eq cell Sr (v 2) moved_generator generator_map (v 3)
    generator_naturality (v 5).

Local Definition recognition_type :=
  eqv (hom T (v 2)) (v 4) (tensor_rec (v 0) (v 1) (v 2) (v 3)).
Definition tensor_recognition :=
  former (st (mk_st s_unit true 2 0)) (d_ctx E [] (d_ty recognition_type d_nil))
    (subs [v 0; v 1; v 2; v 3; v 4; generator_component;
      refl_ cell (hom T (v 2)) (tensor_rec (v 0) (v 1) (v 2) (v 3))]).

Theorem tensor_recognition_ok :
  ok_tm K bare_kernel tensor_recognition_context tensor_recognition recognition_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_recognition_ok.

Definition tensor_postcompose_context := extend (extend tensor_rec_context star) (ob 2 4).
Local Definition m := mp Sr (v 2) (v 3).
Local Definition h := mp (v 2) (v 4) (v 5).
Local Definition eta := mp Sr T (tensor_generator (v 0) (v 1)).
Local Definition recursor := mp T (v 2) (tensor_rec (v 0) (v 1) (v 2) (v 3)).
Local Definition recursor_beta :=
  eqn Sr (v 2) (tm (cmp eta recursor)) (tm m) (tensor_rec_cell (v 0) (v 1) (v 2) (v 3)).
Local Definition postcompose_arguments :=
  subs [v 0; v 1; v 4; tm (cmp m h); tm (cmp recursor h);
    pf (thn cell (turn cell (assoc cell eta recursor h)) (post_ cell recursor_beta h))].
Definition tensor_rec_postcompose := subst_tm tensor_recognition postcompose_arguments.

Theorem tensor_rec_postcompose_ok :
  ok_tm K bare_kernel tensor_postcompose_context tensor_rec_postcompose
    (eqv (hom T (v 4)) (tm (cmp recursor h)) (tensor_rec (v 0) (v 1) (v 4) (tm (cmp m h)))).
Proof.
  assert (args : ok_sub K bare_kernel tensor_postcompose_context postcompose_arguments tensor_recognition_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ tensor_recognition_ok).
Qed.
Print Assumptions tensor_rec_postcompose_ok.
