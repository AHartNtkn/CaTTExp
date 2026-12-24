(* The composites of tensor maps agree with tensoring the composites. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.TensorLabelProjection Core.TensorMaps Core.PlanarMultimapComparisons Core.MultimapPostcomposeUnit Core.MultimapPostcomposeBridge.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Local Abbreviation on_inputs := PlanarMultimapComparisons.on_inputs.

Local Definition unary_post A B C f g :=
  ConeLists.after mm cell 1 [A] [] [] B C f g.
Local Definition unary_context : Ctx K := ctx_of [star; star; star; ob 0 1; ob 1 2].
Local Definition unary_comparison_type :=
  eqv (hom (v 0) (v 2)) (unary_post (v 0) (v 1) (v 2) (v 3) (v 4))
    (comp (v 0) (v 1) (v 3) (v 2) (v 4)).
Local Definition unary_comparison := coh_ cell unary_context unary_comparison_type (ids 5).
Local Lemma unary_comparison_ok : ok_tm K bare_kernel unary_context unary_comparison unary_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition pair_comparison_context : Ctx K :=
  ctx_of [star; star; star; star; star; ob 0 2; ob 0 2; ob 1 3; ob 1 3;
    hom (inputs [v 2; v 3]) (v 4); eqv (ob 0 2) (v 5) (v 6); eqv (ob 1 3) (v 7) (v 8)].
Local Definition pair_comparison_type :=
  eqv (hom (inputs [v 0; v 1]) (v 4))
    (on_inputs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 9))
    (on_inputs (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 8) (v 9)).
Local Definition pair_comparison := coh_ cell pair_comparison_context pair_comparison_type (ids 12).
Local Lemma pair_comparison_ok : ok_tm K bare_kernel pair_comparison_context pair_comparison pair_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition tensor_composition_context : Ctx K :=
  ctx_of [star; star; star; star; star; star; ob 0 2; ob 1 3; ob 2 4; ob 3 5].
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation Ap := (v 2).
Local Abbreviation Bp := (v 3).
Local Abbreviation Aq := (v 4).
Local Abbreviation Bq := (v 5).
Local Abbreviation f := (v 6).
Local Abbreviation g := (v 7).
Local Abbreviation f' := (v 8).
Local Abbreviation g' := (v 9).
Local Definition T := binary_tensor A B.
Local Definition P := binary_tensor Ap Bp.
Local Definition Q := binary_tensor Aq Bq.
Local Definition eta := mp (inputs [A; B]) T (tensor_generator A B).
Local Definition etap := tensor_generator Ap Bp.
Local Definition etaq := tensor_generator Aq Bq.
Local Definition args1 := subs [A; B; Ap; Bp; f; g].
Local Definition args2 := subs [Ap; Bp; Aq; Bq; f'; g'].
Local Definition comp_f := comp A Ap f Aq f'.
Local Definition comp_g := comp B Bp g Bq g'.
Local Definition args12 := subs [A; B; Aq; Bq; comp_f; comp_g].
Local Definition h := mp T P (subst_tm tensor_map args1).
Local Definition k := mp P Q (subst_tm tensor_map args2).
Local Definition L := inputs [A; B].
Local Definition Lp := inputs [Ap; Bp].
Local Definition gen1 := subst_tm tensor_map_generator args1.
Local Definition gen2 := subst_tm tensor_map_generator args2.
Local Definition gen12 := subst_tm tensor_map_generator args12.

Local Definition first_step :=
  turn cell (assoc cell eta h k).
Local Definition second_step :=
  post_ cell (eqn L P (tm (cmp eta h)) gen1 (subst_tm tensor_map_triangle args1)) k.
Local Definition third_step :=
  eqn L Q (comp L P gen1 Q (tm k)) (multimap_post A B P Q gen1 (tm k))
    (subst_tm tensor_multimap_postcompose_bridge (subs [A; B; P; gen1; Q; tm k])).
Local Definition fourth_step :=
  eqn L Q (rhs third_step)
    (on_inputs A B Ap Bp Q f g (multimap_post Ap Bp P Q etap (tm k)))
    (subst_tm multimap_postcompose_inputs (subs [A; B; Ap; Bp; P; Q; f; g; etap; tm k])).
Local Definition middle_path :=
  let explicit := multimap_post Ap Bp P Q etap (tm k) in
  let raw := comp Lp P etap Q (tm k) in
  thn cell (turn cell (eqn Lp Q raw explicit
      (subst_tm tensor_multimap_postcompose_bridge (subs [Ap; Bp; P; etap; Q; tm k]))))
    (eqn Lp Q raw gen2 (subst_tm tensor_map_triangle args2)).
Local Definition fifth_step :=
  eqn L Q (rhs fourth_step) (on_inputs A B Ap Bp Q f g gen2)
    (subst_tm multimap_input_comparison (subs [A; B; Ap; Bp; Q; f; g; lhs middle_path; gen2; pf middle_path])).
Local Definition sixth_step :=
  eqn L Q (rhs fifth_step)
    (on_inputs A B Aq Bq Q (unary_post A Ap Aq f f') (unary_post B Bp Bq g g') etaq)
    (subst_tm multimap_input_composition (subs [A; B; Ap; Bp; Aq; Bq; Q; f; g; f'; g'; etaq])).
Local Definition seventh_step :=
  eqn L Q (rhs sixth_step) gen12
    (subst_tm pair_comparison (subs [A; B; Aq; Bq; Q; unary_post A Ap Aq f f'; comp_f;
      unary_post B Bp Bq g g'; comp_g; etaq;
      subst_tm unary_comparison (subs [A; Ap; Aq; f; f']); subst_tm unary_comparison (subs [B; Bp; Bq; g; g'])])).

Definition tensor_composition_generator :=
  pf (path cell first_step [second_step; third_step; fourth_step; fifth_step; sixth_step; seventh_step]).
Definition tensor_map_composition :=
  subst_tm tensor_recognition (subs [A; B; Q; gen12; tm (cmp h k); tensor_composition_generator]).

Theorem tensor_map_composition_ok :
  ok_tm K bare_kernel tensor_composition_context tensor_map_composition
    (eqv (hom T Q) (tm (cmp h k)) (subst_tm tensor_map args12)).
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_map_composition_ok.

Local Definition pure_identity A := coh_ cell (ctx_of [star]) (ob 0 0) (subs [A]).
Local Definition identity_change A :=
  coh_ cell (ctx_of [star]) (eqv (ob 0 0) (pure_identity (v 0)) (unit_ star (v 0))) (subs [A]).
Local Definition identity_inputs_context : Ctx K :=
  ctx_of [star; star; star; hom (inputs [v 0; v 1]) (v 2)].
Local Definition identity_inputs_type :=
  eqv (hom (inputs [v 0; v 1]) (v 2)) (v 3)
    (on_inputs (v 0) (v 1) (v 0) (v 1) (v 2) (pure_identity (v 0)) (pure_identity (v 1)) (v 3)).
Local Definition identity_inputs := coh_ cell identity_inputs_context identity_inputs_type (ids 4).
Local Lemma identity_inputs_ok :
  ok_tm K bare_kernel identity_inputs_context identity_inputs identity_inputs_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition tensor_identity_context : Ctx K := ctx_of [star; star].
Local Definition old_identity := unit_ star T.
Local Definition identity_args := subs [A; B; A; B; unit_ star A; unit_ star B].
Local Definition identity_gen := subst_tm tensor_map_generator identity_args.
Local Definition id1 := one_r cell eta.
Local Definition id2 :=
  eqn L T (tm eta) (on_inputs A B A B T (pure_identity A) (pure_identity B) (tm eta))
    (subst_tm identity_inputs (subs [A; B; T; tm eta])).
Local Definition id3 :=
  eqn L T (rhs id2) identity_gen
    (subst_tm pair_comparison (subs [A; B; A; B; T; pure_identity A; unit_ star A;
      pure_identity B; unit_ star B; tm eta; identity_change A; identity_change B])).
Definition tensor_map_identity :=
  subst_tm tensor_recognition (subs [A; B; T; identity_gen; old_identity;
    pf (path cell id1 [id2; id3])]).
Theorem tensor_map_identity_ok :
  ok_tm K bare_kernel tensor_identity_context tensor_map_identity
    (eqv (hom T T) old_identity (subst_tm tensor_map identity_args)).
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_map_identity_ok.
