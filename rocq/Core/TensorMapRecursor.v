(* Restrict a tensor recursor along maps of both factors. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.TensorLabelProjection Core.TensorMaps Core.PlanarMultimapComparisons
  Core.MultimapPostcomposeUnit Core.MultimapPostcomposeBridge.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation inputs := (ConeLists.lst (@multimap Empty_set)).
Local Abbreviation on_inputs := PlanarMultimapComparisons.on_inputs.
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition A' := v 2.
Local Definition B' := v 3.
Local Definition Z := v 4.
Local Definition f := v 5.
Local Definition g := v 6.
Local Definition m := v 7.
Local Definition T := binary_tensor A B.
Local Definition T' := binary_tensor A' B'.
Local Definition L := inputs [A; B].
Local Definition L' := inputs [A'; B'].
Local Definition eta := mp L T (tensor_generator A B).
Local Definition eta' := mp L' T' (tensor_generator A' B').
Local Definition args := subs [A; B; A'; B'; f; g].
Local Definition h := mp T T' (subst_tm tensor_map args).
Local Definition r := mp T' Z (tensor_rec A' B' Z m).
Local Definition gen := subst_tm tensor_map_generator args.
Local Definition initiated := turn cell (assoc cell eta h r).
Local Definition mapped := post_ cell
  (eqn L T' (tm (cmp eta h)) gen (subst_tm tensor_map_triangle args)) r.
Local Definition postcomposed := eqn L Z (rhs mapped) (multimap_post A B T' Z gen (tm r))
  (subst_tm tensor_multimap_postcompose_bridge (subs [A; B; T'; gen; Z; tm r])).
Local Definition distributed :=
  eqn L Z (rhs postcomposed) (on_inputs A B A' B' Z f g (multimap_post A' B' T' Z (tm eta') (tm r)))
    (subst_tm multimap_postcompose_inputs (subs [A; B; A'; B'; T'; Z; f; g; tm eta'; tm r])).
Local Definition raw_beta := eqn L' Z (tm (cmp eta' r)) m (tensor_rec_cell A' B' Z m).
Local Definition to_planar := eqn L' Z (lhs raw_beta) (multimap_post A' B' T' Z (tm eta') (tm r))
  (subst_tm tensor_multimap_postcompose_bridge (subs [A'; B'; T'; tm eta'; Z; tm r])).
Local Definition beta := thn cell (turn cell to_planar) raw_beta.
Local Definition operator := on_inputs A B A' B' Z f g m.
Local Definition finish := eqn L Z (rhs distributed) operator
  (subst_tm multimap_input_comparison (subs [A; B; A'; B'; Z; f; g; lhs beta; rhs beta; pf beta])).
Local Definition at_generator := path cell initiated [mapped; postcomposed; distributed; finish].
Definition tensor_recursor_restriction := subst_tm tensor_recognition
  (subs [A; B; Z; operator; tm (cmp h r); pf at_generator]).
Definition tensor_recursor_restriction_type := eqv (hom T Z) (tm (cmp h r)) (tensor_rec A B Z operator).
Definition tensor_recursor_restriction_context :=
  ctx_of [star; star; star; star; star; ob 0 2; ob 1 3; hom L' Z].
Theorem tensor_recursor_restriction_ok :
  ok_tm K bare_kernel tensor_recursor_restriction_context tensor_recursor_restriction tensor_recursor_restriction_type.
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_recursor_restriction_ok.

Definition tensor_recursor_comparison_context :=
  let H := hom (inputs [v 0; v 1]) (v 2) in
  ctx_of [star; star; star; H; H; eqv H (v 3) (v 4)].
Local Definition rec_at i := mp (binary_tensor (v 0) (v 1)) (v 2) (tensor_rec (v 0) (v 1) (v 2) (v i)).
Local Definition rec_source := inputs [v 0; v 1].
Local Definition rec_domain := binary_tensor (v 0) (v 1).
Local Definition rec_beta := eqn rec_source (v 2)
  (comp rec_source rec_domain (tensor_generator (v 0) (v 1)) (v 2) (tm (rec_at 3))) (v 3)
  (tensor_rec_cell (v 0) (v 1) (v 2) (v 3)).
Definition tensor_recursor_comparison := subst_tm tensor_recognition
  (subs [v 0; v 1; v 2; v 4; tm (rec_at 3);
    pf (thn cell rec_beta (eqn rec_source (v 2) (v 3) (v 4) (v 5)))]).
Theorem tensor_recursor_comparison_ok :
  ok_tm K bare_kernel tensor_recursor_comparison_context tensor_recursor_comparison
    (eqv (hom rec_domain (v 2)) (tm (rec_at 3)) (tm (rec_at 4))).
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions tensor_recursor_comparison_ok.
