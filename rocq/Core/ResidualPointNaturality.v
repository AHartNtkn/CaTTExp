(* The points of the two endomorphism residuals given by identity
   agree in the mixed residual after post- and precomposition. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.MultimapPostcomposeUnit Core.TensorFunctoriality.
From CaTTExp Require Core.ConeLists.
From CaTTExp Require Import Core.BinaryResidualMaps Core.BinaryResidualPoints.
Import ListNotations.
Module Point := BinaryResidualPoints.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Local Definition unit := inputs [].
Local Definition apply_point (keep_first : bool) A U T p e :=
  ConeLists.after mm cell 0 [] (if keep_first then [A] else []) (if keep_first then [] else [A]) U T p e.
Local Definition use_map (keep_first : bool) A U V T h e :=
  ConeLists.after mm cell 1 [U] (if keep_first then [A] else []) (if keep_first then [] else [A]) V T h e.
Local Definition post_point U V p h := ConeLists.after mm cell 0 [] [] [] U V p h.
Local Definition post_map A B C f g := ConeLists.after mm cell 1 [A] [] [] B C f g.

Module Associate.
Local Definition A := v 0.
Local Definition U := v 1.
Local Definition V := v 2.
Local Definition T := v 3.
Local Definition p := v 4.
Local Definition h := v 5.
Local Definition e := v 6.
Definition context keep_first :=
  ctx_of [star; star; star; star; hom unit U; ob 1 2; hom (inputs (BinaryResidualMaps.sides keep_first A V)) T].
Definition type keep_first :=
  eqv (hom A T) (apply_point keep_first A V T (post_point U V p h) e)
    (apply_point keep_first A U T p (use_map keep_first A U V T h e)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 7).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Associate.

Module Replace.
Local Definition A := v 0.
Local Definition U := v 1.
Local Definition T := v 2.
Local Definition p := v 3.
Local Definition H keep_first := hom (inputs (BinaryResidualMaps.sides keep_first A U)) T.
Definition context keep_first :=
  ctx_of [star; star; star; hom unit U; H keep_first; H keep_first; eqv (H keep_first) (v 4) (v 5)].
Definition type keep_first :=
  eqv (hom A T) (apply_point keep_first A U T p (v 4)) (apply_point keep_first A U T p (v 5)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 7).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Replace.

Module Output.
Local Definition A := v 0.
Local Definition U := v 1.
Local Definition B := v 2.
Local Definition C := v 3.
Local Definition p := v 4.
Local Definition e := v 5.
Local Definition f := v 6.
Local Definition post (keep_first : bool) :=
  if keep_first then multimap_post A U B C e f else multimap_post U A B C e f.
Definition context keep_first :=
  ctx_of [star; star; star; star; hom unit U; hom (inputs (BinaryResidualMaps.sides keep_first A U)) B; ob 2 3].
Definition type keep_first :=
  eqv (hom A C) (apply_point keep_first A U C p (post keep_first))
    (post_map A B C (apply_point keep_first A U B p e) f).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 7).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Output.

Module Input.
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition U := v 2.
Local Definition T := v 3.
Local Definition p := v 4.
Local Definition e := v 5.
Local Definition f := v 6.
Local Definition substituted (keep_first : bool) :=
  ConeLists.after mm cell 1 [A] (if keep_first then [] else [U])
    (if keep_first then [U] else []) B T f e.
Definition context keep_first :=
  ctx_of [star; star; star; star; hom unit U; hom (inputs (BinaryResidualMaps.sides keep_first B U)) T; ob 0 1].
Definition type keep_first :=
  eqv (hom A T) (apply_point keep_first A U T p (substituted keep_first))
    (post_map A B T f (apply_point keep_first B U T p e)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 7).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Input.

Definition residual_point_naturality_context : Ctx K := ctx_of [star; star; ob 0 1].
Section Both.
Variable keep_first : bool.
Variable postcompose : bool.
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition f := v 2.
Local Definition active := if postcompose then A else B.
Local Definition former_args := subs [active; active; unit_ star active].
Local Definition p := subst_tm (binary_residual_point keep_first) former_args.
Local Definition p_value := subst_tm (binary_residual_point_value keep_first) former_args.
Local Definition U := binary_residual keep_first active active.
Local Definition V := binary_residual keep_first A B.
Local Definition e := binary_residual_evaluation keep_first A B.
Local Definition old := binary_residual_evaluation keep_first active active.
Local Definition map_args := if postcompose then subs [A; A; B; f] else subs [A; B; B; f].
Local Definition h := subst_tm
  (if postcompose then binary_residual_postcompose keep_first else binary_residual_precompose keep_first) map_args.
Local Definition h_over := subst_tm
  (if postcompose then binary_residual_postcompose_beta keep_first else binary_residual_precompose_beta keep_first)
    map_args.
Local Definition lifted := post_point U V p h.
Local Definition arranged :=
  if postcompose then
    if keep_first then multimap_post A U A B old f else multimap_post U A A B old f
  else ConeLists.after mm cell 1 [A] (if keep_first then [] else [U])
    (if keep_first then [U] else []) B B f old.
Local Definition first := eqn A B (apply_point keep_first A V B lifted e)
  (apply_point keep_first A U B p (use_map keep_first A U V B h e))
  (subst_tm (Associate.proof keep_first) (subs [A; U; V; B; p; h; e])).
Local Definition second := eqn A B (rhs first) (apply_point keep_first A U B p arranged)
  (subst_tm (Replace.proof keep_first)
    (subs [A; U; B; p; use_map keep_first A U V B h e; arranged; h_over])).
Local Definition old_at := apply_point keep_first active U active p old.
Local Definition planar := if postcompose then post_map A A B old_at f else post_map A B B f old_at.
Local Definition third := eqn A B (rhs second) planar
  (subst_tm (if postcompose then Output.proof keep_first else Input.proof keep_first)
    (if postcompose then subs [A; U; A; B; p; old; f] else subs [A; B; U; B; p; old; f])).
Local Definition insert_identity :=
  let x := if postcompose then ob (K := K) 0 1 else ob (K := K) 1 2 in
  let y := if postcompose then ob (K := K) 1 2 else ob (K := K) 0 1 in
  let G := ctx_of [star; star; star; y; x; x; eqv x (v 4) (v 5)] in
  let operation i := if postcompose then post_map (v 0) (v 1) (v 2) (v i) (v 3)
    else post_map (v 0) (v 1) (v 2) (v 3) (v i) in
  subst_tm (coh_ cell G (eqv (ob 0 2) (operation 4) (operation 5)) (ids 7))
    (subs [A; active; B; f; old_at; unit_ star active; p_value]).
Local Definition input_map := if postcompose then id_ A else mp A B f.
Local Definition output_map := if postcompose then mp A B f else id_ B.
Local Definition fourth := eqn A B planar
  (post_map A (cod_ input_map) B (tm input_map) (tm output_map)) insert_identity.
Local Definition fifth := eqn A B (rhs fourth) (tm (cmp input_map output_map))
  (subst_tm TensorFunctoriality.unary_comparison
    (subs [A; cod_ input_map; B; tm input_map; tm output_map])).
Local Definition sixth := if postcompose then one_l cell (mp A B f) else one_r cell (mp A B f).
Local Definition point_comparison := path cell first [second; third; fourth; fifth; sixth].
Definition residual_point_naturality := subst_tm (binary_residual_recognition keep_first)
  (subs [A; B; f; lifted; pf point_comparison]).
Definition residual_point_naturality_type :=
  eqv (hom unit V) lifted (subst_tm (binary_residual_point keep_first) (subs [A; B; f])).
End Both.

Local Lemma second_ok keep_first postcompose :
  let e := second keep_first postcompose in
  ok_tm K bare_kernel residual_point_naturality_context (pf e) (eq_ty e).
Proof. destruct keep_first, postcompose; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Lemma fourth_ok keep_first postcompose :
  let e := fourth keep_first postcompose in
  ok_tm K bare_kernel residual_point_naturality_context (pf e) (eq_ty e).
Proof. destruct keep_first, postcompose; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Local Lemma sixth_ok postcompose :
  let e := sixth postcompose in
  ok_tm K bare_kernel residual_point_naturality_context (pf e) (eq_ty e).
Proof. destruct postcompose; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
Theorem residual_point_naturality_ok keep_first postcompose :
  ok_tm K bare_kernel residual_point_naturality_context (residual_point_naturality keep_first postcompose)
    (residual_point_naturality_type keep_first postcompose).
Proof.
  destruct keep_first, postcompose; refine (snd (checks_sound K bare_kernel 75 _ _ _ _));
    vm_compute; reflexivity.
Qed.
Print Assumptions residual_point_naturality_ok.
