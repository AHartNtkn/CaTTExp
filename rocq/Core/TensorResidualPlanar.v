(* Planar comparisons for the unary substitution used by tensor deletion. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.MultimapPostcomposeUnit Core.TensorFunctoriality.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).
Definition sides (keep_first : bool) (A W : Tm K) := if keep_first then [A; W] else [W; A].
Definition over keep_first A W B := hom (inputs (sides keep_first A W)) B.
Definition on_ignored (keep_first : bool) A X Y B f e :=
  ConeLists.after mm cell 1 [X] (if keep_first then [A] else [])
    (if keep_first then [] else [A]) Y B f e.
Definition on_retained (keep_first : bool) X Y W B f e :=
  ConeLists.after mm cell 1 [X] (if keep_first then [] else [W])
    (if keep_first then [W] else []) Y B f e.
Definition post (keep_first : bool) A W B C e f :=
  if keep_first then multimap_post A W B C e f else multimap_post W A B C e f.

Module Post.
Definition context keep_first :=
  ctx_of [star; star; star; star; star; ob 1 2; over keep_first (v 0) (v 2) (v 3); ob 3 4].
Definition type keep_first :=
  let p := on_ignored keep_first (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) in
  eqv (over keep_first (v 0) (v 1) (v 4)) (post keep_first (v 0) (v 1) (v 3) (v 4) p (v 7))
    (on_ignored keep_first (v 0) (v 1) (v 2) (v 4) (v 5) (post keep_first (v 0) (v 2) (v 3) (v 4) (v 6) (v 7))).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 8).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
End Post.

Module OperationPath.
Definition context keep_first :=
  let H := over keep_first (v 0) (v 2) (v 3) in
  ctx_of [star; star; star; star; ob 1 2; H; H; eqv H (v 5) (v 6)].
Definition type keep_first :=
  let p e := on_ignored keep_first (v 0) (v 1) (v 2) (v 3) (v 4) e in
  eqv (over keep_first (v 0) (v 1) (v 3)) (p (v 5)) (p (v 6)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 8).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
End OperationPath.

Module IgnoredPath.
Definition context keep_first :=
  ctx_of [star; star; star; star; ob 1 2; ob 1 2; over keep_first (v 0) (v 2) (v 3);
    eqv (ob 1 2) (v 4) (v 5)].
Definition type keep_first :=
  let op f := on_ignored keep_first (v 0) (v 1) (v 2) (v 3) f (v 6) in
  eqv (over keep_first (v 0) (v 1) (v 3)) (op (v 4)) (op (v 5)).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 8).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
End IgnoredPath.

Module Compose.
Definition context keep_first :=
  ctx_of [star; star; star; star; star; ob 1 2; ob 2 3; over keep_first (v 0) (v 3) (v 4)].
Local Definition after keep_first u :=
  on_ignored keep_first (v 0) (v 1) (v 3) (v 4) u (v 7).
Local Definition before keep_first :=
  on_ignored keep_first (v 0) (v 1) (v 2) (v 4) (v 5)
    (on_ignored keep_first (v 0) (v 2) (v 3) (v 4) (v 6) (v 7)).
Local Definition H keep_first := over keep_first (v 0) (v 1) (v 4).
Local Definition p := TensorFunctoriality.unary_post (v 1) (v 2) (v 3) (v 5) (v 6).
Local Definition q := comp (v 1) (v 2) (v 5) (v 3) (v 6).
Local Definition planar_comparison keep_first :=
  coh_ cell (context keep_first) (eqv (H keep_first) (before keep_first) (after keep_first p)) (ids 8).
Local Definition unary_comparison := subst_tm TensorFunctoriality.unary_comparison
  (subs [v 1; v 2; v 3; v 5; v 6]).
Local Definition adjusted keep_first := subst_tm (IgnoredPath.proof keep_first)
  (subs [v 0; v 1; v 3; v 4; p; q; v 7; unary_comparison]).
Definition type keep_first := eqv (H keep_first) (before keep_first) (after keep_first q).
Definition proof keep_first :=
  let source := inputs (sides keep_first (v 0) (v 1)) in
  pf (thn cell (eqn source (v 4) (before keep_first) (after keep_first p) (planar_comparison keep_first))
    (eqn source (v 4) (after keep_first p) (after keep_first q) (adjusted keep_first))).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Compose.

Module Swap.
Definition context keep_first :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 2 3; over keep_first (v 1) (v 3) (v 4)].
Definition type keep_first :=
  let in_retained := on_retained keep_first (v 0) (v 1) (v 3) (v 4) (v 5) (v 7) in
  let in_ignored := on_ignored keep_first (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) in
  eqv (over keep_first (v 0) (v 2) (v 4))
    (on_ignored keep_first (v 0) (v 2) (v 3) (v 4) (v 6) in_retained)
    (on_retained keep_first (v 0) (v 1) (v 2) (v 4) (v 5) in_ignored).
Definition proof keep_first := coh_ cell (context keep_first) (type keep_first) (ids 8).
Theorem proof_ok keep_first :
  ok_tm K bare_kernel (context keep_first) (proof keep_first) (type keep_first).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
End Swap.
Print Assumptions Post.proof_ok.
Print Assumptions OperationPath.proof_ok.
Print Assumptions IgnoredPath.proof_ok.
Print Assumptions Compose.proof_ok.
Print Assumptions Swap.proof_ok.
