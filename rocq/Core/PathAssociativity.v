(* Ordinary relations between whiskering and the associator. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.PointMorphisms.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation path := (path cell).
Local Abbreviation assoc := (assoc cell).
Local Abbreviation pre := (pre_ cell).
Local Abbreviation post := (post_ cell).
Local Abbreviation turn := (turn cell).

Module LeftNaturality.
Local Definition f := mpv 0 1 4.
Local Definition g := mpv 0 1 5.
Local Definition a := eqvv 0 1 (tm f) (tm g) 6.
Local Definition h := mpv 1 2 7.
Local Definition k := mpv 2 3 8.
Local Definition D : list (Ty K) := [star; star; star; star; ob 0 1; ob 0 1; eq_ty a; ob 1 2; ob 2 3].
Local Definition top := path (post (post a h) k) [assoc g h k].
Local Definition bottom := path (assoc f h k) [post a (cmp h k)].
Definition assoc_left_naturality :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 9)).
Theorem assoc_left_naturality_ok :
  ok_tm K bare_kernel (ctx_of D) assoc_left_naturality (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End LeftNaturality.

Module RightNaturality.
Local Definition f := mpv 0 1 4.
Local Definition h := mpv 1 2 5.
Local Definition k := mpv 2 3 6.
Local Definition l := mpv 2 3 7.
Local Definition a := eqvv 2 3 (tm k) (tm l) 8.
Local Definition D : list (Ty K) := [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eq_ty a].
Local Definition top := path (pre (cmp f h) a) [assoc f h l].
Local Definition bottom := path (assoc f h k) [pre f (pre h a)].
Definition assoc_right_naturality :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 9)).
Theorem assoc_right_naturality_ok :
  ok_tm K bare_kernel (ctx_of D) assoc_right_naturality (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End RightNaturality.

Module MiddleNaturality.
Local Definition f := mpv 0 1 4.
Local Definition g := mpv 1 2 5.
Local Definition h := mpv 1 2 6.
Local Definition a := eqvv 1 2 (tm g) (tm h) 7.
Local Definition k := mpv 2 3 8.
Local Definition D : list (Ty K) := [star; star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty a; ob 2 3].
Local Definition top := path (post (pre f a) k) [assoc f h k].
Local Definition bottom := path (assoc f g k) [pre f (post a k)].
Definition assoc_middle_naturality :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 9)).
Theorem assoc_middle_naturality_ok :
  ok_tm K bare_kernel (ctx_of D) assoc_middle_naturality (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End MiddleNaturality.

Module Pentagon.
Local Definition f := mpv 0 1 5.
Local Definition g := mpv 1 2 6.
Local Definition h := mpv 2 3 7.
Local Definition k := mpv 3 4 8.
Local Definition D : list (Ty K) := [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4].
Local Definition top := path (assoc (cmp f g) h k) [assoc f g (cmp h k)].
Local Definition bottom := path (post (assoc f g h) k)
  [assoc f (cmp g h) k; pre f (assoc g h k)].
Definition assoc_pentagon :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 9)).
Theorem assoc_pentagon_ok :
  ok_tm K bare_kernel (ctx_of D) assoc_pentagon (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Pentagon.

Print Assumptions LeftNaturality.assoc_left_naturality_ok.
Print Assumptions MiddleNaturality.assoc_middle_naturality_ok.
Print Assumptions RightNaturality.assoc_right_naturality_ok.
Print Assumptions Pentagon.assoc_pentagon_ok.


Module Interchange.
Local Definition f := mpv 0 1 3.
Local Definition g := mpv 0 1 4.
Local Definition a := eqvv 0 1 (tm f) (tm g) 5.
Local Definition h := mpv 1 2 6.
Local Definition k := mpv 1 2 7.
Local Definition b := eqvv 1 2 (tm h) (tm k) 8.
Local Definition D : list (Ty K) :=
  [star; star; star; ob 0 1; ob 0 1; eq_ty a; ob 1 2; ob 1 2; eq_ty b].
Local Definition top := path (post a h) [pre g b].
Local Definition bottom := path (pre f b) [post a k].
Definition comparison :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 9)).
Theorem comparison_ok :
  ok_tm K bare_kernel (ctx_of D) comparison (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Interchange.

Module MoveAssociator.
Local Definition f := mpv 0 2 5.
Local Definition h := mpv 0 1 6.
Local Definition q := mpv 1 2 7.
Local Definition u := mpv 2 3 8.
Local Definition k := mpv 3 4 9.
Local Definition a := eqvv 0 2 (tm f) (tm (cmp h q)) 10.
Local Definition D : list (Ty K) :=
  [star; star; star; star; star; ob 0 2; ob 0 1; ob 1 2; ob 2 3; ob 3 4; eq_ty a].
Local Definition top :=
  path (post a (cmp u k)) [assoc h q (cmp u k); pre h (turn (assoc q u k))].
Local Definition bottom :=
  path (turn (assoc f u k)) [post (side (v 2) (v 3) (tm u) h a q) k; assoc h (cmp q u) k].
Definition comparison :=
  FibData.under cell D (eq_ty top) (pf top) (pf bottom) (map v (seq 0 11)).
Theorem comparison_ok :
  ok_tm K bare_kernel (ctx_of D) comparison (eqv (eq_ty top) (pf top) (pf bottom)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End MoveAssociator.

Print Assumptions Interchange.comparison_ok.
Print Assumptions MoveAssociator.comparison_ok.
