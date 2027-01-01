(* Composing comparisons of a map together with a dependent comparison. *)
From CaTTExp.Facts Require Import PullbackPairProjection.
From CaTTExp.Kernel Require Import Notions.
Local Abbreviation v := var.


Local Definition composed_path_motive A x :=
  eqT (wk_ty 2 A) (wk 2 x) (var 1).

Definition composed_path A x y z p q :=
  con (path_from A y) (composed_path_motive A x) p [q; z].

Definition composed_path_beta A x y p :=
  conb (path_from A y) (composed_path_motive A x) p.

Local Definition moved_composed_point A B x y s p :=
  let n := moved A B x s y p in
  let y0 := reflT A y in
  let path := composed_path A x y y p y0 in
  let L := moved A B x s y path in
  let R := moved A B y n y y0 in
  let T := B[^ [y]] in
  let left_at_point := projected_congruence (eqT A x y) T path
    (moved (wk_ty 1 A) (ren_ty (wk_in 1 1) B) (wk 1 x) (wk 1 s) (wk 1 y) (var 0))
    p (composed_path_beta A x y p) in
  let right_at_point := beta_moved A B y n in
  glue (view T) [L; n; R] [(0, 1, left_at_point); (2, 1, right_at_point)] 0 2.

Local Definition moved_composed_motive A B x y s p :=
  let n := moved A B x s y p in
  let A' := wk_ty 2 A in let B' := ren_ty (wk_in 1 2) B in
  let K := composed_path A' (wk 2 x) (wk 2 y) (var 1) (wk 2 p) (var 0) in
  eqT (B'[^ [var 1]])
    (moved A' B' (wk 2 x) (wk 2 s) (var 1) K)
    (moved A' B' (wk 2 y) (wk 2 n) (var 1) (var 0)).

Definition moved_composed_path A B x y z s p q :=
  con (path_from A y) (moved_composed_motive A B x y s p) (moved_composed_point A B x y s p) [q; z].

Definition compose_dependent_comparisons A B x y z s t u p q hp hq :=
  let C := B[^ [z]] in
  let n := moved A B x s y p in
  let left := moved A B x s z (composed_path A x y z p q) in
  let middle := moved A B y n z q in
  let right := moved A B y t z q in
  let at_hp := projected_congruence (B[^ [y]]) C n
    (moved (wk_ty 1 A) (ren_ty (wk_in 1 1) B) (wk 1 y) (var 0) (wk 1 z) (wk 1 q)) t hp in
  glue (view C) [left; middle; right; u]
    [(0, 1, moved_composed_path A B x y z s p q); (1, 2, at_hp); (2, 3, hq)] 0 3.

Local Definition post_eq W E X p m n k :=
  term (postc (Cel (view (eqm W E m n)) k) X p).

Definition moved_square_pasted W E X p z m n c k :=
  let l := thenm W E X m p in let r := thenm W E X n p in
  glue (H1 W X) [r; l; z] [(1, 0, post_eq W E X p m n k); (1, 2, c)] 0 2.

Local Definition reflexive_paste W X u v c :=
  glue (H1 W X) [u; u; v] [(1, 0, reflT (maps [W] X) u); (1, 2, c)] 0 2.

Local Definition reflexive_paste_beta W X u v c :=
  let v_ := var in
  gencoh [star; star; maps [v_ 0] (v_ 1); maps [v_ 0] (v_ 1); eqm (v_ 0) (v_ 1) (v_ 2) (v_ 3)]
    (eqq (v_ 0) (v_ 1) (v_ 2) (v_ 3)
      (reflexive_paste (v_ 0) (v_ 1) (v_ 2) (v_ 3) (v_ 4)) (v_ 4))
    [W; X; u; v; c].

Local Definition moved_square_point W E X p z m c :=
  let A := maps [W] E in
  let B := eqm (wk 1 W) (wk 1 X)
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z) in
  let m0 := reflT A m in
  let ml := thenm W E X m p in
  let left := moved A B m c m m0 in
  let right := moved_square_pasted W E X p z m m c m0 in
  let ml0 := post_eq W E X p m m m0 in
  let rfl := reflT (maps [W] X) ml in
  let short := reflexive_paste W X ml z c in
  let T := eqm W X ml z in
  let post_beta := projected_congruence (eqm W X ml ml) T ml0
    (glue (H1 (wk 1 W) (wk 1 X)) [wk 1 ml; wk 1 ml; wk 1 z]
      [(1, 0, var 0); (1, 2, wk 1 c)] 0 2) rfl
    (PostPathReflexivity.post_path_reflexivity W E X m p) in
  glue (view T) [left; c; short; right]
    [(0, 1, beta_moved A B m c); (2, 1, reflexive_paste_beta W X ml z c); (3, 2, post_beta)] 0 3.

Local Definition moved_square_motive W E X p z m c :=
  let A := maps [W] E in
  let B := eqm (wk 1 W) (wk 1 X)
    (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z) in
  let w := wk 2 in let a := wk_ty 2 A in let b := ren_ty (wk_in 1 2) B in
  eqT (b[^ [var 1]])
    (moved a b (w m) (w c) (var 1) (var 0))
    (moved_square_pasted (w W) (w E) (w X) (w p) (w z) (w m) (var 1) (w c) (var 0)).

Definition moved_square_projection W E X p z m n c k :=
  con (path_from (mapT W E) m) (moved_square_motive W E X p z m c)
    (moved_square_point W E X p z m c) [k;n].
