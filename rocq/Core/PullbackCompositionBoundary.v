(* Reassociate the two outside faces in the cone of a consecutive
   restriction. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Subst Core.Cells Core.PointMorphisms.
From CaTTExp Require Core.CoverPoints.
From CaTTExp Require Core.PathAssociativity.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation path := (path cell).
Local Abbreviation assoc := (assoc cell).
Local Abbreviation pre := (pre_ cell).
Local Abbreviation post := (post_ cell).
Local Abbreviation turn := (turn cell).

Local Definition post_three a b c p :=
  let m := mpv 1 6 7 in let x := eqvv 0 1 (v 2) (v 3) 8 in
  let y := eqvv 0 1 (v 3) (v 4) 9 in let z := eqvv 0 1 (v 4) (v 5) 10 in
  let left := post (path x [y; z]) m in
  let right := path (post x m) [post y m; post z m] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; star; ob 1 6; eq_ty x; eq_ty y; eq_ty z]
    (eq_ty left) (pf left) (pf right)
    [from a; to a; lhs a; rhs a; rhs b; rhs c; cod_ p; tm p; pf a; pf b; pf c].

Local Definition cancel_prefix a b c compared :=
  let x := eqvv 0 1 (v 2) (v 3) 5 in let y := eqvv 0 1 (v 3) (v 4) 6 in
  let z := eqvv 0 1 (v 2) (v 4) 7 in let top := path x [y] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty x; eq_ty y; eq_ty z;
    eqv (eq_ty z) (pf top) (pf z)]
    (eq_ty y) (pf y) (pf (path (turn x) [z]))
    [from a; to a; lhs a; rhs a; rhs b; pf a; pf b; pf c; compared].

Local Definition join a b c p q :=
  let H := eqv (ob 0 1) (v 2) (v 3) in
  let D := [star; star; ob 0 1; ob 0 1; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 6)] in
  FibData.under cell D H (v 4) (v 6) [from a; to a; lhs a; rhs a; pf a; pf b; pf c; p; q].

Local Definition solve_square a b c d compared :=
  let x := eqvv 0 1 (v 2) (v 3) 6 in let z := eqvv 0 1 (v 2) (v 4) 7 in
  let w := eqvv 0 1 (v 4) (v 5) 8 in
  let begin := path (turn x) [path z [w]] in let finish := path (turn x) [z; w] in
  let rebracket := FibData.under cell
    [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eq_ty x; eq_ty z; eq_ty w]
    (eq_ty begin) (pf begin) (pf finish)
    [from a; to a; lhs a; rhs a; rhs c; rhs d; pf a; pf c; pf d] in
  join b (path (turn a) [path c [d]]) (path (turn a) [c; d])
    (cancel_prefix a b (path c [d]) compared) rebracket.

Local Definition solve_pentagon a b c d e compared :=
  let x := eqvv 0 1 (v 4) (v 2) 7 in let y := eqvv 0 1 (v 2) (v 3) 8 in
  let z := eqvv 0 1 (v 4) (v 5) 9 in let w := eqvv 0 1 (v 5) (v 6) 10 in
  let begin := path (turn (path x [y])) [path z [w]] in
  let finish := path (turn y) [turn x; z; w] in
  let rebracket := FibData.under cell
    [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eq_ty x; eq_ty y; eq_ty z; eq_ty w]
    (eq_ty begin) (pf begin) (pf finish)
    [from a; to a; rhs c; rhs d; lhs a; rhs a; rhs b; pf c; pf d; pf a; pf b] in
  let top := path a [b] in let bottom := path (path c [d]) [e] in
  let symmetry :=
    let H := eqv (ob 0 1) (v 2) (v 3) in
    FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; eqv H (v 4) (v 5)] H (v 5) (v 4)
      [from a; to a; lhs a; rhs b; pf top; pf bottom; compared] in
  join e (path (turn (path c [d])) [top]) (path (turn d) [turn c; a; b])
    (cancel_prefix (path c [d]) e top symmetry) rebracket.

Local Definition left_side (a b : eq_ (K := K)) h q r u :=
  let A0 := post a u in let B0 := assoc (lhs_m b) r u in
  let C0 := post b (cmp r u) in let D0 := assoc h q (cmp r u) in
  let E0 := post (post b r) u in let F0 := assoc (cmp h q) r u in
  let G0 := post (assoc h q r) u in let H0 := assoc h (cmp q r) u in
  let I0 := pre h (assoc q r u) in
  let E_F := subst_tm PathAssociativity.LeftNaturality.assoc_left_naturality
    (subs [from b; to b; cod_ r; cod_ u; lhs b; rhs b; pf b; tm r; tm u]) in
  let F_D := subst_tm PathAssociativity.Pentagon.assoc_pentagon
    (subs [dom h; cod_ h; cod_ q; cod_ r; cod_ u; tm h; tm q; tm r; tm u]) in
  let F_move := solve_square E0 F0 B0 C0 E_F in
  let I_move := solve_pentagon F0 D0 G0 H0 I0 F_D in
  let source := post (path a [post b r; assoc h q r]) u in
  CoverPoints.calc
    [(0, true, A0); (1, true, B0); (2, true, C0); (3, true, D0);
     (1, true, E0); (5, true, G0); (6, true, H0)]
    [(5, 3, F0, (fun g _ => path (turn (g 4)) [g 1; g 2]), F_move);
     (7, 4, I0, (fun g s => path (turn (g 6)) [turn (g 5); s 0; g 3]), I_move);
     (0, 6, source, (fun g _ => path (g 0) [g 4; g 5]), post_three a (post b r) (assoc h q r) u)]
    (fun g s => path (s 2) [g 6])
    (fun g s => path (g 0) [g 1; g 2; g 3; turn (s 1)]).

Local Definition f := mpv 0 3 5.
Local Definition h := mpv 0 1 6.
Local Definition q := mpv 1 2 7.
Local Definition r := mpv 2 3 8.
Local Definition u := mpv 3 4 9.
Local Definition g := mpv 0 2 10.
Local Definition a := eqvv 0 3 (tm f) (tm (cmp g r)) 11.
Local Definition b := eqvv 0 2 (tm g) (tm (cmp h q)) 12.
Local Definition D : list (Ty K) :=
  [star; star; star; star; star; ob 0 3; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 0 2; eq_ty a; eq_ty b].
Local Definition left := path (post (path a [post b r; assoc h q r]) u) [assoc h (cmp q r) u].
Local Definition right := path (side (v 3) (v 4) (tm u) g a r)
  [post b (cmp r u); assoc h q (cmp r u); turn (pre h (assoc q r u))].

Definition consecutive_boundary_left := left_side a b h q r u.
Theorem consecutive_boundary_left_ok :
  ok_tm K bare_kernel (ctx_of D) consecutive_boundary_left (eqv (eq_ty left) (pf left) (pf right)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions consecutive_boundary_left_ok.

Local Definition turn_after_suffix a i q compared :=
  let x := eqvv 0 1 (v 2) (v 3) 5 in let y := eqvv 0 1 (v 3) (v 4) 6 in
  let z := eqvv 0 1 (v 2) (v 4) 7 in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty x; eq_ty y; eq_ty z;
    eqv (eq_ty z) (pf (path x [y])) (pf z)]
    (eq_ty (turn x)) (pf (turn x)) (pf (path y [turn z]))
    [from a; to a; lhs a; rhs a; rhs i; pf a; pf i; pf q; compared].

Module RightBoundary.
Local Definition f := mpv 0 2 5.
Local Definition h := mpv 0 1 6.
Local Definition s := mpv 1 2 7.
Local Definition w := mpv 2 3 8.
Local Definition u := mpv 3 4 9.
Local Definition z := eqvv 0 2 (tm f) (tm (cmp h s)) 10.
Local Definition D : list (Ty K) :=
  [star; star; star; star; star; ob 0 2; ob 0 1; ob 1 2; ob 2 3; ob 3 4; eq_ty z].
Local Definition side_composite := side (v 2) (v 4) (tm (cmp w u)) h z s.
Local Definition i := pre h (turn (assoc s w u)).
Local Definition j := assoc h (cmp s w) u.
Local Definition short_side := side (v 2) (v 3) (tm w) h z s.
Local Definition projected := post short_side u.
Local Definition last := assoc f w u.
Local Definition standard := path (turn last) [projected; j].
Local Definition alternate := path i [turn standard].
Local Definition expanded := path i [turn j; turn projected; last].
Local Definition goal := path i [turn j; post (turn short_side) u; last].
Local Definition rebracket :=
  let x := eqvv 0 1 (v 3) (v 2) 7 in let y := eqvv 0 1 (v 3) (v 4) 8 in
  let z := eqvv 0 1 (v 4) (v 5) 9 in let w := eqvv 0 1 (v 6) (v 5) 10 in
  let left := path w [turn (path (turn x) [y; z])] in
  let right := path w [turn z; turn y; x] in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
    eq_ty x; eq_ty y; eq_ty z; eq_ty w]
    (eq_ty left) (pf left) (pf right)
    [dom h; cod_ u; rhs last; lhs last; rhs projected; rhs j; lhs i; pf last; pf projected; pf j; pf i].
Local Definition post_reverse :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let m := mpv 1 5 6 in
  let left := turn (post x m) in let right := post (turn x) m in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x; star; ob 1 5]
    (eq_ty left) (pf left) (pf right)
    [from short_side; to short_side; lhs short_side; rhs short_side; pf short_side; cod_ u; tm u].
Local Definition change_middle :=
  let x := eqvv 0 1 (v 2) (v 3) 7 in let y := eqvv 0 1 (v 3) (v 4) 8 in
  let z := eqvv 0 1 (v 4) (v 5) 9 in let z' := eqvv 0 1 (v 4) (v 5) 10 in
  let w := eqvv 0 1 (v 5) (v 6) 11 in
  let left := path x [y; z; w] in let right := path x [y; z'; w] in
  let H := ob 0 1 in
  FibData.under cell [star; star; H; H; H; H; H; eq_ty x; eq_ty y; eq_ty z; eq_ty z'; eq_ty w;
    eqv (eq_ty z) (pf z) (pf z')]
    (eq_ty left) (pf left) (pf right)
    [dom h; cod_ u; lhs i; rhs i; lhs j; lhs projected; rhs last;
     pf i; pf (turn j); pf (turn projected); pf (post (turn short_side) u); pf last; post_reverse].
Definition consecutive_boundary_right :=
  join (turn side_composite) alternate goal
    (turn_after_suffix side_composite i standard PathAssociativity.MoveAssociator.comparison)
    (join alternate expanded goal rebracket change_middle).
Theorem consecutive_boundary_right_ok :
  ok_tm K bare_kernel (ctx_of D) consecutive_boundary_right
    (eqv (eq_ty goal) (pf (turn side_composite)) (pf goal)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End RightBoundary.

Print Assumptions RightBoundary.consecutive_boundary_right_ok.

Definition pre_five (h : map_ (K := K)) a b c d e :=
  let p := mpv 0 1 3 in let x := eqvv 1 2 (v 4) (v 5) 10 in
  let y := eqvv 1 2 (v 5) (v 6) 11 in let z := eqvv 1 2 (v 6) (v 7) 12 in
  let w := eqvv 1 2 (v 7) (v 8) 13 in let t := eqvv 1 2 (v 8) (v 9) 14 in
  let left := pre p (path x [y; z; w; t]) in
  let right := path (pre p x) [pre p y; pre p z; pre p w; pre p t] in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 1 2; ob 1 2; ob 1 2; ob 1 2;
    eq_ty x; eq_ty y; eq_ty z; eq_ty w; eq_ty t]
    (eq_ty left) (pf left) (pf right)
    [dom h; cod_ h; to a; tm h; lhs a; rhs a; rhs b; rhs c; rhs d; rhs e; pf a; pf b; pf c; pf d; pf e].

Definition pre_reverse (h : map_ (K := K)) a :=
  let p := mpv 0 1 3 in let x := eqvv 1 2 (v 4) (v 5) 6 in
  let left := pre p (turn x) in let right := turn (pre p x) in
  FibData.under cell [star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty x]
    (eq_ty left) (pf left) (pf right) [dom h; cod_ h; to a; tm h; lhs a; rhs a; pf a].

Definition reverse_path a :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x]
    (eq_ty x) (pf x) (pf (turn (turn x))) [from a; to a; lhs a; rhs a; pf a].

Definition reverse_equality a b compared :=
  let x := eqvv 0 1 (v 2) (v 3) 4 in let y := eqvv 0 1 (v 2) (v 3) 5 in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty x; eq_ty y; eqv (eq_ty x) (pf x) (pf y)]
    (eq_ty x) (pf y) (pf x) [from a; to a; lhs a; rhs a; pf a; pf b; compared].
