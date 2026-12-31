(* Moving the lift of the pointed circle as its point goes round the loop. *)
From CaTTExp.Tests Require Import Common.

Local Definition conjugate A x y z t :=
  glue (last_gap (view A)) [y; x; x; y] [(1, 0, z); (1, 2, t); (2, 3, z)] 0 3.
Local Definition concatenate A x y z p q :=
  glue (last_gap (view A)) [x; y; z] [(0, 1, p); (1, 2, q)] 0 2.
Local Definition cancel_reverse A x y p :=
  glue (last_gap (view A)) [y; x; y] [(1, 0, p); (1, 2, p)] 0 2.

Local Definition map_type := maps [v 0] (v 1).
Local Definition map_eq x y := eqT map_type x y.
Local Definition steps_at_units A x y p :=
  glue (last_gap (view A)) [x; x; y; y]
    [(1, 0, reflT A x); (1, 2, p); (2, 3, reflT A y)] 0 3.

Local Definition conjugation_at_reflexivity W X x y p :=
  gencoh [star; star; map_type; map_type; map_eq (v 2) (v 3)]
    (eqT (map_eq (v 2) (v 3)) (v 4) (steps_at_units map_type (v 2) (v 3) (v 4)))
    [W; X; x; y; p].

Local Definition cancel_reverse_comparison W X x y p :=
  gencoh [star; star; map_type; map_type; map_eq (v 2) (v 3)]
    (eqT (map_eq (v 3) (v 3)) (cancel_reverse map_type (v 2) (v 3) (v 4))
      (reflT map_type (v 3))) [W; X; x; y; p].

Local Definition three_steps A x y z w p q r :=
  glue (last_gap (view A)) [x; y; z; w] [(1, 0, p); (1, 2, q); (2, 3, r)] 0 3.
Local Definition first_steps A x y z p q :=
  glue (last_gap (view A)) [x; y; z] [(1, 0, p); (1, 2, q)] 0 2.

Local Definition associate_steps W X x y z w p q r :=
  gencoh [star; star; map_type; map_type; map_type; map_type;
    map_eq (v 3) (v 2); map_eq (v 3) (v 4); map_eq (v 4) (v 5)]
    (eqT (map_eq (v 2) (v 5))
      (three_steps map_type (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
      (concatenate map_type (v 2) (v 4) (v 5)
        (first_steps map_type (v 2) (v 3) (v 4) (v 6) (v 7)) (v 8)))
    [W; X; x; y; z; w; p; q; r].

Local Definition replace_first_step W X x y z p p' q change :=
  gencoh [star; star; map_type; map_type; map_type; map_eq (v 2) (v 3);
    map_eq (v 2) (v 3); map_eq (v 3) (v 4);
    eqT (map_eq (v 2) (v 3)) (v 5) (v 6)]
    (eqT (map_eq (v 2) (v 4))
      (concatenate map_type (v 2) (v 3) (v 4) (v 5) (v 7))
      (concatenate map_type (v 2) (v 3) (v 4) (v 6) (v 7)))
    [W; X; x; y; z; p; p'; q; change].

Local Definition drop_first_unit W X x y p :=
  gencoh [star; star; map_type; map_type; map_eq (v 2) (v 3)]
    (eqT (map_eq (v 2) (v 3))
      (concatenate map_type (v 2) (v 2) (v 3) (reflT map_type (v 2)) (v 4)) (v 4))
    [W; X; x; y; p].

Local Definition conjugation_at_generator W X x p :=
  let A := maps [W] X in
  let H := last_gap (view (eqT A x x)) in
  let r := cancel_reverse A x x p in
  let one := reflT A x in
  glue H [conjugate A x x p p; concatenate A x x x r p;
    concatenate A x x x one p; p]
    [(0, 1, associate_steps W X x x x x p p p);
     (1, 2, replace_first_step W X x x x r one p (cancel_reverse_comparison W X x x p));
     (2, 3, drop_first_unit W X x x p)] 0 3.

Definition circle := gen circle_sg 0.
Local Definition circle_point := gen circle_sg 1.
Local Definition circle_generator := gen circle_sg 2.
Local Definition points := maps [top] circle.
Local Definition endomaps := maps [circle] circle.
Local Definition recursor x l := lft circle_sg [l; x; circle] 0.
Local Definition self_recursor := recursor circle_point circle_generator.

Local Definition recursor_comparison p q e :=
  let C := eqT points circle_point circle_point in
  con (path_from C p) (eqT endomaps (recursor circle_point p) (recursor circle_point (v 1)))
    (reflT endomaps (recursor circle_point p)) [e; q].

(* As the image of the point moves along ℓ, give the resulting
   circle structure the conjugate loop at the moving point. The
   recursor carries the movement to a loop of the self-recursor. *)
Local Definition recursor_loop :=
  let x := circle_point in
  let l := circle_generator in
  let moved := recursor x (conjugate points x x l l) in
  let comparison := recursor_comparison l (conjugate points x x (reflT points x) l)
    (conjugation_at_reflexivity top circle x x l) in
  let path := con (path_from points x)
    (eqT endomaps self_recursor (recursor (v 1) (conjugate points x (v 1) (v 0) l)))
    comparison [l; x] in
  let close := recursor_comparison (conjugate points x x l l) l
    (conjugation_at_generator top circle x l) in
  concatenate endomaps self_recursor moved self_recursor path close.

Local Definition recursor_identity :=
  con (eLift circle_sg (gens circle_sg)) (eqT endomaps self_recursor (v 2))
    (reflT endomaps self_recursor) (one_mor First (entries circle_sg) (gens circle_sg)).

Definition pointwise_circle_loop :=
  conjugate endomaps self_recursor (id_ob circle) recursor_identity recursor_loop.
