(* The dimension-zero boundaries of the free-arrow construction. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowFuel WhiskScope.
Import ListNotations.

Lemma nullary_at_end_map_shape I Xs X Ys Z (b : bool) m g :
  I_at I = length Xs ->
  hom_of (at_end I b (Cel (Hom (Some (Xs ++ X :: Ys,Z)) g []) m)) =
  Hom (Some (Xs ++ Ys,Z)) 0 [].
Proof.
  intros slot. unfold at_end, whisk.
  cbn [hom_of dim faces inputs base_of]. rewrite slot, length_app.
  replace (length Xs + length (X :: Ys) - S (length Xs)) with (length Ys) by (cbn [length]; lia).
  change (hom_of (whisk_ 2 (one_plug (length Xs) (length Ys) [] (if b then I_1 I else I_0 I)) None
    (Cel (Hom (Some (Xs ++ X :: Ys,Z)) g []) m)) = Hom (Some (Xs ++ Ys,Z)) 0 []).
  rewrite whisk_one_step. cbn [hom_of]. unfold whisk_hom.
  cbn [faces dim length seq combine map base_of gap_of inputs output].
  now rewrite WhiskScope.flat_ins_one.
Qed.

Lemma arrow_endpoint_map_shape Xs Ys Z (b : bool) :
  end_hom (the_I (length Xs)) b (arr_hom Xs Ys Z []) = Hom (Some (Xs ++ Ys,Z)) 0 [].
Proof.
  unfold end_hom, arr_hom.
  change (hom_of (at_end (the_I (length Xs)) b (Cel (Hom (Some (Xs ++ I_ :: Ys,Z)) (length Xs) []) (var 0))) =
    Hom (Some (Xs ++ Ys,Z)) 0 []).
  now apply nullary_at_end_map_shape.
Qed.

Lemma arrow_tensor_map_shape Xs Ys Z p q :
  ty_of (tens (the_I (length Xs)) (arr_hom Xs Ys Z []) p q) =
  cell To (length Xs) (maps (Xs ++ Ys) Z) p q.
Proof.
  change (ty_of (with_face (set_gap (length Xs)
    (end_hom (the_I (length Xs)) false (arr_hom Xs Ys Z []))) To p q) =
    cell To (length Xs) (maps (Xs ++ Ys) Z) p q).
  now rewrite arrow_endpoint_map_shape.
Qed.

(* The first free-arrow application in the binary product square. *)
Lemma product_square_first_reindex R S X m :
  at_arrow (the_I 1) (map_cel [R; I_; I_; S] X m) =
  at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) m).
Proof. lazy. reflexivity. Qed.

Lemma product_square_first_hom R S X m :
  let c := Cel (arr_hom [R] [I_; S] X []) m in
  hom_of (at_arrow (the_I 1) c) =
  arr_hom [R] [S] X [(term (at_end (the_I 1) false c), term (at_end (the_I 1) true c))].
Proof.
  cbn zeta. rewrite at_arrow_hom.
  set (p := term (at_end (the_I 1) false _)).
  set (q := term (at_end (the_I 1) true _)).
  change (with_face (set_gap 1 (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []))) To p q =
    arr_hom [R] [S] X [(p, q)]).
  pose proof (arrow_endpoint_map_shape [R] [I_; S] X false) as end_shape.
  change (end_hom (the_I 1) false (arr_hom [R] [I_; S] X []) = Hom (Some ([R; I_; S], X)) 0 []) in end_shape.
  now rewrite end_shape.
Qed.
