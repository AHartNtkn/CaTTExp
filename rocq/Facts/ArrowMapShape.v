(* The dimension-zero boundaries of the free-arrow construction. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import WhiskScope.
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
