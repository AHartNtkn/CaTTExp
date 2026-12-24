(* The label at a leaf of the ordered tensor is the label of its projection
   to that factor. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Equations Core.BinaryProductGroupoid.
From CaTTExp Require Import Core.OrderedProductDiagonals Core.TensorLabelProjection
  Core.IndexedTensorFormation.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation pair_leg := OrderedProductDiagonals.pair_leg.
Local Abbreviation product_cone_at := OrderedProductDiagonals.product_cone_at.
Local Abbreviation product_legs_at := OrderedProductDiagonals.product_legs_at.
Local Abbreviation power_succ := OrderedProductDiagonals.ordered_power_succ.
Local Abbreviation independent_pair := IndexedTensorFormation.independent_label_pair.

Section Step.
Context {G : Ctx K} (base : groupoid_at G) (n : nat).
Local Abbreviation S0 := (groupoid_object base).
Local Abbreviation S1 := (ordered_power base (S n)).
Local Abbreviation S2 := (ordered_power base (S (S n))).
Context (a : family_over G S0) (b : family_over G S1).
Local Abbreviation E := (family_total a).
Local Abbreviation F := (family_total b).
Local Abbreviation T := (binary_tensor E F).
Local Definition t := mp T S2 (family_projection (independent_pair G base n a b)).
Local Definition l := mp T E (binary_tensor_projection true E F).
Local Definition r := mp T F (binary_tensor_projection false E F).
Local Definition x := mp E S0 (family_projection a).
Local Definition y := mp F S1 (family_projection b).
Local Definition ql := mp S2 S0 (ordered_power_head base n).
Local Definition qr := mp S2 S1 (ordered_power_tail base n).

Definition independent_tensor_head_path :=
  pair_leg 3 S0 S1 T (tm (cmp l x)) (tm (cmp r y)).
Definition independent_tensor_tail_path :=
  pair_leg 4 S0 S1 T (tm (cmp l x)) (tm (cmp r y)).

Local Lemma independent_pair_paths :
  (good G (eqn T S0 (tm (cmp l x)) (tm (cmp t ql)) independent_tensor_head_path) *
   good G (eqn T S1 (tm (cmp r y)) (tm (cmp t qr)) independent_tensor_tail_path))%type.
Proof.
  destruct (binary_tensor_at _ _ _ (family_total_ok a) (family_total_ok b)) as [[tensor left] right].
  pose proof (groupoid_object_ok _ base) as s0.
  pose proof (groupoid_object_ok _ (finite_groupoid_product G (repeat base (S n)))) as s1.
  pose proof (good_cmp G l x ((tensor, family_total_ok a), left)
    ((family_total_ok a, s0), family_projection_ok a) eq_refl) as lx.
  pose proof (good_cmp G r y ((tensor, family_total_ok b), right)
    ((family_total_ok b, s1), family_projection_ok b) eq_refl) as ry.
  unfold good, eq_ty, cmp, t, ql, qr. cbn [pf from to lhs rhs dom cod_ tm].
  replace (family_projection (independent_pair G base n a b)) with
    (OrderedProductDiagonals.pair S0 S1 T (tm (cmp l x)) (tm (cmp r y))) by reflexivity.
  rewrite (power_succ G base n).
  destruct (product_cone_at _ _ _ _ _ _ s0 s1 tensor (snd lx) (snd ry)) as [[_ head] tail].
  exact (head, tail).
Qed.
End Step.

Print Assumptions independent_pair_paths.

(* Compose the triangles for a projected tail coordinate and a label of
   that tail. Both associators are kept in the computed boundary. *)
Section Compose.
Context (G : Ctx K) (wf : ok_ctx K bare_kernel G).
Context (A B C U V W : Tm K).
Context (p g h t y q r c d : Tm K).
Local Definition step := mp A B p.
Local Definition next := mp B C g.
Local Definition position := mp C W h.
Local Definition full := mp A U t.
Local Definition inner := mp B V y.
Local Definition tail := mp U V q.
Local Definition coord := mp V W r.
Local Definition tail_eq := eqn A V (tm (cmp step inner)) (tm (cmp full tail)) c.
Local Definition inner_eq := eqn B W (tm (cmp next position)) (tm (cmp inner coord)) d.

Local Definition coordinate_composition :=
  path cell (assoc cell step next position)
    [pre_ cell step inner_eq;
     turn cell (assoc cell step inner coord);
     post_ cell tail_eq coord;
     assoc cell full tail coord].

Local Lemma coordinate_composition_ok :
  goodm G step -> goodm G next -> goodm G position -> goodm G full ->
  goodm G inner -> goodm G tail -> goodm G coord ->
  good G tail_eq -> good G inner_eq -> good G coordinate_composition.
Proof.
  intros dp dg dh dt dy dq dr dc dd.
  pose proof (good_assoc G step next position dp dg dh eq_refl eq_refl) as first.
  pose proof (good_pre G wf _ _ dp dd eq_refl) as second.
  pose proof (good_assoc G step inner coord dp dy dr eq_refl eq_refl) as third.
  pose proof (good_turn G wf _ third) as reverse.
  pose proof (good_post G wf _ _ dc dr eq_refl) as fourth.
  pose proof (good_assoc G full tail coord dt dq dr eq_refl eq_refl) as fifth.
  pose proof (good_thn G wf _ _ first second eq_refl eq_refl eq_refl) as left.
  pose proof (good_thn G wf _ _ left reverse eq_refl eq_refl eq_refl) as middle.
  pose proof (good_thn G wf _ _ middle fourth eq_refl eq_refl eq_refl) as right.
  exact (good_thn G wf _ _ right fifth eq_refl eq_refl eq_refl).
Qed.
End Compose.

Section Coordinates.
Context (G : Ctx K) (wf : ok_ctx K bare_kernel G) (base : groupoid_at G).
Local Abbreviation S0 := (groupoid_object base).
Local Abbreviation families := (list (family_over G S0)).
Local Definition tensor x := independently_labelled_tensor G base x.

Record tensor_factor_map (xs : families) (i : nat) (factor : family_over G S0) := {
  tensor_factor_projection : Tm K;
  tensor_factor_triangle : Tm K;
  tensor_factor_projection_ok :
    ok_tm K bare_kernel G tensor_factor_projection (hom (family_total (tensor xs)) (family_total factor));
  tensor_factor_triangle_ok :
    let T := family_total (tensor xs) in
    let Q := ordered_power base (length xs) in
    ok_tm K bare_kernel G tensor_factor_triangle
      (eqv (hom T S0)
        (comp T (family_total factor) tensor_factor_projection S0 (family_projection factor))
        (comp T Q (family_projection (tensor xs)) S0 (ordered_power_coordinate base (length xs) i)))
}.

Theorem independently_labelled_tensor_factor (xs : families) i a :
  nth_error xs i = Some a -> tensor_factor_map xs i a.
Proof.
  revert i a. induction xs as [|b xs IH]; intros [|i] a found; try discriminate.
  - cbn [nth_error] in found. injection found as ->.
    destruct xs as [|c xs].
    + pose (x := mp (family_total a) S0 (family_projection a)).
      pose proof (good_one_l G x
        ((family_total_ok a, groupoid_object_ok _ base), family_projection_ok a)) as [[left right] _].
      refine {| tensor_factor_projection := unit_ star (family_total a);
                tensor_factor_triangle := pf (thn cell (one_l cell x) (turn cell (one_r cell x))) |}.
      * exact (snd (good_id G _ (family_total_ok a))).
      * exact (good_thn G wf _ _ left (good_turn G wf _ right) eq_refl eq_refl eq_refl).
    + pose (tail := tensor (c :: xs)).
      refine {| tensor_factor_projection := binary_tensor_projection true (family_total a) (family_total tail);
                tensor_factor_triangle := independent_tensor_head_path base (length xs) a tail |}.
      * exact (snd (fst (binary_tensor_at _ _ _ (family_total_ok a) (family_total_ok tail)))).
      * exact (fst (independent_pair_paths base (length xs) a tail)).
  - cbn [nth_error] in found.
    destruct xs as [|c xs]; [now destruct i|].
    destruct (IH i a found) as [p d dp dd].
    pose (last := tensor (c :: xs)).
    pose (full := tensor (b :: c :: xs)).
    pose (X := family_total full).
    pose (Y := family_total last).
    pose (A := family_total a).
    pose (Q := ordered_power base (S (length xs))).
    pose (P := ordered_power base (S (S (length xs)))).
    pose (right := binary_tensor_projection false (family_total b) Y).
    pose (coord := ordered_power_coordinate base (S (length xs)) i).
    pose (tail := ordered_power_tail base (length xs)).
    pose (step := mp X Y right).
    pose (next := mp Y A p).
    pose proof (binary_tensor_at _ _ _ (family_total_ok b) (family_total_ok last)) as tens.
    pose proof (groupoid_object_ok _ base) as s.
    pose proof (groupoid_object_ok _ (finite_groupoid_product G (repeat base (S (length xs))))) as q.
    pose proof (groupoid_object_ok _ (finite_groupoid_product G (repeat base (S (S (length xs)))))) as pr.
    assert (bound : i < S (length xs)).
    { apply (proj1 (nth_error_Some (c :: xs) i)). now rewrite found. }
    assert (tail_ok : ok_tm K bare_kernel G tail (hom P Q)).
    { unfold P, tail. rewrite (power_succ G base (length xs)).
      exact (snd (product_legs_at _ _ _ s q)). }
    pose proof (coordinate_composition_ok G wf X Y A P Q S0 right p
      (family_projection a) (family_projection full) (family_projection last) tail coord
      (independent_tensor_tail_path base (length xs) b last) d
      ((family_total_ok full, family_total_ok last), snd tens)
      ((family_total_ok last, family_total_ok a), dp)
      ((family_total_ok a, s), family_projection_ok a)
      ((family_total_ok full, pr), family_projection_ok full)
      ((family_total_ok last, q), family_projection_ok last)
      ((pr, q), tail_ok)
      ((q, s), ordered_power_coordinate_ok G base (S (length xs)) i bound)
      (snd (independent_pair_paths base (length xs) b last)) dd) as law.
    refine {| tensor_factor_projection := tm (cmp step next);
              tensor_factor_triangle := pf (coordinate_composition X Y A P Q S0 right p
                (family_projection a) (family_projection full) (family_projection last) tail coord
                (independent_tensor_tail_path base (length xs) b last) d) |}.
    + exact (snd (good_cmp G step next
        ((family_total_ok full, family_total_ok last), snd tens)
        ((family_total_ok last, family_total_ok a), dp) eq_refl)).
    + exact law.
Defined.
End Coordinates.
Print Assumptions independently_labelled_tensor_factor.
