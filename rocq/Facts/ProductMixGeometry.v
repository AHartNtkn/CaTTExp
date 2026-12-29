(* Shape and substitution of the two cells in the mixed product signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFuel ArrowRuleSubstitution ArrowTensorBoundaryRows
  ArrowTensorBoundarySyntax CompositeTemplate ConeSubstitution InverseResidualSubstitution
  NamedTermSubstitution ProductSquareTyping RenamingSyntax WhiskSubstitution.
Import ListNotations.

Local Definition square_inputs A B X m :=
  whisk [Some ([resid false I_ A; I_], gen (res_sg false I_ A) 1);
    Some ([I_; resid true I_ B], gen (res_sg true I_ B) 1)] None (map_cel [A; B] X m).

Local Lemma product_square_second_hom R S X p q m :
  exists a b s t,
    hom_of (at_arrow (the_I 1) (Cel (arr_hom [R] [S] X [(p,q)]) m)) =
    Hom (Some ([R; S], X)) 1 [(To, a, b); (To, s, t)].
Proof.
  set (c := Cel (arr_hom [R] [S] X [(p,q)]) m).
  assert (directed : arrow_tensor_directed_faces (hom_of c)) by (unfold c; repeat constructor).
  pose proof (at_arrow_dimension (the_I 1) c) as depth.
  pose proof (arrow_tensor_prefix_at_arrow (the_I 1) c directed) as prefix.
  pose proof (arrow_tensor_at_arrow_last_kind (the_I 1) c) as top.
  set (H := hom_of (at_arrow (the_I 1) c)) in *.
  change (dim H = 2) in depth.
  change (composite_face_kind H 1 = To) in top.
  change (upto 1 H = Hom (base_of (end_hom (the_I 1) false (hom_of c))) 1
    [arrow_tensor_lower_row (the_I 1) (hom_of c) 0]) in prefix.
  assert (base : base_of (end_hom (the_I 1) false (hom_of c)) = Some ([R; S], X)).
  { change (base_of (end_hom (the_I 1) false (Hom (Some ([R; I_; S],X)) 1 [(To,p,q)])) = Some ([R; S],X)).
    exact (arrow_tensor_end_base_at_slot (the_I 1) [R] I_ [S] X 1 [(To,p,q)] false eq_refl). }
  rewrite base in prefix.
  destruct H as [base_H gap_H [|[[k a] b] [|[[k' s] t] fs]]]; try discriminate depth.
  destruct fs; try discriminate depth.
  cbn [upto base_of gap_of faces firstn arrow_tensor_lower_row] in prefix.
  injection prefix as -> -> -> -> ->.
  change (k' = To) in top. subst k'.
  now do 4 eexists.
Qed.

Lemma product_square_hom_shape A B X m :
  exists a b s t,
    hom_of (square A B X m) =
    Hom (Some ([resid false I_ A; resid true I_ B], X)) 1 [(To, a, b); (To, s, t)].
Proof.
  change (exists a b s t,
    hom_of (at_arrow (the_I 1) (at_arrow (the_I 1) (square_inputs A B X m))) =
    Hom (Some ([resid false I_ A; resid true I_ B], X)) 1 [(To, a, b); (To, s, t)]).
  set (R := resid false I_ A). set (S := resid true I_ B).
  set (mm := square_inputs A B X m).
  change mm with (map_cel [R; I_; I_; S] X (term mm)) at 1.
  rewrite product_square_first_reindex.
  set (first := at_arrow (the_I 1) (Cel (arr_hom [R] [I_; S] X []) (term mm))).
  pose proof (product_square_first_hom R S X (term mm)) as shape. cbn zeta in shape.
  fold first in shape. destruct first as [H x]. cbn [hom_of] in shape. subst H.
  apply product_square_second_hom.
Qed.

Local Lemma product_square_map_substitution f A B X m :
  sub_cel f (square_inputs A B X m) = square_inputs (sub f A) (sub f B) (sub f X) (sub f m).
Proof.
  unfold square_inputs.
  change (map_cel [A; B] X m) with (Cel (Hom (Some ([A; B], X)) 0 []) m) at 1.
  rewrite whisk_no_post_substitution by discriminate.
  cbn [sub_plugs sub_args map map_cel sub_hom base_of gap_of faces option_map].
  rewrite !residual_object_substitution.
  change (sub f I_) with I_.
  change (sub f (gen (res_sg false I_ A) 1)) with (gen (sub_sg f (res_sg false I_ A)) 1).
  change (sub f (gen (res_sg true I_ B) 1)) with (gen (sub_sg f (res_sg true I_ B)) 1).
  now rewrite !residual_signature_substitution.
Qed.

Lemma product_square_substitution f A B X m :
  sub_cel f (square A B X m) = square (sub f A) (sub f B) (sub f X) (sub f m).
Proof.
  change (sub_cel f (at_arrow (the_I 1) (at_arrow (the_I 1) (square_inputs A B X m))) =
    at_arrow (the_I 1) (at_arrow (the_I 1) (square_inputs (sub f A) (sub f B) (sub f X) (sub f m)))).
  assert (subst_at_one : forall c, base_of (hom_of c) <> None ->
    sub_cel f (at_arrow (the_I 1) c) = at_arrow (the_I 1) (sub_cel f c)).
  { intros [H t] based. now rewrite at_arrow_substitution, subst_the_I by exact based. }
  rewrite !subst_at_one by discriminate.
  now rewrite product_square_map_substitution.
Qed.
