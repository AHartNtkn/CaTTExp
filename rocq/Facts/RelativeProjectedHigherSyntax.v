(* The relative truncation boundary on the original carrier at every higher depth. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalComparedCubes DiagonalComparedFields RelativeProjectedOpenSpine
  RelativeProjectedTowerInduction RelativeProjectedTowerSyntax RelativeTwoProjectedType RelativeZeroInnerTransport.
Import ListNotations.
Local Opaque postc thenm glue pull_sg cone_beta.

Record relative_higher_boundary := {
  relative_higher_apex : tm;
  relative_higher_spine : relative_equality_spine;
  relative_higher_base : tm
}.

Section Two.
Context (X B p : tm).
Local Definition W := RelativeTwoProjectedType.W X B p.
Local Definition a := RelativeTwoProjectedType.a X B p.
Local Definition b := RelativeTwoProjectedType.b X B p.
Local Definition h := RelativeTwoProjectedType.h X B p.
Local Definition k := RelativeTwoProjectedType.k X B p.
Local Definition m := RelativeTwoProjectedType.m X B p.
Local Definition n := RelativeTwoProjectedType.n X B p.
Local Definition cube := RelativeTwoProjectedType.cube X B p.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition terminal_cube := DiagonalComparedCubes.image W X B p a b h k n.
Local Definition moved := DiagonalComparedCubes.transported W X B p a b h k m n cube (fst seed) (snd seed).
Local Definition terminal := DiagonalComparedCubes.terminal W X B p a b h k n (fst seed) (snd seed).

Definition relative_two_boundary :=
  {| relative_higher_apex := W;
     relative_higher_spine :=
       relative_spine_snoc
         (relative_spine_snoc
           (relative_square_spine a b (DiagonalComparedFields.l W X B p a b k) (DiagonalComparedFields.r W X B p a b k))
           (DiagonalComparedFields.e W X B p a b h k terminal_cube (fst seed) (snd seed))
           (DiagonalComparedFields.f W X B p a b k (fst seed) (snd seed)))
         (fst moved) (fst terminal);
     relative_higher_base := relative_two_projected_base X B p |}.

Lemma relative_two_boundary_hom :
  Hom (Some ([relative_higher_apex relative_two_boundary],X)) 1
    (relative_spine_faces (relative_higher_spine relative_two_boundary)) =
  relative_two_projected_hom X B p.
Proof. reflexivity. Qed.
End Two.

Definition relative_higher_successor X B p old :=
  let W := relative_higher_apex old in
  let spine := relative_higher_spine old in
  let q := relative_higher_base old in
  let level := relative_projected_diagonal_tower W X B p spine in
  {| relative_higher_apex := W;
     relative_higher_spine := relative_projected_closed_spine W X B p spine q;
     relative_higher_base := (relative_open_base level)[! [q]] |}.

(* [depth = 0] is relative truncation at level two. *)
Fixpoint relative_higher_projected_data depth X B p {struct depth} :=
  match depth with
  | O => relative_two_boundary X B p
  | S smaller =>
    relative_higher_successor X B p
      (relative_higher_projected_data smaller X (pull X X B p p) (diagonal X B p))
  end.

Definition relative_higher_projected_hom depth X B p :=
  let data := relative_higher_projected_data depth X B p in
  Hom (Some ([relative_higher_apex data],X)) 1 (relative_spine_faces (relative_higher_spine data)).

Definition relative_higher_projected_base depth X B p :=
  relative_higher_base (relative_higher_projected_data depth X B p).
