(* Examples of UnifierCollapse.v, checked by computation. No theorem uses them. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From CaTTExp Require Import UnifierCollapse.

(** ** Instances *)

(** Dimension 1: heads are identities [Id] (one object argument) and
    composites [Comp] (three object arguments, then two 1-cell arguments). *)
Inductive H1 := Id1 | Comp1.
Definition nfk1 (h : H1) (i : nat) : bool :=
  match h, i with
  | Comp1, 3 | Comp1, 4 => true
  | _, _ => false
  end.

Definition U1_dim1 := U1 H1 nfk1.

(** Top dimension of 2-words: identities on 1-words, vertical composites
    (two objects, three 1-cell boundaries, then two 2-cells), left and right
    whiskers (three objects, the 1-cell whisker and two 1-cell boundaries,
    then the 2-cell, in the order of the enumeration script), and 1-dimensional
    heads, which contribute nothing at the top dimension. *)
Inductive H2 := Id0 | C1 | Id2 | C2 | WL | WR.
Definition nfk2 (h : H2) (i : nat) : bool :=
  match h, i with
  | C2, 5 | C2, 6 => true
  | WL, 6 => true
  | WR, 5 => true
  | _, _ => false
  end.

Definition U1_top2 := U1 H2 nfk2.

(** Sanity check of the dimension-1 instance on the example of §3.1:
    (1 ; 1) ; f against f ; (1 ; 1). The unifier f := 1 ; 1 makes the two
    sides equal, and f has an empty normal form, as U1 predicts. *)
Section Example.
  Definition a := V H1 0. Definition b := V H1 1. Definition f := V H1 2.
  Definition id (o : tm H1) := N H1 Id1 [o].
  Definition comp o1 o2 o3 u v := N H1 Comp1 [o1; o2; o3; u; v].
  Definition unit_aa := comp a a a (id a) (id a).
  Definition lhs := comp a a b unit_aa f.
  Definition rhs := comp a b b f (comp b b b (id b) (id b)).
  Example nf_lhs : nf H1 nfk1 lhs = [2]. Proof. reflexivity. Qed.
  Example nf_rhs : nf H1 nfk1 rhs = [2]. Proof. reflexivity. Qed.
  Definition pi (n : nat) : tm H1 :=
    match n with 1 => a | 2 => unit_aa | k => V H1 k end.
  Example unifies : subst H1 pi lhs = subst H1 pi rhs. Proof. reflexivity. Qed.
  Example collapsed : ell H1 nfk1 pi 2 = 0. Proof. reflexivity. Qed.
End Example.

(** Sanity check of the top-dimensional instance on the dimension-2 case of
    §3.1: 1_f ; α against α ; 1_{f2}, for α : f ⇒ f2. The unifier
    α := 1_f, f2 := f makes the sides equal, and α has an empty normal form
    at the top dimension. *)
Section Example2.
  Definition x := V H2 0. Definition y := V H2 1.
  Definition f1 := V H2 2. Definition f2 := V H2 3. Definition al := V H2 4.
  Definition id2 (o1 o2 g : tm H2) := N H2 Id2 [o1; o2; g].
  Definition c2 o1 o2 g1 g2 g3 u v := N H2 C2 [o1; o2; g1; g2; g3; u; v].
  Definition lhs2 := c2 x y f1 f1 f2 (id2 x y f1) al.
  Definition rhs2 := c2 x y f1 f2 f2 al (id2 x y f2).
  Example nf_lhs2 : nf H2 nfk2 lhs2 = [4]. Proof. reflexivity. Qed.
  Example nf_rhs2 : nf H2 nfk2 rhs2 = [4]. Proof. reflexivity. Qed.
  Definition pi2 (n : nat) : tm H2 :=
    match n with 3 => f1 | 4 => id2 x y f1 | k => V H2 k end.
  Example unifies2 : subst H2 pi2 lhs2 = subst H2 pi2 rhs2. Proof. reflexivity. Qed.
  Example collapsed2 : ell H2 nfk2 pi2 4 = 0. Proof. reflexivity. Qed.
  (** U1 applied at the position of α's facing: argument 6 of the root. *)
  Example U1_applies :
    ell H2 nfk2 pi2 4 = 0 /\ (forall g, In g (nf H2 nfk2 (id2 x y f2)) -> ell H2 nfk2 pi2 g = 0).
  Proof.
    apply (U1 H2 nfk2 pi2 lhs2 rhs2 (id2 x y f2) [6] 4 [] []).
    - reflexivity.
    - reflexivity.
    - discriminate.
    - reflexivity.
    - simpl. constructor; [intros []|constructor].
    - reflexivity.
  Qed.
End Example2.
