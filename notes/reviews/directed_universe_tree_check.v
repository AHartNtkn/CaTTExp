(** Smallness of a tree detects a proposition.

    A check of notes/conjectures/outbox/directed-universe-raw.md, section 2,
    in type theory: groupoids are types, families over a groupoid are
    dependent types, and [=] is the identity type.  No axiom is declared and
    uniqueness of identity proofs is not used.  What the kernel supplies is a
    [Hypothesis] of the section, so each one is a premise of [tree_test].

    [D : C -> Type] is the completed family at the generation of the tree.
    [W] is the first carrier with a node and with a contraction over [P].
    [W] lies in a larger universe than [D], so no smallness is hidden.

    Three steps between this file and the kernel are by hand:
    - [Mor] leaves out the cells at the entries over [P].  In the kernel a
      morphism has them.  They exist and are unique because the targets are
      contractible over [P], and this is what makes [unique] available.
    - [lift] and [unique] are used at the type [J] of all [w] such that
      [w = n] implies [P].  In the kernel [J] is a relative function object
      over the groupoid [W], and it is closed under nodes by transposition
      along the universal path, not pointwise.
    - Types stand for groupoids, so nothing is said about directed cells.
      [W] is a groupoid by its signature.
    That the signatures are legal in the kernel is not checked here. *)

Set Universe Polymorphism.

Record Contr (X : Type) : Type := { ctr : X; ctr_eq : forall x, ctr = x }.
Arguments ctr {X}. Arguments ctr_eq {X}.

Section Tree.
Universes s l.
Constraint s < l.

Hypothesis funext : forall (X : Type@{l}) (Y : X -> Type@{l})
  (f g : forall x, Y x), (forall x, f x = g x) -> f = g.

Variable P : Type@{l}.
Variable C : Type@{l}.
Variable D : C -> Type@{s}.

(** Labels: codes with a contraction of the decoding over [P]. *)
Definition A : Type@{l} := { a : C & P -> Contr@{s} (D a) }.
Definition E (a : A) : Type@{s} := D (projT1 a).

(** Univalence of [D] and a code of the point enter only here: over [P]
    the labels are contractible. *)
Hypothesis labels : P -> Contr@{l} A.

Definition B (X : Type@{l}) : Type@{l} := { a : A & E a -> X }.
Definition Bmap {X Y : Type@{l}} (f : X -> Y) (t : B X) : B Y :=
  existT (fun a => E a -> Y) (projT1 t) (fun b => f (projT2 t b)).

Record Str (X : Type@{l}) : Type@{l} :=
  { node : B X -> X; over : P -> Contr X }.
Arguments node {X}. Arguments over {X}.

Definition Mor {X Y : Type@{l}} (sX : Str X) (sY : Str Y) (f : X -> Y) :=
  forall t, f (node sX t) = node sY (Bmap f t).

(** The first structure: a lift, and uniqueness.  The entries over [P] put
    no condition on a map, since maps over [P] into a contractible family
    are contractible. *)
Variable W : Type@{l}.
Variable sW : Str W.
Hypothesis lift : forall (X : Type@{l}) (sX : Str X),
  { f : W -> X & Mor sW sX f }.
Hypothesis unique : forall (X : Type@{l}) (sX : Str X) (f g : W -> X),
  Mor sW sX f -> Mor sW sX g -> forall w, f w = g w.

Definition N := node sW.

(** [B X] is contractible over [P] if [X] is. *)
Lemma B_over (X : Type@{l}) : (P -> Contr X) -> P -> Contr (B X).
Proof.
  intros cX p. destruct (labels p) as [a0 ha].
  unshelve econstructor.
  - exact (existT (fun a => E a -> X) a0 (fun _ => ctr (cX p))).
  - intros [a f]. destruct (ha a).
    apply (f_equal (existT (fun a => E a -> X) a0)).
    apply (funext (E a0) (fun _ => X)). intro b. apply ctr_eq.
Defined.

Definition sB : Str (B W) :=
  {| node := Bmap N; over := B_over W (over sW) |}.

Definition out : W -> B W := projT1 (lift _ sB).
Lemma out_mor : Mor sW sB out. Proof. exact (projT2 (lift _ sB)). Qed.

Lemma N_out : forall w, N (out w) = w.
Proof.
  apply (unique W sW (fun w => N (out w)) (fun w => w)).
  - intro t. unfold N at 1. rewrite (out_mor t). reflexivity.
  - intros [a f]. reflexivity.
Qed.

Lemma out_N : forall t, out (N t) = t.
Proof.
  intros [a f]. unfold N. rewrite (out_mor (existT _ a f)). cbn.
  unfold Bmap; cbn.
  apply (f_equal (existT (fun a => E a -> W) a)).
  apply (funext (E a) (fun _ => W)). intro b. apply N_out.
Qed.

(** Equal nodes have the same children. *)
Definition child (t : B W) (w : W) : Type@{l} :=
  { b : E (projT1 t) & projT2 t b = w }.
Lemma child_eq (t t' : B W) : N t = N t' -> forall w, child t w -> child t' w.
Proof.
  intros h w c.
  assert (q : t = t') by (rewrite <- (out_N t), <- (out_N t'), h; reflexivity).
  destruct q. exact c.
Qed.

(** A code of [W] gives a point of [P], if [P] is a proposition. *)
Hypothesis P_prop : forall p q : P, p = q.

Theorem tree_test (a : C) (e : D a -> W) (e' : W -> D a)
  (ee' : forall w, e (e' w) = w) (e'e : forall b, e' (e b) = b) : P.
Proof.
  assert (ca : P -> Contr (D a)).
  { intro p. exists (e' (ctr (over sW p))).
    intro b. rewrite <- (e'e b). f_equal. apply ctr_eq. }
  pose (lab := existT (fun a => P -> Contr (D a)) a ca : A).
  pose (t0 := existT (fun a => E a -> W) lab e : B W).
  pose (n := N t0).
  pose (J := { w : W & w = n -> P }).
  pose (j := fun x : J => projT1 x).
  assert (closed : forall t : B J, N (Bmap j t) = n -> P).
  { intros t h.
    destruct (child_eq t0 (Bmap j t) (eq_sym h) n
                (existT (fun b => e b = n) (e' n) (ee' n))) as [b hb].
    exact (projT2 (projT2 t b) hb). }
  assert (Jover : P -> Contr J).
  { intro p. exists (existT (fun w => w = n -> P) (ctr (over sW p)) (fun _ => p)).
    intros [w f]. destruct (ctr_eq (over sW p) w).
    apply (f_equal (existT (fun w => w = n -> P) _)).
    apply (funext _ (fun _ => P)). intro q. apply P_prop. }
  pose (sJ := {| node := fun t => existT (fun w => w = n -> P)
                                   (N (Bmap j t)) (closed t);
                 over := Jover |} : Str J).
  destruct (lift J sJ) as [f hf].
  assert (sec : forall w, j (f w) = w).
  { apply (unique W sW (fun w => j (f w)) (fun w => w)).
    - intro t. rewrite (hf t). reflexivity.
    - intros [a1 g]. reflexivity. }
  exact (projT2 (f n) (sec n)).
Qed.

End Tree.

Print Assumptions tree_test.
Check @tree_test.
