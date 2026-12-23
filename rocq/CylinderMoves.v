(** Moves along invertible cylinders (Lemma 0 and Proposition 0 of notes/cylinder-induction.md).

    The rule (CYL-ind) is taken as an interface, in the variables of the section below:
    - [Cyl a b] stands for an invertible cylinder from a to b, and [one a] for the identity cylinder;
    - [ind] is the rule at one entry, for every type A that depends on the entry and the cylinder;
    - [kappa] is its computation cell. It is again a [Cyl], one level up, so it is never a conversion.
    Every type of Rocq may occur as a type of the kernel here, and contexts are products.
    So this file checks the arguments from the one-entry rule. It is not a derivation in the syntax
    of Kernel/, and marks do not appear. Rocq's own equality is not used in any statement or proof. *)


Section Moves.

Variable Cyl : forall {B : Type}, B -> B -> Type.
Variable one : forall {B : Type} (a : B), Cyl a a.
Variable ind : forall {B : Type} {a : B} (A : forall x, Cyl a x -> Type),
  A a (one a) -> forall {x} c, A x c.
Variable kappa : forall {B : Type} {a : B} (A : forall x, Cyl a x -> Type) (d : A a (one a)),
  Cyl (ind A d (one a)) d.

Notation "x ~ y" := (Cyl x y) (at level 70).

(** ** Operations on cylinders *)

Definition inv {B} {a b : B} (c : a ~ b) : b ~ a := ind (fun x _ => x ~ a) (one a) c.
Definition comp {B} {a b x : B} (c : a ~ b) (e : b ~ x) : a ~ x :=
  ind (fun y _ => a ~ y) c e.
Notation "c ** e" := (comp c e) (at level 40, left associativity).

Definition comp_one {B} {a b : B} (c : a ~ b) : c ** one b ~ c := kappa (fun y _ => a ~ y) c.

Definition ap {B C} (f : B -> C) {a b : B} (c : a ~ b) : f a ~ f b :=
  ind (fun x _ => f a ~ f x) (one (f a)) c.

Definition inv_one {B} (a : B) : inv (one a) ~ one a := kappa (fun x _ => x ~ a) (one a).

Lemma one_comp {B} {a b : B} (c : a ~ b) : one a ** c ~ c.
Proof. revert b c. apply ind. apply comp_one. Defined.

Lemma comp_inv {B} {a b : B} (c : a ~ b) : c ** inv c ~ one a.
Proof.
  revert b c. apply ind.
  exact (ap (fun u => one a ** u) (inv_one a) ** comp_one (one a)).
Defined.

Lemma inv_comp {B} {a b : B} (c : a ~ b) : inv c ** c ~ one b.
Proof.
  revert b c. apply ind.
  exact (comp_one (inv (one a)) ** inv_one a).
Defined.

(** ** Moves *)

(** [move A c d] is M_c(d): d carried along c in a family that depends on the entry alone. *)
Definition move {B} (A : B -> Type) {a b : B} (c : a ~ b) (d : A a) : A b :=
  ind (fun x _ => A x) d c.

(** [shift A c d] is T_c(d), for a family over the entry and the cylinder. *)
Definition shift {B} {a : B} (A : forall x, a ~ x -> Type) {b} (c : a ~ b) (d : A a (one a)) : A b c :=
  ind A d c.

Lemma move_one {B} (A : B -> Type) {a : B} (d : A a) : move A (one a) d ~ d.
Proof. exact (kappa (fun x _ => A x) d). Defined.

(** Lemma 0 (1). *)
Lemma shift_cong {B} {a : B} (A : forall x, a ~ x -> Type) {b} (c : a ~ b) {d d' : A a (one a)} :
  d ~ d' -> shift A c d ~ shift A c d'.
Proof. exact (ap (fun e => shift A c e)). Defined.

(** Lemma 0 (2). *)
Lemma move_joined {B} (A : B -> Type) {a b : B} {t t' : a ~ b} (d : A a) :
  t ~ t' -> move A t d ~ move A t' d.
Proof. exact (ap (fun u => move A u d)). Defined.

Lemma move_trivial {B} (A : B -> Type) {a : B} {t : a ~ a} (d : A a) :
  t ~ one a -> move A t d ~ d.
Proof. intro e. exact (move_joined A d e ** move_one A d). Defined.

(** Lemma 0 (3). *)
Lemma move_comp {B} (A : B -> Type) {a b x : B} (t : a ~ b) (t' : b ~ x) (d : A a) :
  move A t' (move A t d) ~ move A (t ** t') d.
Proof.
  revert x t'. apply ind.
  exact (move_one A (move A t d) ** inv (move_joined A d (comp_one t))).
Defined.

(** ** Lemma 0 (4) and (5): moves have inverses on both sides

    The inverse of [shift A c] is built as in the note: carry z from [A x c] to [A x (c ** one x)],
    move back along [inv c] in the family (y, u) |-> A y (c ** u), and correct by a cell
    epsilon : c ** inv c => 1 whose base is chosen so that nothing has to be compared with 1. *)

Section Inverse.
Context {B : Type} {a : B} (A : forall x, a ~ x -> Type).

(** The part of the inverse that does not depend on epsilon. *)
Definition back {x} (c : a ~ x) (z : A x c) : A a (c ** inv c) :=
  shift (fun y u => A y (c ** u)) (inv c) (move (A x) (inv (comp_one c)) z).

(** sigma : 1 => 1 ** inv 1, the path along which [back] at the base carries its argument. *)
Definition sigma : one a ~ one a ** inv (one a) :=
  inv (comp_one (one a)) ** ap (fun u => one a ** u) (inv (inv_one a)).

(** At the base, [back] is one move, along sigma. *)
Lemma back_base (d : A a (one a)) : back (one a) d ~ move (A a) sigma d.
Proof.
  unfold back, sigma.
  set (e := move (A a) (inv (comp_one (one a))) d).
  assert (H : forall (u : a ~ a) (th : one a ~ u),
     shift (fun y v => A y (one a ** v)) u e ~ move (A a) (ap (fun v => one a ** v) th) e).
  { apply ind.
    exact (kappa (fun y v => A y (one a ** v)) e
           ** inv (move_trivial (A a) e (kappa (fun x _ => one a ** one a ~ one a ** x) (one _)))). }
  exact (H _ (inv (inv_one a)) ** move_comp (A a) _ _ d).
Defined.

Definition eps {x} (c : a ~ x) : c ** inv c ~ one a :=
  ind (fun x c => c ** inv c ~ one a) (inv sigma) c.

Definition unshift {x} (c : a ~ x) (z : A x c) : A a (one a) := move (A a) (eps c) (back c z).

(** Lemma 0 (4). *)
Lemma unshift_shift {x} (c : a ~ x) (d : A a (one a)) : unshift c (shift A c d) ~ d.
Proof.
  revert x c. apply ind.
  refine (ap (fun z => unshift (one a) z) (kappa A d) ** _). unfold unshift.
  refine (ap (move (A a) (eps (one a))) (back_base d) ** _).
  refine (move_comp (A a) _ _ d ** _).
  apply move_trivial.
  exact (ap (fun e => sigma ** e) (kappa (fun x c => c ** inv c ~ one a) (inv sigma)) ** comp_inv sigma).
Defined.
End Inverse.

(** Moves in a family over the entry alone have a left inverse of the same form. *)
Lemma move_back {B} (A : B -> Type) {a b : B} (c : a ~ b) (d : A a) :
  move A (inv c) (move A c d) ~ d.
Proof. exact (move_comp A _ _ d ** move_trivial A d (comp_inv c)). Defined.

Lemma move_forth {B} (A : B -> Type) {a b : B} (c : a ~ b) (d : A b) :
  move A c (move A (inv c) d) ~ d.
Proof. exact (move_comp A _ _ d ** move_trivial A d (inv_comp c)). Defined.

(** Lemma 0 (5). The inverse is itself a composite of moves with a left inverse [reshift]. *)
Section RightInverse.
Context {B : Type} {a : B} (A : forall x, a ~ x -> Type) {x : B} (c : a ~ x).

Definition reshift (d : A a (one a)) : A x c :=
  move (A x) (comp_one c)
    (unshift (fun y u => A y (c ** u)) (inv c) (move (A a) (inv (eps c)) d)).

Lemma reshift_unshift (y : A x c) : reshift (unshift A c y) ~ y.
Proof.
  unfold reshift, unshift at 2.
  refine (ap (fun z => move (A x) (comp_one c) (unshift (fun y u => A y (c ** u)) (inv c) z))
             (move_back (A a) (eps c) (back A c y)) ** _).
  unfold back.
  refine (ap (move (A x) (comp_one c)) (unshift_shift (fun y u => A y (c ** u)) (inv c) _) ** _).
  exact (move_forth (A x) (comp_one c) y).
Defined.

Lemma shift_unshift (y : A x c) : shift A c (unshift A c y) ~ y.
Proof.
  refine (inv (reshift_unshift _) ** _).
  refine (ap reshift (unshift_shift A c (unshift A c y)) ** _).
  exact (reshift_unshift y).
Defined.
End RightInverse.

(** ** The rule at a type with two entries

    A telescope is not a type of the kernel. The rule at y : A1, A2 y is the rule at A1 and then at
    A2, with the base value of the second entry moved to the computed first one. *)

Section Pair.
Context {B : Type} {a : B} (A1 : forall x, a ~ x -> Type) (A2 : forall x c, A1 x c -> Type)
  (d1 : A1 a (one a)) (d2 : A2 a (one a) d1).

Definition ind_snd {x} (c : a ~ x) : A2 x c (ind A1 d1 c) :=
  ind (fun x c => A2 x c (ind A1 d1 c)) (move (A2 a (one a)) (inv (kappa A1 d1)) d2) c.

Lemma ind_snd_kappa : move (A2 a (one a)) (kappa A1 d1) (ind_snd (one a)) ~ d2.
Proof.
  refine (ap (move (A2 a (one a)) (kappa A1 d1))
             (kappa (fun x c => A2 x c (ind A1 d1 c)) _) ** _).
  apply move_forth.
Defined.
End Pair.

(** ** The rule in a context that depends on the entry

    The conclusion may have further variables z : T x c, whose type mentions the entry and the
    cylinder. The type A of the rule has no place for them, and the kernel has no function types.
    [d] stands for a term with a free variable z. It is only used at instances of z. *)

Lemma move_section {B} (A : B -> Type) (f : forall z, A z) {a b : B} (p : a ~ b) :
  move A p (f a) ~ f b.
Proof. revert b p. apply ind. exact (move_one A (f a)). Defined.

Section Context_form.
Context {B : Type} {a : B} (T : forall x, a ~ x -> Type) (A : forall x c, T x c -> Type)
  (d : forall z : T a (one a), A a (one a) z).

Definition ind_in {x} (c : a ~ x) (z : T x c) : A x c z :=
  move (A x c) (shift_unshift T c z)
    (ind (fun y u => A y u (shift T u (unshift T c z)))
         (move (A a (one a)) (inv (kappa T (unshift T c z))) (d (unshift T c z))) c).

Lemma ind_in_kappa (z : T a (one a)) : ind_in (one a) z ~ d z.
Proof.
  unfold ind_in. set (w := unshift T (one a) z).
  refine (ap (move (A a (one a)) (shift_unshift T (one a) z))
             (kappa (fun y u => A y u (shift T u w)) _) ** _).
  refine (move_comp (A a (one a)) _ _ (d w) ** _).
  exact (move_section (A a (one a)) d _).
Defined.
End Context_form.

(** ** Proposition 0, the induction step

    [Based E e] is the rule for a telescope whose points are the elements of E, based at e, with its
    computation cell. The step adds one entry B over E, with base value a. A point over z consists of
    a value x in B z and a cylinder over the one of z from a to x. Here such a cylinder is given as a
    cylinder from the carried value of a. The note gives it as a cylinder over the one of z. That the
    two presentations agree is not checked here. *)

Record Based (E : Type) (e : E) := mk_based {
  bind : forall (A : E -> Type), A e -> forall z, A z;
  bkappa : forall (A : E -> Type) (d : A e), Cyl (bind A d e) d }.

Arguments Based {E}.
Arguments mk_based {E e}.
Arguments bind {E e}.
Arguments bkappa {E e}.

Record Ext {E : Type} {e : E} (R : Based e) (B : E -> Type) (a : B e) := mk_ext {
  pt : E; val : B pt; over : bind R B a pt ~ val }.
Arguments Ext {E e}.
Arguments mk_ext {E e R B a}.

Definition base_ext {E} {e : E} (R : Based e) (B : E -> Type) (a : B e) : Ext R B a :=
  mk_ext e a (bkappa R B a).

Section Step.
Context {E : Type} {e : E} (R : Based e) (B : E -> Type) (a : B e) (A : Ext R B a -> Type).

(** The move of the last entry alone, from the carried value to a. It goes the wrong way for the
    induction, and [unshift] turns it round: this is where Lemma 0 (5) is used. *)
Let F (x : B e) (c : bind R B a e ~ x) : Type := A (mk_ext e x c).
Let S (d : A (base_ext R B a)) : F _ (one _) := unshift F (bkappa R B a) d.

Definition ext_bind (d : A (base_ext R B a)) (z : Ext R B a) : A z :=
  match z with
  | mk_ext p x c =>
      ind (fun x c => A (mk_ext p x c))
          (bind R (fun p => A (mk_ext p (bind R B a p) (one _))) (S d) p) c
  end.

Lemma ext_kappa (d : A (base_ext R B a)) : ext_bind d (base_ext R B a) ~ d.
Proof.
  refine (ap (shift F (bkappa R B a))
            (bkappa R (fun p => A (mk_ext p (bind R B a p) (one _))) (S d)) ** _).
  exact (shift_unshift F (bkappa R B a) d).
Defined.
End Step.

Definition ext_based {E} {e : E} (R : Based e) (B : E -> Type) (a : B e) : Based (base_ext R B a) :=
  mk_based (fun A d => ext_bind R B a A d) (fun A d => ext_kappa R B a A d).

(** The telescope with one entry is the rule itself. *)
Definition point_based : Based tt :=
  mk_based (fun A d z => match z with tt => d end) (fun A d => one d).

End Moves.

(** The interface can be met, for example by Rocq's equality. This only shows that the hypotheses are
    consistent; there the computation cell is a conversion. *)
Definition eq_telescope {E : Type} {e : E} R (B : E -> Type) (a : B e) :=
  @ext_based (@eq) (@eq_refl)
    (fun B a A d x c => match c with eq_refl => d end) (fun B a A d => eq_refl) E e R B a.
