(* Extensional quotients of small sets. H.2 supplies the equality of
   class predicates and the elimination of a functional relation. *)
From Stdlib Require Import Classes.RelationClasses Logic.ClassicalEpsilon
  Logic.PropExtensionality Logic.FunctionalExtensionality Logic.ProofIrrelevance.

Section Quotient.
  Context {A : Type} (R : A -> A -> Prop) (equivalence : Equivalence R).

  Local Existing Instance equivalence.

  Definition SetQuotient := {p : A -> Prop | exists x, p = R x}.

  Definition quotient_class x : SetQuotient := exist _ (R x) (ex_intro _ x eq_refl).

  Lemma quotient_induction (P : SetQuotient -> Prop) :
    (forall x, P (quotient_class x)) -> forall q, P q.
  Proof.
    intros all [p [x ->]].
    replace (exist _ (R x) _) with (quotient_class x) by (apply subset_eq_compat; reflexivity).
    apply all.
  Qed.

  Lemma quotient_class_eq x y : R x y -> quotient_class x = quotient_class y.
  Proof.
    intros same. apply subset_eq_compat. apply functional_extensionality. intros z.
    apply propositional_extensionality. split; intros side.
    - transitivity x; [symmetry; exact same|exact side].
    - now transitivity y.
  Qed.

  Lemma quotient_class_reflect x y : quotient_class x = quotient_class y -> R x y.
  Proof.
    intros same. change (proj1_sig (quotient_class x) y). rewrite (f_equal (@proj1_sig _ _) same). change (R y y). reflexivity.
  Qed.

  Section Elimination.
    Context {B : Type} (f : A -> B) (compatible : forall x y, R x y -> f x = f y).
    Local Definition reads (q : SetQuotient) (v : B) :=
      exists x, q = quotient_class x /\ f x = v.
    Local Lemma can_read q : exists v, reads q v.
    Proof. apply (quotient_induction (fun q => exists v, reads q v)). intros x. exists (f x), x. now split. Qed.

    Definition quotient_eliminate (q : SetQuotient) : B :=
      proj1_sig (constructive_indefinite_description (reads q) (can_read q)).

    Lemma quotient_eliminate_class x : quotient_eliminate (quotient_class x) = f x.
    Proof.
      unfold quotient_eliminate.
      destruct (constructive_indefinite_description (reads (quotient_class x)) _) as [v [y [same <-]]].
      apply compatible, quotient_class_reflect. now symmetry.
    Qed.
  End Elimination.
End Quotient.

Arguments quotient_class {_ R} _.
Arguments quotient_induction {_ R} _ _ _.
Arguments quotient_class_eq {_ R} _ {_ _} _.
Arguments quotient_class_reflect {_ R} _ {_ _} _.
Arguments quotient_eliminate {_ R _} _ _.
Arguments quotient_eliminate_class {_ R} _ {_} _ _ _.
