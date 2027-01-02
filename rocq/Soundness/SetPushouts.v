(* Pushouts of sets as equivalence classes of the generated relation.
   H.2 supplies extensionality for classes and description for their
   elimination. *)
From Stdlib Require Import Logic.FunctionalExtensionality Logic.ProofIrrelevance
  Logic.PropExtensionality Logic.ClassicalEpsilon.

Section Pushout.
  Context {A B C : Type} (f : A -> B) (g : A -> C).

  Inductive SetPushoutRelation : B + C -> B + C -> Prop :=
  | set_pushout_refl x : SetPushoutRelation x x
  | set_pushout_glue a : SetPushoutRelation (inl (f a)) (inr (g a))
  | set_pushout_sym x y : SetPushoutRelation x y -> SetPushoutRelation y x
  | set_pushout_trans x y z : SetPushoutRelation x y -> SetPushoutRelation y z -> SetPushoutRelation x z.

  Definition SetPushout := { p : B + C -> Prop | exists x, p = SetPushoutRelation x }.

  Definition set_pushout_class x : SetPushout :=
    exist _ (SetPushoutRelation x) (ex_intro _ x eq_refl).

  Definition set_pushout_left b : SetPushout := set_pushout_class (inl b).
  Definition set_pushout_right c : SetPushout := set_pushout_class (inr c).

  Lemma set_pushout_ind (P : SetPushout -> Prop) :
    (forall b, P (set_pushout_left b)) ->
    (forall c, P (set_pushout_right c)) ->
    forall p, P p.
  Proof.
    intros left right [p [x ->]].
    destruct x as [b | c].
    - replace (exist _ (SetPushoutRelation (inl b)) _) with (set_pushout_left b).
      + apply left.
      + apply subset_eq_compat. reflexivity.
    - replace (exist _ (SetPushoutRelation (inr c)) _) with (set_pushout_right c).
      + apply right.
      + apply subset_eq_compat. reflexivity.
  Qed.

  Lemma set_pushout_ext {X} (u v : SetPushout -> X) :
    (forall b, u (set_pushout_left b) = v (set_pushout_left b)) ->
    (forall c, u (set_pushout_right c) = v (set_pushout_right c)) ->
    forall p, u p = v p.
  Proof. intros left right. now apply set_pushout_ind. Qed.

  Lemma set_pushout_class_respects x y :
    SetPushoutRelation x y -> set_pushout_class x = set_pushout_class y.
  Proof.
    intros h. apply subset_eq_compat. apply functional_extensionality. intros z.
    apply propositional_extensionality. split; intros same.
    - exact (set_pushout_trans y x z (set_pushout_sym x y h) same).
    - exact (set_pushout_trans x y z h same).
  Qed.

  Theorem set_pushout_overlap a : set_pushout_left (f a) = set_pushout_right (g a).
  Proof. apply set_pushout_class_respects. apply set_pushout_glue. Qed.

  Section Universal.
    Context {X : Type} (b : B -> X) (c : C -> X)
      (agree : forall a, b (f a) = c (g a)).
    Local Definition piece := fun x => match x with inl y => b y | inr z => c z end.

    Local Lemma piece_respects x y : SetPushoutRelation x y -> piece x = piece y.
    Proof. induction 1; [reflexivity|apply agree|now symmetry|now transitivity (piece y)]. Qed.

    Local Lemma class_injective_up_to_relation x y :
      SetPushoutRelation x = SetPushoutRelation y -> SetPushoutRelation x y.
    Proof.
      intros eq_classes. rewrite eq_classes. apply set_pushout_refl.
    Qed.

    Local Definition represents (p : SetPushout) (v : X) :=
      exists x, proj1_sig p = SetPushoutRelation x /\ v = piece x.

    Local Lemma represents_exists p : exists v, represents p v.
    Proof. destruct p as [p [x same]]. exists (piece x), x. now split. Qed.

    Definition set_pushout_assemble p : X :=
      proj1_sig (constructive_indefinite_description (represents p) (represents_exists p)).

    Local Lemma set_pushout_assemble_class x : set_pushout_assemble (set_pushout_class x) = piece x.
    Proof.
      unfold set_pushout_assemble.
      destruct (constructive_indefinite_description (represents (set_pushout_class x)) _) as [v [y [same ->]]].
      apply piece_respects. apply class_injective_up_to_relation. symmetry. exact same.
    Qed.

    Lemma set_pushout_assemble_left y : set_pushout_assemble (set_pushout_left y) = b y.
    Proof. apply set_pushout_assemble_class. Qed.

    Lemma set_pushout_assemble_right y : set_pushout_assemble (set_pushout_right y) = c y.
    Proof. apply set_pushout_assemble_class. Qed.
  End Universal.
  Theorem set_pushout_union_injective {X} (u : SetPushout -> X)
    (left_injective : forall b b', u (set_pushout_left b) = u (set_pushout_left b') -> b = b')
    (right_injective : forall c c', u (set_pushout_right c) = u (set_pushout_right c') -> c = c')
    (intersection : forall b c, u (set_pushout_left b) = u (set_pushout_right c) ->
      exists a, b = f a /\ c = g a) :
    forall x y, u x = u y -> x = y.
  Proof.
    apply (set_pushout_ind (fun x => forall y, u x = u y -> x = y)).
    - intros b. apply (set_pushout_ind (fun y => u (set_pushout_left b) = u y -> set_pushout_left b = y)).
      + intros p same. now rewrite (left_injective _ _ same).
      + intros c same. destruct (intersection _ _ same) as [a [-> ->]]. apply set_pushout_overlap.
    - intros c. apply (set_pushout_ind (fun y => u (set_pushout_right c) = u y -> set_pushout_right c = y)).
      + intros b same. symmetry in same. destruct (intersection _ _ same) as [a [-> ->]].
        symmetry. apply set_pushout_overlap.
      + intros p same. now rewrite (right_injective _ _ same).
  Qed.
End Pushout.
