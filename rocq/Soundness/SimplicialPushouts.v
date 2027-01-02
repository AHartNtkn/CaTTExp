(* Pushouts in simplicial sets are computed degreewise. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification SimplicialSets SetPushouts.

Local Infix "∘" := simplicial_comp (at level 40, left associativity).

Section Pushout.
  Context {A B C : SimplicialSet} (f : SimplicialMap A B) (g : SimplicialMap A C).
  Local Abbreviation level := (fun n => SetPushout (simplicial_at f n) (simplicial_at g n)).
  Local Abbreviation left := (fun n => set_pushout_left (simplicial_at f n) (simplicial_at g n)).
  Local Abbreviation right := (fun n => set_pushout_right (simplicial_at f n) (simplicial_at g n)).
  Local Lemma overlap n a : left n (simplicial_at f n a) = right n (simplicial_at g n a).
  Proof. apply set_pushout_overlap. Qed.

  Local Lemma restrict_agree m n (u : SimplexMap m n) x :
    left m (simplex_restrict B u (simplicial_at f n x)) =
    right m (simplex_restrict C u (simplicial_at g n x)).
  Proof. rewrite <- !simplicial_natural. apply overlap. Qed.

  Local Definition restrict m n (u : SimplexMap m n) : level n -> level m :=
    set_pushout_assemble (simplicial_at f n) (simplicial_at g n)
      (fun b => left m (simplex_restrict B u b)) (fun c => right m (simplex_restrict C u c)).

  Local Lemma restrict_left m n u b : restrict m n u (left n b) = left m (simplex_restrict B u b).
  Proof. exact (set_pushout_assemble_left (simplicial_at f n) (simplicial_at g n)
    (fun b => left m (simplex_restrict B u b)) (fun c => right m (simplex_restrict C u c))
    (restrict_agree m n u) b). Qed.

  Local Lemma restrict_right m n u c : restrict m n u (right n c) = right m (simplex_restrict C u c).
  Proof. exact (set_pushout_assemble_right (simplicial_at f n) (simplicial_at g n)
    (fun b => left m (simplex_restrict B u b)) (fun c => right m (simplex_restrict C u c))
    (restrict_agree m n u) c). Qed.

  Definition simplicial_pushout_object : SimplicialSet.
  Proof.
    refine (Build_SimplicialSet level restrict _ _).
    - intros n. apply set_pushout_ind; intros.
      + now rewrite restrict_left, simplex_restrict_id.
      + now rewrite restrict_right, simplex_restrict_id.
    - intros l m n u v. apply set_pushout_ind; intros.
      + now rewrite !restrict_left, simplex_restrict_comp.
      + now rewrite !restrict_right, simplex_restrict_comp.
  Defined.

  Local Abbreviation P := simplicial_pushout_object.
  Definition simplicial_pushout_left : SimplicialMap B P.
  Proof.
    refine (Build_SimplicialMap B P left _).
    intros. symmetry. apply restrict_left.
  Defined.

  Definition simplicial_pushout_right : SimplicialMap C P.
  Proof.
    refine (Build_SimplicialMap C P right _).
    intros. symmetry. apply restrict_right.
  Defined.

  Lemma simplicial_pushout_overlap :
    simplicial_pushout_left ∘ f = simplicial_pushout_right ∘ g.
  Proof. apply simplicial_map_ext. intros. apply overlap. Qed.

  Section Universal.
    Context {X : SimplicialSet} (b : SimplicialMap B X) (c : SimplicialMap C X)
      (agree : b ∘ f = c ∘ g).

    Local Definition assemble_at n : level n -> simplices X n :=
      set_pushout_assemble (simplicial_at f n) (simplicial_at g n) (simplicial_at b n) (simplicial_at c n).

    Local Lemma assemble_left n x : assemble_at n (left n x) = simplicial_at b n x.
      Proof. exact (set_pushout_assemble_left (simplicial_at f n) (simplicial_at g n) (simplicial_at b n) (simplicial_at c n)
      (fun z => f_equal (fun q => simplicial_at q n z) agree) x). Qed.

    Local Lemma assemble_right n x : assemble_at n (right n x) = simplicial_at c n x.
      Proof. exact (set_pushout_assemble_right (simplicial_at f n) (simplicial_at g n) (simplicial_at b n) (simplicial_at c n)
      (fun z => f_equal (fun q => simplicial_at q n z) agree) x). Qed.

    Definition simplicial_pushout_assemble : SimplicialMap P X.
    Proof.
      refine (Build_SimplicialMap P X assemble_at _).
      intros m n u. change (forall x, assemble_at m (restrict m n u x) = simplex_restrict X u (assemble_at n x)).
      apply set_pushout_ind; intros.
      - now rewrite restrict_left, !assemble_left, simplicial_natural.
      - now rewrite restrict_right, !assemble_right, simplicial_natural.
    Defined.

    Lemma simplicial_pushout_assemble_left : simplicial_pushout_assemble ∘ simplicial_pushout_left = b.
    Proof. apply simplicial_map_ext. intros. apply assemble_left. Qed.

    Lemma simplicial_pushout_assemble_right : simplicial_pushout_assemble ∘ simplicial_pushout_right = c.
    Proof. apply simplicial_map_ext. intros. apply assemble_right. Qed.
  End Universal.

  Lemma simplicial_pushout_ext {X} (u v : SimplicialMap P X) :
    u ∘ simplicial_pushout_left = v ∘ simplicial_pushout_left ->
    u ∘ simplicial_pushout_right = v ∘ simplicial_pushout_right -> u = v.
  Proof.
    intros left_eq right_eq. apply simplicial_map_ext. intros n. apply set_pushout_ind.
    - intros x. exact (f_equal (fun q => simplicial_at q n x) left_eq).
    - intros x. exact (f_equal (fun q => simplicial_at q n x) right_eq).
  Qed.

  Definition simplicial_pushout : @MappingPushout simplicial_category A C B g f :=
    @Build_MappingPushout simplicial_category A C B g f P
      simplicial_pushout_left simplicial_pushout_right simplicial_pushout_overlap
      (fun X b c eq => simplicial_pushout_assemble b c eq)
      (fun X b c eq => simplicial_pushout_assemble_left b c eq)
      (fun X b c eq => simplicial_pushout_assemble_right b c eq)
      (fun X u v => simplicial_pushout_ext u v).
End Pushout.
