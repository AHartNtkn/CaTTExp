(* A pushout is functorial in its span. The proof uses only its
   existence, the two readouts, and their joint extensionality. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_overlap {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_include {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_attach {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_ext {_ _ _ _ _ _} _ {_} _ _ _ _.

Section Map.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  Section Span.
    Context {A B E A' B' E' : Ob}
      {k : Hom A B} {a : Hom A E} {k' : Hom A' B'} {a' : Hom A' E'}
      (P : MappingPushout k a) (Q : MappingPushout k' a')
      (u : Hom A A') (v : Hom B B') (w : Hom E E')
      (first : w ∘ a = a' ∘ u) (second : v ∘ k = k' ∘ u).

    Local Lemma span_compatible : (pushout_include Q ∘ w) ∘ a = (pushout_attach Q ∘ v) ∘ k.
    Proof.
      rewrite <- !mapping_comp_assoc, first, second, !mapping_comp_assoc, pushout_overlap. reflexivity.
    Qed.

    Definition mapping_pushout_map : Hom (mapping_pushout_object P) (mapping_pushout_object Q) :=
      pushout_assemble P (pushout_include Q ∘ w) (pushout_attach Q ∘ v) span_compatible.

    Lemma mapping_pushout_map_include :
      mapping_pushout_map ∘ pushout_include P = pushout_include Q ∘ w.
    Proof. apply pushout_assemble_include. Qed.

    Lemma mapping_pushout_map_attach :
      mapping_pushout_map ∘ pushout_attach P = pushout_attach Q ∘ v.
    Proof. apply pushout_assemble_attach. Qed.
  End Span.

  Lemma mapping_pushout_map_id {A B E : Ob} {k : Hom A B} {a : Hom A E} (P : MappingPushout k a)
    (first : mapping_id C E ∘ a = a ∘ mapping_id C A)
    (second : mapping_id C B ∘ k = k ∘ mapping_id C A) :
    mapping_pushout_map P P (mapping_id C A) (mapping_id C B) (mapping_id C E) first second =
    mapping_id C (mapping_pushout_object P).
  Proof.
    apply (pushout_ext P).
    - now rewrite mapping_pushout_map_include, mapping_comp_id_right, mapping_comp_id_left.
    - now rewrite mapping_pushout_map_attach, mapping_comp_id_right, mapping_comp_id_left.
  Qed.

  Lemma mapping_pushout_map_comp {A B E A' B' E' A'' B'' E'' : Ob}
    {k : Hom A B} {a : Hom A E} {k' : Hom A' B'} {a' : Hom A' E'}
    {k'' : Hom A'' B''} {a'' : Hom A'' E''}
    (P : MappingPushout k a) (Q : MappingPushout k' a') (R : MappingPushout k'' a'')
    (u : Hom A A') (v : Hom B B') (w : Hom E E')
    (u' : Hom A' A'') (v' : Hom B' B'') (w' : Hom E' E'')
    (first : w ∘ a = a' ∘ u) (second : v ∘ k = k' ∘ u)
    (first' : w' ∘ a' = a'' ∘ u') (second' : v' ∘ k' = k'' ∘ u')
    (first'' : (w' ∘ w) ∘ a = a'' ∘ (u' ∘ u))
    (second'' : (v' ∘ v) ∘ k = k'' ∘ (u' ∘ u)) :
    mapping_pushout_map P R (u' ∘ u) (v' ∘ v) (w' ∘ w) first'' second'' =
    mapping_pushout_map Q R u' v' w' first' second' ∘ mapping_pushout_map P Q u v w first second.
  Proof.
    apply (pushout_ext P).
    - rewrite <- mapping_comp_assoc, !mapping_pushout_map_include.
      rewrite (@mapping_comp_assoc C _ _ _ _ (mapping_pushout_map Q R u' v' w' first' second')
        (pushout_include Q) w), mapping_pushout_map_include, <- mapping_comp_assoc. reflexivity.
    - rewrite <- mapping_comp_assoc, !mapping_pushout_map_attach.
      rewrite (@mapping_comp_assoc C _ _ _ _ (mapping_pushout_map Q R u' v' w' first' second')
        (pushout_attach Q) v), mapping_pushout_map_attach, <- mapping_comp_assoc. reflexivity.
  Qed.
End Map.
