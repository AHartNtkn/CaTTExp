(* Pushouts of simplicial presheaves are computed at each site object. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification MappingPushoutFunctors
  SimplicialSets SimplicialPushouts SimplicialPresheaves.

Local Infix "∘" := (@mapping_comp simplicial_category _ _ _) (at level 40, left associativity).
Local Infix "●" := presheaf_map_comp (at level 40, left associativity).
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_overlap {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_include {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_attach {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_ext {_ _ _ _ _ _} _ {_} _ _ _ _.

Section Pushout.
  Context {S : PresheafSite} {A B E : SimplicialPresheaf S}
    (k : SimplicialPresheafMap S A B) (a : SimplicialPresheafMap S A E).
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation object_at := (fun T => simplicial_pushout (presheaf_map_at a T) (presheaf_map_at k T)).
  Local Definition restrict {T U} (f : site_map S T U) :
    SimplicialMap (mapping_pushout_object (object_at U)) (mapping_pushout_object (object_at T)) :=
    mapping_pushout_map (object_at U) (object_at T)
      (presheaf_restrict A f) (presheaf_restrict B f) (presheaf_restrict E f)
      (eq_sym (presheaf_map_natural a f)) (eq_sym (presheaf_map_natural k f)).

  Definition presheaf_pushout_object : SimplicialPresheaf S.
  Proof.
    refine (Build_SimplicialPresheaf S (fun T => mapping_pushout_object (object_at T))
      (fun _ _ f => restrict f) _ _).
    - intros T. unfold restrict.
      generalize (eq_sym (presheaf_map_natural a (site_identity S T))).
      generalize (eq_sym (presheaf_map_natural k (site_identity S T))).
      rewrite !presheaf_restrict_id. intros.
      exact (mapping_pushout_map_id (object_at T) _ _).
    - intros T U V f g. unfold restrict.
      generalize (eq_sym (presheaf_map_natural a (site_compose f g))).
      generalize (eq_sym (presheaf_map_natural k (site_compose f g))).
      rewrite !presheaf_restrict_comp. intros.
      exact (mapping_pushout_map_comp (object_at V) (object_at U) (object_at T)
        (presheaf_restrict A f) (presheaf_restrict B f) (presheaf_restrict E f)
        (presheaf_restrict A g) (presheaf_restrict B g) (presheaf_restrict E g)
        _ _ _ _ _ _).
  Defined.

  Local Abbreviation P := presheaf_pushout_object.

  Definition presheaf_pushout_include : Hom E P.
  Proof.
    refine (Build_SimplicialPresheafMap S E P (fun T => pushout_include (object_at T)) _).
    intros. symmetry. apply mapping_pushout_map_include.
  Defined.

  Definition presheaf_pushout_attach : Hom B P.
  Proof.
    refine (Build_SimplicialPresheafMap S B P (fun T => pushout_attach (object_at T)) _).
    intros. symmetry. apply mapping_pushout_map_attach.
  Defined.

  Lemma presheaf_pushout_overlap : presheaf_pushout_include ● a = presheaf_pushout_attach ● k.
  Proof. apply presheaf_map_ext. intros T. exact (pushout_overlap (object_at T)). Qed.

  Section Universal.
    Context {X : SimplicialPresheaf S} (e : Hom E X) (b : Hom B X) (agree : e ● a = b ● k).

    Local Definition assemble_at T : SimplicialMap (mapping_pushout_object (object_at T)) (presheaf_value X T) :=
      pushout_assemble (object_at T) (presheaf_map_at e T) (presheaf_map_at b T)
        (f_equal (fun q => presheaf_map_at q T) agree).

    Local Lemma assemble_at_include T :
      assemble_at T ∘ pushout_include (object_at T) = presheaf_map_at e T.
    Proof. apply pushout_assemble_include. Qed.

    Local Lemma assemble_at_attach T :
      assemble_at T ∘ pushout_attach (object_at T) = presheaf_map_at b T.
    Proof. apply pushout_assemble_attach. Qed.

    Definition presheaf_pushout_assemble : Hom P X.
    Proof.
      refine (Build_SimplicialPresheafMap S P X assemble_at _).
      intros T U f.
      change (assemble_at T ∘ restrict f = presheaf_restrict X f ∘ assemble_at U).
      apply (pushout_ext (object_at U)); unfold restrict.
      - rewrite <- !mapping_comp_assoc, mapping_pushout_map_include, assemble_at_include.
        rewrite mapping_comp_assoc, assemble_at_include. apply presheaf_map_natural.
      - rewrite <- !mapping_comp_assoc, mapping_pushout_map_attach, assemble_at_attach.
        rewrite mapping_comp_assoc, assemble_at_attach. apply presheaf_map_natural.
    Defined.

    Lemma presheaf_pushout_assemble_include : presheaf_pushout_assemble ● presheaf_pushout_include = e.
    Proof. apply presheaf_map_ext. intros. apply assemble_at_include. Qed.

    Lemma presheaf_pushout_assemble_attach : presheaf_pushout_assemble ● presheaf_pushout_attach = b.
    Proof. apply presheaf_map_ext. intros. apply assemble_at_attach. Qed.
  End Universal.

  Lemma presheaf_pushout_ext {X} (u v : Hom P X) :
    u ● presheaf_pushout_include = v ● presheaf_pushout_include ->
    u ● presheaf_pushout_attach = v ● presheaf_pushout_attach -> u = v.
  Proof.
    intros first second. apply presheaf_map_ext. intros T. apply (pushout_ext (object_at T)).
    - exact (f_equal (fun q => presheaf_map_at q T) first).
    - exact (f_equal (fun q => presheaf_map_at q T) second).
  Qed.

  Definition presheaf_pushout : @MappingPushout C A B E k a :=
    @Build_MappingPushout C A B E k a P
      presheaf_pushout_include presheaf_pushout_attach presheaf_pushout_overlap
      (fun X e b same => presheaf_pushout_assemble e b same)
      (fun X e b same => presheaf_pushout_assemble_include e b same)
      (fun X e b same => presheaf_pushout_assemble_attach e b same)
      (fun X u v => presheaf_pushout_ext u v).
End Pushout.
