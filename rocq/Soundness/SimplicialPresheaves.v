(* The underlying presheaf category in the O1/O2 presentation.
   The site and the localization are separate: the following uses only
   the small category of shapes on which the presheaves are evaluated. *)
From Stdlib Require Import Logic.FunctionalExtensionality Logic.ProofIrrelevance.
From CaTTExp.Soundness Require Import ShapeMappingHorn SimplicialSets SimplicialProducts.

Record PresheafSite := {
  site_object : Type;
  site_map : site_object -> site_object -> Type;
  site_identity : forall X, site_map X X;
  site_compose : forall {X Y Z}, site_map Y Z -> site_map X Y -> site_map X Z;
  site_compose_id_right : forall X Y (f : site_map X Y), site_compose f (site_identity X) = f;
  site_compose_id_left : forall X Y (f : site_map X Y), site_compose (site_identity Y) f = f;
  site_compose_assoc : forall W X Y Z
    (h : site_map Y Z) (g : site_map X Y) (f : site_map W X),
    site_compose h (site_compose g f) = site_compose (site_compose h g) f;
}.

Arguments site_compose {_ _ _ _} _ _.
Local Infix "∘" := (@mapping_comp simplicial_category _ _ _) (at level 40, left associativity).

Section Presheaves.
  Context (S : PresheafSite).
  Local Abbreviation Ob := (site_object S).
  Local Abbreviation Hom := (site_map S).

  Record SimplicialPresheaf := {
    presheaf_value : Ob -> SimplicialSet;
    presheaf_restrict : forall {X Y}, Hom X Y -> SimplicialMap (presheaf_value Y) (presheaf_value X);
    presheaf_restrict_id : forall X, presheaf_restrict (site_identity S X) = simplicial_id (presheaf_value X);
    presheaf_restrict_comp : forall X Y Z (f : Hom Y Z) (g : Hom X Y),
      presheaf_restrict (site_compose f g) = presheaf_restrict g ∘ presheaf_restrict f;
  }.

  Local Arguments presheaf_restrict _ {_ _} _.

  Record SimplicialPresheafMap (P Q : SimplicialPresheaf) := {
    presheaf_map_at : forall X, SimplicialMap (presheaf_value P X) (presheaf_value Q X);
    presheaf_map_natural : forall X Y (f : Hom X Y),
      presheaf_map_at X ∘ presheaf_restrict P f = presheaf_restrict Q f ∘ presheaf_map_at Y;
  }.

  Local Arguments presheaf_map_at {_ _} _ _.
  Local Arguments presheaf_map_natural {_ _} _ {_ _} _.

  Lemma presheaf_map_ext P Q (f g : SimplicialPresheafMap P Q) :
    (forall X, presheaf_map_at f X = presheaf_map_at g X) -> f = g.
  Proof.
    destruct f, g. cbn. intros same.
    apply functional_extensionality_dep in same. subst. f_equal; apply proof_irrelevance.
  Qed.

  Definition presheaf_map_id P : SimplicialPresheafMap P P.
  Proof.
    refine (Build_SimplicialPresheafMap P P (fun X => simplicial_id (presheaf_value P X)) _).
    intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_map_comp {P Q R} (f : SimplicialPresheafMap Q R) (g : SimplicialPresheafMap P Q) :
    SimplicialPresheafMap P R.
  Proof.
    refine (Build_SimplicialPresheafMap P R (fun X => presheaf_map_at f X ∘ presheaf_map_at g X) _).
    intros. rewrite <- mapping_comp_assoc, presheaf_map_natural.
    now rewrite mapping_comp_assoc, presheaf_map_natural, <- mapping_comp_assoc.
  Defined.

  Definition simplicial_presheaf_category : MappingCategory.
  Proof.
    refine {| mapping_object := SimplicialPresheaf; mapping_hom := SimplicialPresheafMap;
      mapping_id := presheaf_map_id; mapping_comp := @presheaf_map_comp |}.
    all: intros; apply presheaf_map_ext; intros; apply simplicial_map_ext; reflexivity.
  Defined.

  Definition presheaf_tensor (P : SimplicialPresheaf) (K : SimplicialSet) : SimplicialPresheaf.
  Proof.
    refine (Build_SimplicialPresheaf (fun X => simplicial_product (presheaf_value P X) K)
      (fun X Y f => simplicial_pair
        (presheaf_restrict P f ∘ simplicial_first (presheaf_value P Y) K)
        (simplicial_second (presheaf_value P Y) K)) _ _).
    - intros. rewrite presheaf_restrict_id. apply simplicial_map_ext. intros n [p k]. reflexivity.
    - intros. rewrite presheaf_restrict_comp. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_tensor_map {P Q} {K L : SimplicialSet}
    (f : SimplicialPresheafMap P Q) (g : SimplicialMap K L) :
    SimplicialPresheafMap (presheaf_tensor P K) (presheaf_tensor Q L).
  Proof.
    refine (Build_SimplicialPresheafMap (presheaf_tensor P K) (presheaf_tensor Q L) (fun X => simplicial_pair
      (presheaf_map_at f X ∘ simplicial_first (presheaf_value P X) K)
      (g ∘ simplicial_second (presheaf_value P X) K)) _).
    intros X Y a. apply simplicial_map_ext. intros n [p k].
    pose proof (f_equal (fun h => simplicial_at h n p) (presheaf_map_natural f a)) as natural.
    cbn in natural |- *. now rewrite natural.
  Defined.

  Lemma presheaf_tensor_map_id P K :
    presheaf_tensor_map (presheaf_map_id P) (simplicial_id K) = presheaf_map_id (presheaf_tensor P K).
  Proof. apply presheaf_map_ext. intros. apply simplicial_map_ext. intros n [p k]. reflexivity. Qed.

  Lemma presheaf_tensor_map_comp {P Q R} {K L M}
    (f : SimplicialPresheafMap Q R) (g : SimplicialPresheafMap P Q)
    (a : SimplicialMap L M) (b : SimplicialMap K L) :
    presheaf_tensor_map (presheaf_map_comp f g) (a ∘ b) =
    presheaf_map_comp (presheaf_tensor_map f a) (presheaf_tensor_map g b).
  Proof. apply presheaf_map_ext. intros. apply simplicial_map_ext. reflexivity. Qed.
End Presheaves.

Arguments presheaf_value {_} _ _.
Arguments presheaf_restrict {_} _ {_ _} _.
Arguments presheaf_map_at {_ _ _} _ _.
Arguments presheaf_map_natural {_ _ _} _ {_ _} _.
Arguments presheaf_map_comp {_ _ _ _} _ _.
Arguments presheaf_tensor_map {_ _ _ _ _} _ _.

Section Interval.
  Context {S : PresheafSite} (P : SimplicialPresheaf S).
  Local Abbreviation interval := (presheaf_tensor S P (standard_simplex 1)).

  Definition presheaf_interval_end_map (b : bool) : SimplicialPresheafMap S P interval.
  Proof.
    refine (Build_SimplicialPresheafMap S P interval
      (fun X => simplicial_interval_end_map (presheaf_value P X) b) _).
    intros X Y a. apply (simplicial_interval_end_natural (presheaf_restrict P a) b).
  Defined.

  Definition presheaf_interval_collapse : SimplicialPresheafMap S interval P.
  Proof.
    refine (Build_SimplicialPresheafMap S interval P
      (fun X => simplicial_first (presheaf_value P X) (standard_simplex 1)) _).
    intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_interval : @MappingInterval (simplicial_presheaf_category S) P.
  Proof.
    refine (@Build_MappingInterval (simplicial_presheaf_category S) P interval
      (presheaf_interval_end_map false) (presheaf_interval_end_map true)
      presheaf_interval_collapse _ _).
    all: apply presheaf_map_ext; intros; apply simplicial_first_pair.
  Defined.
End Interval.
