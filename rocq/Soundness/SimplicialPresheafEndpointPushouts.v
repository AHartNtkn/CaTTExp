(* The endpoint pushout in the simplicial presheaf target category is
   computed at every site object by the concrete simplicial pushout. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingEndpoints
  SimplicialSets SimplicialProducts SimplicialEndpointPushouts SimplicialEndpointFunctors
  SimplicialPresheaves SimplicialPresheafIntervalReadout.

Local Infix "∘" := simplicial_comp (at level 40, left associativity).
Local Infix "●" := presheaf_map_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.

Local Lemma assoc {A B C D} (f : SimplicialMap C D) (g : SimplicialMap B C) (h : SimplicialMap A B) :
  f ∘ (g ∘ h) = (f ∘ g) ∘ h.
Proof. exact (@mapping_comp_assoc simplicial_category A B C D f g h). Qed.

Section Endpoint.
  Context {S : PresheafSite} {A R : SimplicialPresheaf S} (i : SimplicialPresheafMap S A R).
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation disk := (fun P => interval_object (presheaf_interval P)).
  Local Abbreviation i_at := (presheaf_map_at i).
  Local Abbreviation endpoint_at := (fun T => simplicial_endpoint_pushout_object (i_at T)).

  Definition presheaf_endpoint_pushout_object : SimplicialPresheaf S.
  Proof.
    refine (Build_SimplicialPresheaf S endpoint_at
      (fun U V f => simplicial_endpoint_square_map (i_at V) (i_at U)
        (presheaf_restrict A f) (presheaf_restrict R f) (eq_sym (presheaf_map_natural i f))) _ _).
    - intros T.
      generalize (eq_sym (presheaf_map_natural i (site_identity S T))).
      rewrite !presheaf_restrict_id. apply simplicial_endpoint_square_id.
    - intros U V W f g.
      generalize (eq_sym (presheaf_map_natural i (site_compose f g))).
      rewrite !presheaf_restrict_comp. apply simplicial_endpoint_square_comp.
  Defined.

  Local Abbreviation P := presheaf_endpoint_pushout_object.

  Definition presheaf_endpoint_prescribed : Hom (disk A) P.
  Proof.
    refine (Build_SimplicialPresheafMap S (disk A) P
      (fun T => simplicial_endpoint_prescribed (i_at T)) _).
    intros U V f.
    symmetry. apply simplicial_endpoint_square_prescribed.
  Defined.

  Definition presheaf_endpoint_side (e : bool) : Hom R P.
  Proof.
    refine (Build_SimplicialPresheafMap S R P
      (fun T => simplicial_endpoint_side (i_at T) e) _).
    intros U V f.
    symmetry. apply simplicial_endpoint_square_side.
  Defined.

  Lemma presheaf_endpoint_overlap e :
    presheaf_endpoint_side e ● i = presheaf_endpoint_prescribed ● presheaf_interval_end_map A e.
  Proof. apply presheaf_map_ext. intros. apply simplicial_endpoint_overlap. Qed.

  Section Universal.
    Context {X : SimplicialPresheaf S} (a : Hom (disk A) X) (side : bool -> Hom R X)
      (agree : forall e, side e ● i = a ● presheaf_interval_end_map A e).

    Local Definition point_agree T e :
      presheaf_map_at (side e) T ∘ i_at T =
      presheaf_map_at a T ∘ simplicial_interval_end_map (presheaf_value A T) e :=
      f_equal (fun q => presheaf_map_at q T) (agree e).

    Local Definition point_assemble T : SimplicialMap (endpoint_at T) (presheaf_value X T) :=
      simplicial_endpoint_assemble (i_at T) (presheaf_map_at a T)
        (fun e => presheaf_map_at (side e) T) (point_agree T).

    Local Lemma point_assemble_prescribed T :
      point_assemble T ∘ simplicial_endpoint_prescribed (i_at T) = presheaf_map_at a T.
    Proof. apply simplicial_endpoint_assemble_prescribed. Qed.

    Local Lemma point_assemble_side T e :
      point_assemble T ∘ simplicial_endpoint_side (i_at T) e = presheaf_map_at (side e) T.
    Proof. exact (simplicial_endpoint_assemble_side (i_at T) (presheaf_map_at a T)
      (fun e => presheaf_map_at (side e) T) (point_agree T) e). Qed.

    Definition presheaf_endpoint_assemble : Hom P X.
    Proof.
      refine (Build_SimplicialPresheafMap S P X point_assemble _).
      intros U V f. apply (simplicial_endpoint_ext (i_at V)).
      - change ((point_assemble U ∘ simplicial_endpoint_square_map (i_at V) (i_at U)
          (presheaf_restrict A f) (presheaf_restrict R f) (eq_sym (presheaf_map_natural i f))) ∘
          simplicial_endpoint_prescribed (i_at V) =
          (presheaf_restrict X f ∘ point_assemble V) ∘ simplicial_endpoint_prescribed (i_at V)).
        rewrite <- !assoc, simplicial_endpoint_square_prescribed, point_assemble_prescribed.
        rewrite assoc, point_assemble_prescribed.
        apply (presheaf_map_natural a f).
      - intros e. change ((point_assemble U ∘ simplicial_endpoint_square_map (i_at V) (i_at U)
          (presheaf_restrict A f) (presheaf_restrict R f) (eq_sym (presheaf_map_natural i f))) ∘
          simplicial_endpoint_side (i_at V) e =
          (presheaf_restrict X f ∘ point_assemble V) ∘ simplicial_endpoint_side (i_at V) e).
        rewrite <- !assoc, simplicial_endpoint_square_side, point_assemble_side.
        rewrite assoc, point_assemble_side.
        apply (presheaf_map_natural (side e) f).
    Defined.

    Lemma presheaf_endpoint_assemble_prescribed :
      presheaf_endpoint_assemble ● presheaf_endpoint_prescribed = a.
    Proof. apply presheaf_map_ext. intros. apply point_assemble_prescribed. Qed.

    Lemma presheaf_endpoint_assemble_side e :
      presheaf_endpoint_assemble ● presheaf_endpoint_side e = side e.
    Proof. apply presheaf_map_ext. intros. apply point_assemble_side. Qed.
  End Universal.

  Lemma presheaf_endpoint_ext {X} (f g : Hom P X)
    (same_prescribed : f ● presheaf_endpoint_prescribed = g ● presheaf_endpoint_prescribed)
    (same_side : forall e, f ● presheaf_endpoint_side e = g ● presheaf_endpoint_side e) : f = g.
  Proof.
    apply presheaf_map_ext. intros T. apply (simplicial_endpoint_ext (i_at T)).
    - exact (f_equal (fun q => presheaf_map_at q T) same_prescribed).
    - intros e. exact (f_equal (fun q => presheaf_map_at q T) (same_side e)).
  Qed.

  Local Definition choose_side {X} (s t : Hom R X) (e : bool) := if e then t else s.
  Local Lemma choose_side_agrees {X} (a : Hom (disk A) X) (s t : Hom R X)
    (hs : s ● i = a ● presheaf_interval_end_map A false)
    (ht : t ● i = a ● presheaf_interval_end_map A true) e :
    choose_side s t e ● i = a ● presheaf_interval_end_map A e.
  Proof. now destruct e. Qed.

  Definition presheaf_endpoint_pushout : @EndpointPushout C A R (presheaf_interval A) i.
  Proof.
    refine (@Build_EndpointPushout C A R (presheaf_interval A) i
      P presheaf_endpoint_prescribed (presheaf_endpoint_side false) (presheaf_endpoint_side true)
      (presheaf_endpoint_overlap false) (presheaf_endpoint_overlap true)
      (fun X a s t hs ht => presheaf_endpoint_assemble a (choose_side s t)
        (choose_side_agrees a s t hs ht)) _ _ _ _).
    - intros. apply presheaf_endpoint_assemble_prescribed.
    - intros X a s t hs ht.
      exact (presheaf_endpoint_assemble_side a (choose_side s t) (choose_side_agrees a s t hs ht) false).
    - intros X a s t hs ht.
      exact (presheaf_endpoint_assemble_side a (choose_side s t) (choose_side_agrees a s t hs ht) true).
    - intros X a b same start finish. apply presheaf_endpoint_ext; [exact same|].
      intros e. now destruct e.
  Defined.
End Endpoint.

Section EndpointProduct.
  Context {S : PresheafSite} {A R : SimplicialPresheaf S} (i : SimplicialPresheafMap S A R).
  Local Abbreviation C := (simplicial_presheaf_category S).

  Lemma presheaf_interval_end_natural e :
    presheaf_interval_end_map R e ● i = presheaf_interval_map i ● presheaf_interval_end_map A e.
  Proof. apply presheaf_map_ext. intros. apply simplicial_interval_end_natural. Qed.

  Definition presheaf_endpoint_product :=
    @endpoint_pushout_product C A R (presheaf_interval A) (presheaf_interval R) i
      (presheaf_interval_map i) (presheaf_interval_end_natural false)
      (presheaf_interval_end_natural true) (presheaf_endpoint_pushout i).

  Lemma presheaf_endpoint_product_at T :
    presheaf_map_at presheaf_endpoint_product T =
    simplicial_endpoint_pushout_map (presheaf_map_at i T).
  Proof. apply simplicial_map_ext. intros n [[x u] | [[] y]]; reflexivity. Qed.
End EndpointProduct.

Definition presheaf_cofibration {S : PresheafSite} {A R : SimplicialPresheaf S}
  (i : SimplicialPresheafMap S A R) : Prop :=
  forall T n (x y : simplices (presheaf_value A T) n),
    simplicial_at (presheaf_map_at i T) n x = simplicial_at (presheaf_map_at i T) n y -> x = y.

Theorem presheaf_endpoint_product_cofibration {S : PresheafSite} {A R : SimplicialPresheaf S}
  (i : SimplicialPresheafMap S A R) :
  presheaf_cofibration i -> presheaf_cofibration (presheaf_endpoint_product i).
Proof.
  intros cof T. rewrite presheaf_endpoint_product_at.
  exact (simplicial_endpoint_pushout_levelwise_injective (presheaf_map_at i T) (cof T)).
Qed.
