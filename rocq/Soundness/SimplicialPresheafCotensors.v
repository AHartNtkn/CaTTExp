(* The objectwise cotensor makes tensoring by a probe preserve
   universally specified pushout cocones. *)
From CaTTExp.Soundness Require Import SimplicialSets SimplicialProducts SimplicialExponential
  SimplicialPresheaves.

Section Cotensor.
  Context {S : PresheafSite}.
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation tensor := (presheaf_tensor S).
  Local Abbreviation id := (presheaf_map_id S).

  Definition presheaf_cotensor (X : SimplicialPresheaf S) (K : SimplicialSet) : SimplicialPresheaf S.
  Proof.
    refine (Build_SimplicialPresheaf S (fun T => simplicial_exponential K (presheaf_value X T))
      (fun _ _ a => simplicial_exponential_map K (presheaf_restrict X a)) _ _).
    - intros. rewrite presheaf_restrict_id. apply simplicial_map_ext.
      intros. apply simplicial_map_ext. reflexivity.
    - intros. rewrite presheaf_restrict_comp. apply simplicial_map_ext.
      intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_cotensor_read {A X K} (f : Hom (tensor A K) X) :
    Hom A (presheaf_cotensor X K).
  Proof.
    refine (Build_SimplicialPresheafMap S A (presheaf_cotensor X K)
      (fun T => simplicial_exponential_read (presheaf_map_at f T)) _).
    intros T U a. apply simplicial_map_ext. intros n x. apply simplicial_map_ext. intros m [g k].
    pose proof (f_equal (fun h : SimplicialMap (presheaf_value (tensor A K) U) (presheaf_value X T) =>
      simplicial_at h m (simplex_restrict (presheaf_value A U) g x, k))
      (presheaf_map_natural f a)) as natural.
    cbn in natural |- *. rewrite (simplicial_natural (presheaf_restrict A a) g x) in natural. exact natural.
  Defined.

  Definition presheaf_cotensor_write {A X K} (f : Hom A (presheaf_cotensor X K)) :
    Hom (tensor A K) X.
  Proof.
    refine (Build_SimplicialPresheafMap S (tensor A K) X
      (fun T => simplicial_exponential_write (presheaf_map_at f T)) _).
    intros T U a. apply simplicial_map_ext. intros n [x k].
    pose proof (f_equal (fun h : SimplicialMap (presheaf_value A U)
        (presheaf_value (presheaf_cotensor X K) T) =>
        simplicial_at (simplicial_at h n x) n (simplex_id n, k))
      (presheaf_map_natural f a)) as natural.
    exact natural.
  Defined.

  Lemma presheaf_cotensor_write_read {A X K} (f : Hom (tensor A K) X) :
    presheaf_cotensor_write (presheaf_cotensor_read f) = f.
  Proof. apply presheaf_map_ext. intros. apply simplicial_exponential_write_read. Qed.

  Lemma presheaf_cotensor_read_write {A X K} (f : Hom A (presheaf_cotensor X K)) :
    presheaf_cotensor_read (presheaf_cotensor_write f) = f.
  Proof. apply presheaf_map_ext. intros. apply simplicial_exponential_read_write. Qed.

  Lemma presheaf_cotensor_read_injective {A X K} (f g : Hom (tensor A K) X) :
    presheaf_cotensor_read f = presheaf_cotensor_read g -> f = g.
  Proof.
    intros equal. apply (f_equal presheaf_cotensor_write) in equal.
    now rewrite !presheaf_cotensor_write_read in equal.
  Qed.

  Lemma presheaf_cotensor_read_precompose {A B X K} (i : Hom A B) (f : Hom (tensor B K) X) :
    presheaf_cotensor_read (presheaf_map_comp f (presheaf_tensor_map i (simplicial_id K))) =
      presheaf_map_comp (presheaf_cotensor_read f) i.
  Proof.
    apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros n x.
    apply simplicial_map_ext. intros m [g k]. cbn. now rewrite simplicial_natural.
  Qed.
End Cotensor.
