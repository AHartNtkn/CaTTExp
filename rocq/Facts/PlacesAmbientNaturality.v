(* The naturality cases depend only on transport of covariant terms and
   terms of ⋆ under the entries in their witnesses. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import DiskProjectionSubstitution NaturalityAmbient PlacesAmbientSyntax
  SourceSubstitution Substitution.
Import ListNotations.

Local Lemma equality_of_substitution f A :
  equality_of (sub_ty f A) =
  option_map (fun '(W, W') => (sub f W, sub f W')) (equality_of A).
Proof.
  induction A as [|Ss T|k g A IH x y]; [reflexivity|reflexivity|].
  destruct k, A; try reflexivity; exact IH.
Qed.

Definition sub_natural_data f D :=
  match D with
  | no_families => no_families
  | displayed_families sources d F G =>
      displayed_families (sub_args f sources) d
        (sub_motive_value f F) (sub_motive_value f G)
  end.

Lemma sub_natural_data_ext f g D :
  (forall i, f i = g i) -> sub_natural_data f D = sub_natural_data g D.
Proof.
  intros agree. destruct D as [|sources d F G]; [reflexivity|].
  assert (values : forall w, sub_motive_value f w = sub_motive_value g w).
  {
    destruct (traverse_comp (fun h i => h i) (fun h i => h i) (fun h i => h i)
      up_sub up_sub up_sub (fun h a b => forall i, sub a (h i) = b i)
      (fun _ _ _ same => same) up_sub_comp) as (_ & _ & _ & _ & _ & _ & _ & _ & comp).
    destruct traverse_identity as (_ & _ & _ & _ & _ & _ & _ & _ & identity).
    intro w. rewrite <- (identity w var (fun _ => eq_refl)) at 1.
    apply comp. exact agree.
  }
  cbn [sub_natural_data]. rewrite !values. f_equal.
  unfold sub_args. apply map_ext. intro t. now apply SourceSubstitution.sub_agree.
Qed.

Lemma motive_data_substitution f M :
  motive_data (sub_motive f M) = sub_natural_data (up_sub (tel_size (motive_tel M)) f) (motive_data M).
Proof. now destruct M. Qed.

Lemma motive_value_term_substitution f F :
  motive_value_term (sub_motive_value f F) = sub_value f (motive_value_term F).
Proof. now destruct F. Qed.

Lemma natural_families_substitution f D :
  natural_families (sub_natural_data f D) = map (substitute_fibration f) (natural_families D).
Proof.
  destruct D; [reflexivity|].
  cbn [sub_natural_data natural_families].
  now rewrite map_app, !motive_value_term_substitution, !value_families_substitution.
Qed.

Lemma motive_source_substitution f sources :
  sub f (motive_source sources) = motive_source (sub_args f sources).
Proof.
  induction sources as [|S sources IH]; [reflexivity|].
  destruct sources as [|T sources]; [reflexivity|].
  change (sub f (tensor S (motive_source (T :: sources))) =
    tensor (sub f S) (motive_source (sub_args f (T :: sources)))).
  now rewrite tensor_object_substitution, IH.
Qed.

Lemma motive_total_substitution f vis S F :
  motive_value_ok vis S F ->
  motive_total (sub f S) (sub_motive_value f F) = sub f (motive_total S F).
Proof.
  destruct F as [w|w g]; intros [term _]; cbn [motive_value_term] in term.
  - exact (Logic.proj1 (star_term_projections_substitution _ _ _ _ term f)).
  - pose proof (star_term_source_substitution _ _ _ _ term f) as source.
    destruct (star_term_projections_substitution _ _ _ _ term f) as [total projection].
    change (pull (val_total (sub_value f w)) (sub f S) (val_source (sub_value f w))
      (val_map (sub_value f w)) (sub f g) = sub f (pull (val_total w) S (val_source w) (val_map w) g)).
    rewrite source, total, projection. apply eq_sym, subst_pull_part.
Qed.

Local Lemma family_motive_type_substitution f S W W' C :
  family_motive_type S W W' C ->
  family_motive_type (sub f S) (sub f W) (sub f W') (sub_ty f C).
Proof.
  intros [ends | [equality ends]].
  - left. now rewrite equality_of_substitution, ends.
  - right. destruct (NaturalityAmbient.equality_cells_substitution f C equality) as [based equality'].
    split; [exact equality'|].
    destruct (NaturalityAmbient.substituted_map_base f C based) as [_ base].
    now rewrite base; destruct ends as [ends|ends]; rewrite ends; [left|right].
Qed.

Section DisplayedNaturalityTransport.
Hypothesis transport_star_term : forall f es w,
  star_term es [] None w ->
  star_term (substitute_entries f es) [] None
    (sub_value (up_sub (total entry_size es) f) w).
Hypothesis transport_cov : forall f es t,
  cov es [] None t ->
  cov (substitute_entries f es) [] None (sub (up_sub (total entry_size es) f) t).

Local Lemma motive_value_ambient_substitution f P S F :
  let vis := dummies (sg_mor P) ++ entries P in
  let k := sg_mor P + sg_size P in
  let vis' := dummies (sg_mor (sub_sg f P)) ++ entries (sub_sg f P) in
  motive_value_ok vis S F ->
  motive_value_ok vis' (sub (up_sub k f) S) (sub_motive_value (up_sub k f) F).
Proof.
  intros vis k vis' [term direct]. split.
  - rewrite motive_value_term_substitution.
    pose proof (transport_star_term f vis _ term) as term'.
    unfold vis in term'. rewrite NaturalityAmbient.naturality_entries_width in term'.
    change (star_term (entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P))))
      [] None (sub_value (up_sub k f) (motive_value_term F))) in term'.
    now rewrite <- NaturalityAmbient.substituted_naturality_entries in term'.
  - destruct F as [w|w g]; [|exact I].
    change (val_source (sub_value (up_sub k f) w) = sub (up_sub k f) S).
    cbn [motive_value_term] in term.
    now rewrite (star_term_source_substitution _ _ _ _ term), direct.
Qed.

Theorem displayed_natural_ambient_substitution f P C D :
  let k := sg_mor P + sg_size P in
  displayed_natural P C D ->
  displayed_natural (sub_sg f P) (sub_ty (up_sub k f) C)
    (sub_natural_data (up_sub k f) D).
Proof.
  intros k valid. destruct valid as
    [vis maps sources target|sources d F G vis g h S fixed left right signs sign_left sign_right ends].
  - pose proof (transport_cov f vis _ target) as target'.
    unfold vis in target'. rewrite NaturalityAmbient.naturality_entries_width in target'.
    change (cov (entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P)))) [] None
      (sub (up_sub k f) (snd (base_type C)))) in target'.
    rewrite <- NaturalityAmbient.substituted_naturality_entries in target'.
    cbn [sub_natural_data].
    destruct (NaturalityAmbient.substituted_map_base (up_sub k f) C maps) as [maps' base].
    apply displayed_maps; [exact maps'| |now rewrite base].
    rewrite base. cbn [fst]. rewrite NaturalityAmbient.naturality_entries_width,
      substituted_signature_mor_size, substituted_signature_entry_size.
    unfold vis in sources. rewrite NaturalityAmbient.naturality_entries_width in sources.
    apply Forall_map. eapply Forall_impl; [|exact sources].
    intros t. apply over_ctx_ambient_substitution.
  - cbn [sub_natural_data]. apply displayed_values.
    + unfold vis in fixed. rewrite NaturalityAmbient.naturality_entries_width in fixed.
      rewrite NaturalityAmbient.naturality_entries_width, substituted_signature_mor_size,
        substituted_signature_entry_size.
      unfold sub_args. apply Forall_map. eapply Forall_impl; [|exact fixed].
      intros t. apply over_ctx_ambient_substitution.
    + rewrite <- motive_source_substitution. now apply motive_value_ambient_substitution.
    + rewrite <- motive_source_substitution. now apply motive_value_ambient_substitution.
    + now rewrite !motive_value_term_substitution, !value_sign_substitution.
    + now rewrite motive_value_term_substitution, value_sign_substitution.
    + now rewrite motive_value_term_substitution, value_sign_substitution.
    + rewrite <- motive_source_substitution,
        (motive_total_substitution _ _ _ _ left), (motive_total_substitution _ _ _ _ right).
      now apply family_motive_type_substitution.
Qed.
End DisplayedNaturalityTransport.
