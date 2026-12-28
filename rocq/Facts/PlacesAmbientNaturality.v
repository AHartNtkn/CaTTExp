(* The four naturality cases depend only on transport of covariant terms and
   terms of ⋆ under the entries in their witnesses. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient PlacesAmbientSyntax SourceSubstitution.

Local Lemma equality_of_substitution f A :
  equality_of (sub_ty f A) =
  option_map (fun '(W, W') => (sub f W, sub f W')) (equality_of A).
Proof.
  induction A as [|Ss T|k g A IH x y]; [reflexivity|reflexivity|].
  destruct k, A; try reflexivity; exact IH.
Qed.

Section NaturalityTransport.
Hypothesis transport_star_term : forall f es w,
  star_term es [] None w ->
  star_term (substitute_entries f es) [] None
    (sub_value (up_sub (total entry_size es) f) w).

Lemma value_at_ambient_substitution f P S W g fs :
  let k := sg_mor P + sg_size P in
  value_at P S W g fs ->
  value_at (sub_sg f P) (sub (up_sub k f) S) (sub (up_sub k f) W) g
    (map (substitute_fibration (up_sub k f)) fs).
Proof.
  intros k witness. destruct witness as [w es term fixed |w S f0 es term fixed].
  all: set (lifted := up_sub k f);
    assert (width : total entry_size (dummies (sg_mor P) ++ entries P) = k)
      by apply NaturalityAmbient.naturality_entries_width;
    unfold es in term, fixed;
    pose proof (transport_star_term f _ _ term) as term';
    rewrite width in term';
    change (star_term (entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P))))
      [] None (sub_value lifted w)) in term';
    rewrite <- (NaturalityAmbient.substituted_naturality_entries f P) in term';
    pose proof (star_term_source_substitution _ _ _ _ term lifted) as source;
    destruct (star_term_projections_substitution _ _ _ _ term lifted) as [total map'];
    rewrite <- (value_sign_substitution lifted w), <- (value_families_substitution lifted w).
  - rewrite <- total, <- source. apply value_itself; [exact term'|].
    rewrite source, NaturalityAmbient.naturality_entries_width, substituted_signature_mor_size,
      substituted_signature_entry_size.
    apply over_ctx_ambient_substitution. now rewrite <- width.
  - unfold pull. rewrite subst_pull_part, <- total, <- source, <- map'.
    apply value_after; [exact term'|].
    rewrite NaturalityAmbient.naturality_entries_width, substituted_signature_mor_size,
      substituted_signature_entry_size.
    apply over_ctx_ambient_substitution. now rewrite <- width.
Qed.

Hypothesis transport_cov : forall f es t,
  cov es [] None t ->
  cov (substitute_entries f es) [] None (sub (up_sub (total entry_size es) f) t).

Theorem natural_ambient_substitution f P C fs :
  let k := sg_mor P + sg_size P in
  natural P C fs ->
  natural (sub_sg f P) (sub_ty (up_sub k f) C) (map (substitute_fibration (up_sub k f)) fs).
Proof.
  intros k valid. destruct valid as
    [C es maps sources target
    |S W W' g g' fs fs' C ends left right sig
    |S W W' g g' fs fs' C maps eq left right sig
    |S W g fs C maps eq left].
  - apply natural_maps_ambient_substitution; [exact maps| |].
    + now rewrite <- NaturalityAmbient.naturality_entries_width.
    + pose proof (transport_cov f es _ target) as target'.
      unfold es in target'.
      rewrite NaturalityAmbient.naturality_entries_width in target'.
      change (cov (entries (sub_sg f (Sg (dir_of P) (dummies (sg_mor P) ++ entries P)))) [] None
        (sub (up_sub k f) (snd (base_type C)))) in target'.
      now rewrite <- (NaturalityAmbient.substituted_naturality_entries f P) in target'.
  - rewrite map_app. eapply natural_values; cycle 1.
    + exact (value_at_ambient_substitution f P S W g fs left).
    + exact (value_at_ambient_substitution f P S W' g' fs' right).
    + exact sig.
    + now rewrite equality_of_substitution, ends.
  - rewrite map_app.
    destruct (NaturalityAmbient.equality_cells_substitution (up_sub k f) C eq) as [of_maps eq'].
    eapply natural_cells; [|exact eq'| | |exact sig].
    + now rewrite base_type_substitution, maps.
    + exact (value_at_ambient_substitution f P S W g fs left).
    + exact (value_at_ambient_substitution f P S W' g' fs' right).
  - destruct (NaturalityAmbient.equality_cells_substitution (up_sub k f) C eq) as [of_maps eq'].
    eapply natural_over; [|exact eq'|].
    + now rewrite base_type_substitution, maps.
    + exact (value_at_ambient_substitution f P S W g fs left).
Qed.
End NaturalityTransport.
