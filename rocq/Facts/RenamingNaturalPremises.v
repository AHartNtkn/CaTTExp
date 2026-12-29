(* The naturality inference under its protected morphism prefix. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import FamilyPremiseSubstitution PlacesAmbientNaturality
  PlacesAmbientSyntax RenamingInduction RenamingSyntax SourceSubstitution.
Import ListNotations.

Local Lemma value_at_fibration_widths P N W g fs :
  value_at P N W g fs -> Forall (fun F => length (data F) = fib_size) fs.
Proof.
  intros valid. destruct valid as [w es term fixed|w S f es term fixed];
    exact (star_term_fibration_widths es [] None w term).
Qed.

Lemma natural_fibration_widths P C fs :
  natural P C fs -> Forall (fun F => length (data F) = fib_size) fs.
Proof.
  intros valid. destruct valid as
    [C es maps sources target
    |N W W' g g' fs fs' C ends left right signs
    |N W W' g g' fs fs' C maps equal left right signs
    |N W g fs C maps equal left].
  - constructor.
  - apply Forall_app. split.
    + exact (value_at_fibration_widths P N W g fs left).
    + exact (value_at_fibration_widths P N W' g' fs' right).
  - apply Forall_app. split.
    + exact (value_at_fibration_widths P N W g fs left).
    + exact (value_at_fibration_widths P N W' g' fs' right).
  - exact (value_at_fibration_widths P N W g fs left).
Qed.

Local Lemma families_ok_local Ω fs : Forall (local_premise_in Ω) (families_ok Ω fs).
Proof.
  unfold families_ok.
  apply Forall_forall. intros J present.
  apply in_flat_map in present as (F & _ & present).
  apply in_map_iff in present as (i & <- & _). reflexivity.
Qed.

Local Lemma substitute_fibration_ext f g F :
  (forall i, f i = g i) -> substitute_fibration f F = substitute_fibration g F.
Proof.
  intro same. unfold substitute_fibration. f_equal.
  - now apply SourceSubstitution.sub_agree.
  - unfold sub_args. apply map_ext. intro t. now apply SourceSubstitution.sub_agree.
Qed.

Definition covariant_ambient_transport : Prop :=
  forall f es t, cov es [] None t ->
    cov (substitute_entries f es) [] None (sub (up_sub (total entry_size es) f) t).

Definition star_term_ambient_transport : Prop :=
  forall f es w, star_term es [] None w ->
    star_term (substitute_entries f es) [] None (sub_value (up_sub (total entry_size es) f) w).

Theorem rename_natural_at (cov_transport : covariant_ambient_transport)
    (star_transport : star_term_ambient_transport) Σ Ω P C fs :
  natural P C fs ->
  Forall (derivable Σ) (families_ok Ω fs) ->
  Forall (renaming_preserves_at Σ) (families_ok Ω fs) ->
  renaming_preserves_at Σ (j_natural Ω P C).
Proof.
  intros valid _ IH Γ Δ E F ρ shape prefix_width typed.
  set (ambient := fun i => var (up_ren (length F) ρ i)).
  set (lifted := fun i => var (up_ren (length (E ++ F)) ρ i)).
  set (target := ren_prefix ρ (E ++ F) ++ Δ).
  assert (agree : forall i, up_sub (sg_mor P + sg_size P) ambient i = lifted i).
  {
    unfold ambient, lifted. rewrite <- prefix_width, length_app.
    intro i. rewrite up_sub_ren_as_sub, up_ren_plus. reflexivity.
  }
  pose proof (natural_ambient_substitution star_transport cov_transport ambient P C fs valid) as valid'.
  assert (motive_action : sub_ty (up_sub (sg_mor P + sg_size P) ambient) C =
    ren_ty (up_ren (length (E ++ F)) ρ) C).
  { rewrite ren_ty_as_sub. now apply sub_ty_ext. }
  rewrite motive_action in valid'.
  assert (transported_families :
    map (substitute_fibration (up_sub (sg_mor P + sg_size P) ambient)) fs =
    map (substitute_fibration lifted) fs).
  { apply map_ext. intros D. now apply substitute_fibration_ext. }
  rewrite transported_families in valid'.
  eapply derive; [apply r_natural; exact valid'|].
  apply (rename_local_premises Σ Ω Γ Δ (E ++ F) ρ (families_ok Ω fs)).
  - rewrite <- app_assoc. exact shape.
  - exact typed.
  - apply families_ok_local.
  - exact IH.
  - apply families_ok_substitution. now apply (natural_fibration_widths P C).
Qed.
