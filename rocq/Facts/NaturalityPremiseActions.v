(* Ambient action on the naturality inference beneath its protected morphism telescope. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Renaming Rules.
From CaTTExp.Facts Require Import FibrationSubstitution PlacesAmbientNaturality
  PlacesAmbientPlacement PlacesAmbientSyntax RenamingInduction RenamingSyntax
  NamedTermSubstitution SourceSubstitution StructureSourceSubstitution SubstitutionInduction.
Import ListNotations.

Lemma displayed_natural_fibration_widths P C D :
  displayed_natural P C D ->
  Forall (fun F => length (data F) = fib_size) (natural_families D).
Proof.
  intros valid. destruct valid as
    [vis maps sources target | sources d F G vis g h S fixed [left _] [right _] signs sign_left sign_right ends].
  - constructor.
  - cbn [natural_families]. apply Forall_app. split;
      now apply star_term_fibration_widths with (vis := vis) (hid := []) (bz := None).
Qed.

Lemma natural_data_ok_local Ω D :
  Forall (local_premise_in Ω) (natural_data_ok Ω D).
Proof.
  unfold natural_data_ok. apply Forall_app. split; [apply families_ok_local|].
  destruct D as [|sources d F G]; [constructor|].
  apply Forall_app. split; [|repeat constructor].
  rewrite Forall_map. apply Forall_forall. intros t _. reflexivity.
Qed.

Lemma natural_data_ok_substitution Ω Δ f P C D :
  displayed_natural P C D ->
  map (substitute_local_judgment Δ f) (natural_data_ok Ω D) =
  map Some (natural_data_ok Δ (sub_natural_data f D)).
Proof.
  intros valid. unfold natural_data_ok at 1 2.
  rewrite !map_app, natural_families_substitution, families_ok_substitution
    by exact (displayed_natural_fibration_widths P C D valid).
  f_equal. destruct valid as
    [vis maps sources target | sources d F G vis g h S fixed left right signs sign_left sign_right ends].
  - reflexivity.
  - cbn [sub_natural_data]. rewrite !map_app. f_equal.
    + unfold sub_args. now rewrite !map_map.
    + cbn [map substitute_local_judgment].
      rewrite <- motive_source_substitution.
      unfold S in left, right.
      now rewrite (motive_total_substitution f _ _ _ left), (motive_total_substitution f _ _ _ right).
Qed.

Theorem rename_natural_aligned Σ Ω P C D :
  displayed_natural P C D ->
  Forall (derivable Σ) (natural_data_ok Ω D) ->
  Forall (renaming_preserves_at Σ) (natural_data_ok Ω D) ->
  renaming_preserves_at Σ (j_natural Ω P C D).
Proof.
  intros valid _ IH Γ Δ E F ρ shape prefix_width typed.
  destruct covariance_and_star_terms_ambient as [covariance star_terms].
  set (ambient := fun i => var (up_ren (length F) ρ i)).
  set (lifted := fun i => var (up_ren (length (E ++ F)) ρ i)).
  assert (agree : forall i, up_sub (sg_mor P + sg_size P) ambient i = lifted i).
  {
    unfold ambient, lifted. rewrite <- prefix_width, length_app.
    intro i. rewrite up_sub_ren_as_sub, up_ren_plus. reflexivity.
  }
  pose proof (displayed_natural_ambient_substitution star_terms covariance ambient P C D valid) as image.
  rewrite (sub_ty_ext C _ _ agree), (sub_natural_data_ext _ _ D agree) in image.
  unfold lifted in image. rewrite <- ren_ty_as_sub in image.
  eapply derive; [apply r_natural; exact image|].
  apply (rename_local_premises Σ Ω Γ Δ (E ++ F) ρ (natural_data_ok Ω D)).
  - now rewrite <- app_assoc.
  - exact typed.
  - apply natural_data_ok_local.
  - exact IH.
  - now apply (natural_data_ok_substitution _ _ _ P C).
Qed.

Theorem substitute_natural_aligned Σ Ω P C D :
  displayed_natural P C D ->
  Forall (derivable Σ) (natural_data_ok Ω D) ->
  Forall (substitution_preserves_at Σ) (natural_data_ok Ω D) ->
  substitution_preserves_at Σ (j_natural Ω P C D).
Proof.
  intros valid _ IH Γ Δ E F f shape prefix_width typed.
  destruct covariance_and_star_terms_ambient as [covariance star_terms].
  set (ambient := up_sub (length F) f).
  set (lifted := up_sub (length (E ++ F)) f).
  assert (agree : forall i, up_sub (sg_mor P + sg_size P) ambient i = lifted i).
  { intros i. unfold ambient, lifted. rewrite <- prefix_width, length_app. apply up_sub_nested. }
  pose proof (displayed_natural_ambient_substitution star_terms covariance ambient P C D valid) as image.
  rewrite (sub_ty_ext C _ _ agree), (sub_natural_data_ext _ _ D agree) in image.
  eapply derive; [apply r_natural; exact image|].
  apply (substitute_local_premises Σ Ω Γ Δ (E ++ F) f (natural_data_ok Ω D)).
  - now rewrite <- app_assoc.
  - exact typed.
  - apply natural_data_ok_local.
  - exact IH.
  - now apply (natural_data_ok_substitution _ _ _ P C).
Qed.
