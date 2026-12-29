(* Formation of the parameter telescope of the two image symbols. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CoreFormation EqualityTelescopeFormation
  ObjectArrowTyping PlacesAmbientSyntax PullbackFormation RenamingSyntax ResidualFormation
  SourceSubstitution StructurePairSubstitution TypedRenaming.
Import ListNotations.

Local Abbreviation v := var.

Local Definition image_parameter_map L G := maps [G] (core L).
Local Definition image_parameter_pull L G g := pull G G (core L) g g.
Local Definition image_parameter_inverse L G g := Inv1 G (image_parameter_pull L G g).
Local Definition image_parameter_comparison L G g c :=
  Inv2 G (image_parameter_pull L G g) (diagonal G (core L) g) c.

Local Lemma image_parameter_map_substitution f L G :
  sub_ty f (image_parameter_map L G) = image_parameter_map (sub f L) (sub f G).
Proof.
  change (maps [sub f G] (sub f (core L)) = image_parameter_map (sub f L) (sub f G)).
  now rewrite core_ambient_substitution.
Qed.

Local Lemma image_parameter_inverse_substitution f L G g :
  sub_ty f (image_parameter_inverse L G g) =
  image_parameter_inverse (sub f L) (sub f G) (sub f g).
Proof.
  unfold image_parameter_inverse, image_parameter_pull.
  now rewrite inv1_substitution, pull_substitution, core_ambient_substitution.
Qed.

Local Lemma image_parameter_comparison_substitution f L G g c :
  sub_ty f (image_parameter_comparison L G g c) =
  image_parameter_comparison (sub f L) (sub f G) (sub f g) (sub f c).
Proof.
  unfold image_parameter_comparison, image_parameter_pull.
  now rewrite inv2_substitution, pull_substitution, diagonal_substitution, !core_ambient_substitution.
Qed.

Local Definition image_arity_after_map := [image_parameter_map (v 1) (v 0); star; star].
Local Definition image_arity_after_inverse := image_parameter_inverse (v 2) (v 1) (v 0) :: image_arity_after_map.
Local Definition image_arity := image_parameter_comparison (v 3) (v 2) (v 1) (v 0) :: image_arity_after_inverse.

Local Lemma lowered_image_arity :
  [lower_ty 4 (image_parameter_comparison (v 0) (v 1) (v 2) (v 3));
   lower_ty 3 (image_parameter_inverse (v 0) (v 1) (v 2));
   lower_ty 2 (image_parameter_map (v 0) (v 1)); star; star] = image_arity.
Proof.
  unfold image_arity, image_arity_after_inverse, image_arity_after_map, lower_ty.
  now rewrite !ren_ty_as_sub, image_parameter_comparison_substitution,
    image_parameter_inverse_substitution, image_parameter_map_substitution.
Qed.

Lemma image_symbol_arities_agree :
  fst (kernel_symbol 4) = fst (kernel_symbol 5).
Proof. reflexivity. Qed.

Local Lemma image_arity_shape : fst (kernel_symbol 4) = image_arity.
Proof. exact lowered_image_arity. Qed.

Section Arity.
Context (Σ : list opaque) (checked : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).

Local Lemma image_two_object_context : holds (j_ctx [star;star]).
Proof.
  do 2 (apply reflexivity_context_extend; eapply derive; [apply r_star|constructor; [|constructor]]).
  eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma image_parameter_map_formed : holds (j_ctx image_arity_after_map).
Proof.
  apply reflexivity_context_extend, maps_formation_iff.
  split; [exact image_two_object_context|]. split.
  - apply (core_typed Σ checked _ _). exact (variable_derivable Σ _ 1 star image_two_object_context eq_refl).
  - constructor; [exact (variable_derivable Σ _ 0 star image_two_object_context eq_refl)|constructor].
Qed.

Local Lemma image_parameter_inverse_formed : holds (j_ctx image_arity_after_inverse).
Proof.
  pose proof (variable_derivable Σ _ 2 star image_parameter_map_formed eq_refl) as L_typed.
  pose proof (variable_derivable Σ _ 1 star image_parameter_map_formed eq_refl) as G_typed.
  pose proof (core_typed Σ checked _ _ L_typed) as base_typed.
  pose proof (variable_derivable Σ _ 0 (image_parameter_map (v 1) (v 0))
    image_parameter_map_formed eq_refl) as g_typed.
  unfold wk_ty in g_typed. rewrite ren_ty_as_sub, image_parameter_map_substitution in g_typed.
  change (holds (j_tm image_arity_after_map (v 0) (maps [v 1] (core (v 2))))) in g_typed.
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - eapply derive; [apply r_star|now constructor; [exact image_parameter_map_formed|constructor]].
  - exact G_typed.
  - exact (pull_typed Σ _ _ _ _ _ _ checked G_typed G_typed base_typed g_typed g_typed).
Qed.

Local Lemma image_parameter_comparison_formed : holds (j_ctx image_arity).
Proof.
  pose proof (variable_derivable Σ _ 3 star image_parameter_inverse_formed eq_refl) as L_typed.
  pose proof (variable_derivable Σ _ 2 star image_parameter_inverse_formed eq_refl) as G_typed.
  pose proof (core_typed Σ checked _ _ L_typed) as base_typed.
  pose proof (variable_derivable Σ _ 1 (image_parameter_map (v 1) (v 0))
    image_parameter_inverse_formed eq_refl) as g_typed.
  unfold wk_ty in g_typed. rewrite ren_ty_as_sub, image_parameter_map_substitution in g_typed.
  change (holds (j_tm image_arity_after_inverse (v 1) (maps [v 2] (core (v 3))))) in g_typed.
  pose proof (variable_derivable Σ _ 0 (image_parameter_inverse (v 2) (v 1) (v 0))
    image_parameter_inverse_formed eq_refl) as c_typed.
  unfold wk_ty in c_typed. rewrite ren_ty_as_sub, image_parameter_inverse_substitution in c_typed.
  pose proof (pull_typed Σ _ _ _ _ _ _ checked G_typed G_typed base_typed g_typed g_typed) as D_typed.
  pose proof (diagonal_typed Σ _ _ _ _ checked G_typed base_typed g_typed) as diag_typed.
  pose proof (object_arrow_typed Σ _ _ _ _ G_typed D_typed c_typed) as inverse_typed.
  apply reflexivity_context_extend, equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact image_parameter_inverse_formed|].
    split; [exact D_typed|now constructor].
  - exact inverse_typed.
  - exact diag_typed.
Qed.

Theorem image_arity_formed : holds (j_ctx (fst (kernel_symbol 4))).
Proof. rewrite image_arity_shape. exact image_parameter_comparison_formed.
Qed.
Theorem image_parameters_typed :
  let Γ := fst (kernel_symbol 4) in
  holds (j_tm Γ (v 4) star) /\
  holds (j_tm Γ (v 3) star) /\
  holds (j_tm Γ (v 2) (maps [v 3] (core (v 4)))).
Proof.
  cbn zeta. rewrite image_arity_shape.
  split; [exact (variable_derivable Σ _ 4 star image_parameter_comparison_formed eq_refl)|].
  split; [exact (variable_derivable Σ _ 3 star image_parameter_comparison_formed eq_refl)|].
  pose proof (variable_derivable Σ _ 2 (image_parameter_map (v 1) (v 0))
    image_parameter_comparison_formed eq_refl) as g_typed.
  unfold wk_ty in g_typed. now rewrite ren_ty_as_sub, image_parameter_map_substitution in g_typed.
Qed.
End Arity.
