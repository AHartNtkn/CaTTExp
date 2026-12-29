(* Read the eight declarations of the image signature without evaluating its
   comparison witness when reducing the surrounding signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowsOverFormation FiniteSubstitution ImageDeclarationTypes
  ImageOmegaSubstitution ImageOperationSubstitution RenamingSyntax.
Import ListNotations.
Local Abbreviation v := var.

Local Definition image_raw_signature :=
  Sg First (fold_left (fun prior e =>
    record prior (lower_entry (3 + total entry_size prior) e) :: prior)
    ([carrier; proj (v 1)] ++ full_entries (v 1) 3 5 ++
      [op_ (maps [v 0] (v 3)); over (v 2)]) []).

Local Lemma raw_image_signature : Img_sg (v 2) (v 1) (v 0) = image_raw_signature.
Proof.
  pose proof (finite_tm_identity 3 (gen image_raw_signature 0)
    ImageOperationSubstitution.image_signature_template_scope) as same.
  exact (f_equal (fun t => match t with gen P _ => P | _ => top_sg end) same).
Qed.

Definition image_last_comparison :=
  eqT (maps [v 9] (v 8)) (thenm (v 9) (v 6) (v 8) (v 0) (v 5)) (v 7).

Definition image_declarations : list ty :=
  [image_last_comparison; maps [v 8] (v 5);
   image_comparison_over (v 4) (v 6) (v 3) (v 2) (v 1) (v 0);
   image_lifting_comparison (v 3) (v 5) (v 2) (v 1);
   image_arrow_over (v 2) (v 4) (v 1) (v 0);
   image_lifting_arrow (v 1) (v 3) (v 0);
   maps [v 0] (v 2); star].

Local Lemma lower_image_arrow :
  lower_ty 5 (image_lifting_arrow (v 3) (v 1) (v 4)) =
  image_lifting_arrow (v 1) (v 3) (v 0).
Proof. unfold lower_ty. now rewrite ren_ty_as_sub, image_lifting_arrow_substitution. Qed.

Local Lemma lower_image_arrow_over :
  lower 6 (gen (arrows_over (v 3) (v 1) (v 4)) 3) =
  gen (arrows_over (v 2) (v 4) (v 1)) 3.
Proof.
  unfold lower. rewrite ren_tm_as_sub.
  change (gen (sub_sg (fun n => v (6 - 1 - n)) (arrows_over (v 3) (v 1) (v 4))) 3 =
    gen (arrows_over (v 2) (v 4) (v 1)) 3).
  now rewrite arrows_over_substitution.
Qed.

Local Lemma lower_image_comparison :
  lower_ty 7 (image_lifting_comparison (v 3) (v 1) (v 4) (v 5)) =
  image_lifting_comparison (v 3) (v 5) (v 2) (v 1).
Proof. unfold lower_ty. now rewrite ren_ty_as_sub, image_lifting_comparison_substitution. Qed.

Local Lemma lower_image_comparison_over :
  lower 8 (full_omega (v 3) (v 1) (v 4) (v 5) (v 6)) =
  full_omega (v 4) (v 6) (v 3) (v 2) (v 1).
Proof. unfold lower. now rewrite ren_tm_as_sub, full_omega_substitution. Qed.

Local Definition early_entry := [proj (v 2);carrier].
Local Definition with_arrow D := record early_entry (field D []) :: early_entry.
Local Definition with_arrow_over D g := over g :: with_arrow D.
Local Definition with_comparison D g E := record (with_arrow_over D g) (field E []) :: with_arrow_over D g.
Local Definition with_comparison_over D g E w := over w :: with_comparison D g E.
Local Definition with_image_map D g E w :=
  record (with_comparison_over D g E w) (field (maps [v 8] (v 5)) []) :: with_comparison_over D g E w.

Local Lemma image_entries_normalized :
  entries image_raw_signature = over (v 7) ::
    with_image_map (image_lifting_arrow (v 1) (v 3) (v 0))
      (gen (arrows_over (v 2) (v 4) (v 1)) 3)
      (image_lifting_comparison (v 3) (v 5) (v 2) (v 1))
      (full_omega (v 4) (v 6) (v 3) (v 2) (v 1)).
Proof.
  change (over (v 7) ::
    with_image_map
      (lower_ty 5 (image_lifting_arrow (v 3) (v 1) (v 4)))
      (lower 6 (gen (arrows_over (v 3) (v 1) (v 4)) 3))
      (lower_ty 7 (image_lifting_comparison (v 3) (v 1) (v 4) (v 5)))
      (lower 8 (full_omega (v 3) (v 1) (v 4) (v 5) (v 6))) =
    over (v 7) :: with_image_map (image_lifting_arrow (v 1) (v 3) (v 0))
      (gen (arrows_over (v 2) (v 4) (v 1)) 3)
      (image_lifting_comparison (v 3) (v 5) (v 2) (v 1))
      (full_omega (v 4) (v 6) (v 3) (v 2) (v 1))).
  now rewrite lower_image_arrow, lower_image_arrow_over, lower_image_comparison, lower_image_comparison_over.
Qed.

Local Lemma weaken_image_arrow X L p :
  wk_ty 1 (image_lifting_arrow X L p) =
  image_lifting_arrow (wk 1 X) (wk 1 L) (wk 1 p).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, image_lifting_arrow_substitution.
  now rewrite <- !SourceSubstitution.wk_as_sub.
Qed.

Local Lemma weaken_image_comparison X L p d :
  wk_ty 1 (image_lifting_comparison X L p d) =
  image_lifting_comparison (wk 1 X) (wk 1 L) (wk 1 p) (wk 1 d).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, image_lifting_comparison_substitution.
  now rewrite <- !SourceSubstitution.wk_as_sub.
Qed.

Theorem image_declarations_shape :
  sg_ctx (entries (Img_sg (v 2) (v 1) (v 0))) = image_declarations.
Proof.
  rewrite raw_image_signature, image_entries_normalized.
  set (D := image_lifting_arrow (v 1) (v 3) (v 0)).
  set (E := image_lifting_comparison (v 3) (v 5) (v 2) (v 1)).
  set (g := gen (arrows_over (v 2) (v 4) (v 1)) 3).
  set (w := full_omega (v 4) (v 6) (v 3) (v 2) (v 1)).
  change ([image_last_comparison; maps [v 8] (v 5);
    eqT (ty_of (hom_of (postc (Cel (view (wk_ty 1 E)) (v 0)) (v 6) (v 3))))
      (term (postc (Cel (view (wk_ty 1 E)) (v 0)) (v 6) (v 3))) w;
    E;
    eqT (ty_of (hom_of (postc (Cel (view (wk_ty 1 D)) (v 0)) (v 4) (v 1))))
      (term (postc (Cel (view (wk_ty 1 D)) (v 0)) (v 4) (v 1))) g;
    D; maps [v 0] (v 2); star] = image_declarations).
  unfold D, E. now rewrite weaken_image_arrow, weaken_image_comparison.
Qed.

Lemma image_generators_count : sg_size (Img_sg (v 2) (v 1) (v 0)) = 8.
Proof. unfold sg_size. rewrite raw_image_signature, image_entries_normalized. reflexivity. Qed.

Local Definition no_extra_image_premises e : Prop :=
  match e with carrier | proj _ | field _ _ | over _ => True | _ => False end.

Local Lemma no_extra_entry_premises Γ es :
  Forall no_extra_image_premises es -> entry_premises Γ es = [].
Proof.
  induction 1 as [|e es plain remainder IH]; [reflexivity|].
  destruct e; try contradiction; exact IH.
Qed.

Lemma image_template_entry_premises_empty Γ :
  entry_premises Γ (entries (Img_sg (v 2) (v 1) (v 0))) = [].
Proof.
  apply no_extra_entry_premises.
  rewrite raw_image_signature, image_entries_normalized. repeat constructor.
Qed.
