(* Thm 3 (spec/kernel-summary.md §1): the action of a typed substitution
   on variables, with a prefix of protected binders. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import SubstitutionJudgment TypedRenaming RenamingInduction
  RenamingSound PlacesAmbientPlacement SourceSubstitution StructureSourceSubstitution
  SignatureContextSubstitution ConeSubstitution Substitution.
Import ListNotations.

Definition typed_substitution_action Σ Γ Δ (f : nat -> tm) : Prop :=
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_ctx Δ) /\
  forall i A, nth_error Γ i = Some A ->
    derivable Σ (j_tm Δ (f i) (sub_ty f (wk_ty (S i) A))).

Lemma typed_substitution_action_ext Σ Γ Δ f g :
  (forall i, f i = g i) ->
  typed_substitution_action Σ Γ Δ f -> typed_substitution_action Σ Γ Δ g.
Proof.
  intros agree (source & target & images). split; [exact source|]. split; [exact target|].
  intros i A found. rewrite <- (agree i), <- (sub_ty_ext _ _ _ agree).
  now apply images.
Qed.

Local Lemma sub_ty_shift f k A :
  sub_ty f (wk_ty k A) = sub_ty (fun i => f (k + i)) A.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp. reflexivity.
Qed.

Local Lemma at_cons_successor t s i : at_ (t :: s) (S i) = at_ s i.
Proof. reflexivity. Qed.

Lemma typed_argument_images Σ Δ Γ s :
  derivable Σ (j_args Δ s Γ) ->
  forall i A, nth_error Γ i = Some A ->
    derivable Σ (j_tm Δ (at_ s i) (sub_ty (at_ s) (wk_ty (S i) A))).
Proof.
  revert Γ. induction s as [|t s IH]; intros [|B Γ] typed i A found.
  - now destruct i.
  - inversion typed as [? ? row _]; inversion row.
  - now destruct i.
  - apply arguments_ext_iff in typed as [tail head].
    destruct i as [|i].
    + injection found as <-. rewrite sub_ty_shift.
      change (derivable Σ (j_tm Δ t (B[^ s]))). exact head.
    + specialize (IH Γ tail i A found). rewrite sub_ty_shift in IH |- *.
      rewrite at_cons_successor. exact IH.
Qed.

Lemma complete_substitution_action Σ Γ Δ s :
  derivable Σ (j_sub Δ s Γ) -> typed_substitution_action Σ Γ Δ (at_ s).
Proof.
  intros typed. apply substitution_iff in typed as [source args].
  split; [exact source|]. split; [exact (arguments_source Σ Δ s Γ args)|].
  exact (typed_argument_images Σ Δ Γ s args).
Qed.

Lemma weaken_typed_term_aligned (slices : aligned_slice_ambient_transport) Σ Δ F t A :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Δ)) -> derivable Σ (j_tm Δ t A) ->
  derivable Σ (j_tm (F ++ Δ) (wk (length F) t) (wk_ty (length F) A)).
Proof.
  intros checked formed term.
  pose proof (derivable_renaming_aligned Σ checked slices _ term Δ (F ++ Δ) []
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Δ F formed)) as image.
  change (derivable Σ (j_tm (F ++ Δ)
    (ren (up_ren 0 (Nat.add (length F))) t)
    (ren_ty (up_ren 0 (Nat.add (length F))) A))) in image.
  assert (agree : forall i, up_ren 0 (Nat.add (length F)) i = length F + i).
  { intro i. exact (shift_lookup 0 (Nat.add (length F)) i). }
  now rewrite (ren_tm_ext _ _ agree), (ren_ty_ext _ _ agree) in image.
Qed.

Lemma typed_substitution_action_extend (slices : aligned_slice_ambient_transport) Σ Γ Δ f A :
  definitions_ok Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (sub_ty f A)) ->
  typed_substitution_action Σ (A :: Γ) (sub_ty f A :: Δ) (up_sub 1 f).
Proof.
  intros checked (_ & _ & images) left right.
  assert (formed : derivable Σ (j_ctx (sub_ty f A :: Δ))).
  { eapply derive; [apply r_ext|now repeat constructor]. }
  split.
  - eapply derive; [apply r_ext|now repeat constructor].
  - split; [exact formed|]. intros [|i] B found.
    + injection found as <-. rewrite subst_wk_ty.
      exact (variable_derivable Σ (sub_ty f A :: Δ) 0 (sub_ty f A) formed eq_refl).
    + change (nth_error Γ i = Some B) in found.
      change (derivable Σ (j_tm (sub_ty f A :: Δ) (up_sub 1 f (1 + i))
        (sub_ty (up_sub 1 f) (wk_ty (1 + S i) B)))).
      rewrite up_sub_shift, <- wk_ty_plus, subst_wk_ty.
      exact (weaken_typed_term_aligned slices Σ Δ [sub_ty f A] _ _ checked formed (images i B found)).
Qed.

Lemma typed_substitution_action_prefix (slices : aligned_slice_ambient_transport) Σ Γ Δ f F :
  definitions_ok Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx f F ++ Δ)) ->
  typed_substitution_action Σ (F ++ Γ) (sub_ctx f F ++ Δ) (up_sub (length F) f).
Proof.
  intros checked base. induction F as [|A F IH]; intros source target.
  - eapply typed_substitution_action_ext; [|exact base].
    intro i. symmetry. apply SignatureContextSubstitution.up_sub_zero.
  - cbn [app sub_ctx length] in *.
    eapply (typed_substitution_action_ext Σ _ _ (up_sub 1 (up_sub (length F) f))).
    + intro i. apply up_sub_nested.
    + apply typed_substitution_action_extend; [exact slices|exact checked| | |].
      * apply IH.
        -- exact (Presupposition.context_suffix Σ [_] _ source).
        -- exact (Presupposition.context_suffix Σ [_] _ target).
      * now apply TypedRenaming.context_head in source.
      * now apply TypedRenaming.context_head in target.
Qed.

Lemma substitute_variable_row Σ Γ Δ f i A ps :
  typed_substitution_action Σ Γ Δ f -> rule_tm Σ Γ (var i) = Some (ps, A) ->
  derivable Σ (j_tm Δ (sub f (var i)) (sub_ty f A)).
Proof.
  intros (_ & _ & images) row. cbn [rule_tm] in row.
  destruct (nth_error Γ i) as [B|] eqn:found; [|discriminate].
  injection row as _ <-. exact (images i B found).
Qed.

Theorem substitute_variable_under_prefix (slices : aligned_slice_ambient_transport) Σ Γ Δ F s i A ps :
  definitions_ok Σ -> derivable Σ (j_sub Δ s Γ) ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx (at_ s) F ++ Δ)) ->
  rule_tm Σ (F ++ Γ) (var i) = Some (ps, A) ->
  let f := up_sub (length F) (at_ s) in
  derivable Σ (j_tm (sub_ctx (at_ s) F ++ Δ) (sub f (var i)) (sub_ty f A)).
Proof.
  intros checked substitution source target row.
  eapply substitute_variable_row; [|exact row].
  apply typed_substitution_action_prefix; try assumption.
  now apply complete_substitution_action.
Qed.
