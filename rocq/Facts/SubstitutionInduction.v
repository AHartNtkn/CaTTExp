(* Typed substitution and its rule induction beneath a protected prefix.
   The naturality premise protects an additional morphism telescope. *)
From Stdlib Require Import Lia List PeanoNat.
From CaTTExp.Kernel Require Import Renaming Rules.
From CaTTExp.Facts Require Import ConeSubstitution NamedTermSubstitution
  PlacesAmbientNaturality RenamingInduction RenamingSyntax SignatureContextSubstitution SourceSubstitution
  StructureSourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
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

Definition typed_term_weakening Σ : Prop :=
  forall Δ F t A,
    derivable Σ (j_ctx (F ++ Δ)) -> derivable Σ (j_tm Δ t A) ->
    derivable Σ (j_tm (F ++ Δ) (wk (length F) t) (wk_ty (length F) A)).

Lemma typed_substitution_action_extend_with Σ Γ Δ f A :
  typed_term_weakening Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (sub_ty f A)) ->
  typed_substitution_action Σ (A :: Γ) (sub_ty f A :: Δ) (up_sub 1 f).
Proof.
  intros weaken (_ & _ & images) left right.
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
      exact (weaken Δ [sub_ty f A] _ _ formed (images i B found)).
Qed.

Lemma typed_substitution_action_prefix_with Σ Γ Δ f F :
  typed_term_weakening Σ -> typed_substitution_action Σ Γ Δ f ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx f F ++ Δ)) ->
  typed_substitution_action Σ (F ++ Γ) (sub_ctx f F ++ Δ) (up_sub (length F) f).
Proof.
  intros weaken base. induction F as [|A F IH]; intros source target.
  - eapply typed_substitution_action_ext; [|exact base].
    intro i. symmetry. apply SignatureContextSubstitution.up_sub_zero.
  - cbn [app sub_ctx length] in *.
    eapply (typed_substitution_action_ext Σ _ _ (up_sub 1 (up_sub (length F) f))).
    + intro i. apply up_sub_nested.
    + apply typed_substitution_action_extend_with; [exact weaken| | |].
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

Definition substitute_under Σ Ω (P : list ty -> (nat -> tm) -> Prop) : Prop :=
  forall Γ Δ F f, Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
    P (sub_ctx f F ++ Δ) (up_sub (length F) f).

Definition substitution_preserves_at Σ J : Prop :=
  match J with
  | j_ctx Ω => substitute_under Σ Ω (fun target _ => derivable Σ (j_ctx target))
  | j_ty Ω A => substitute_under Σ Ω (fun target f => derivable Σ (j_ty target (sub_ty f A)))
  | j_tm Ω t A => substitute_under Σ Ω (fun target f => derivable Σ (j_tm target (sub f t) (sub_ty f A)))
  | j_args Ω s T => substitute_under Σ Ω
      (fun target f => derivable Σ (j_args target (sub_args f s) (sub_ctx f T)))
  | j_sub Ω s T => substitute_under Σ Ω
      (fun target f => derivable Σ (j_sub target (sub_args f s) T))
  | j_side s => derivable Σ (j_side s)
  | j_natural Ω P C D =>
      forall Γ Δ E F f, Ω = E ++ F ++ Γ ->
        length E = sg_mor P + sg_size P -> typed_substitution_action Σ Γ Δ f ->
        derivable Σ (j_natural (sub_ctx f (E ++ F) ++ Δ)
          (sub_sg (up_sub (length F) f) P)
          (sub_ty (up_sub (length (E ++ F)) f) C)
          (sub_natural_data (up_sub (length (E ++ F)) f) D))
  end.

Lemma substitute_local_premises Σ Ω Γ Δ F f ps qs :
  Ω = F ++ Γ -> typed_substitution_action Σ Γ Δ f ->
  Forall (local_premise_in Ω) ps -> Forall (substitution_preserves_at Σ) ps ->
  map (substitute_local_judgment (sub_ctx f F ++ Δ) (up_sub (length F) f)) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros shape typed local. revert qs.
  induction local as [|J ps local rest IH]; intros [|Q qs] images same;
    cbn [map] in same; try discriminate; [constructor|].
  injection same as head tail. constructor.
  - pose proof (Forall_inv images) as action.
    destruct J as [G|G A|G t A|G s T|G s T|guard|G P C D]; cbn in local, head; try contradiction.
    + subst G. injection head as <-. exact (action Γ Δ F f shape typed).
    + subst G. injection head as <-. exact (action Γ Δ F f shape typed).
    + destruct guard; cbn in local, head; try contradiction.
      injection head as <-. eapply derive; [apply r_side, substitute_gap|constructor].
      exact (derivable_side_holds _ _ action).
  - apply IH; [exact (Forall_inv_tail images)|exact tail].
Qed.

Lemma substitute_local_term_row Σ Ω t A ps :
  rule_tm Σ Ω t = Some (ps, A) ->
  Forall (local_premise_in Ω) ps -> Forall (substitution_preserves_at Σ) ps ->
  (forall target f, local_row_substitution Σ Ω target f t) ->
  substitution_preserves_at Σ (j_tm Ω t A).
Proof.
  intros rule local IH action Γ Δ F f shape typed.
  destruct (action (sub_ctx f F ++ Δ) (up_sub (length F) f) ps A rule) as (qs & row & images).
  eapply derive; [apply r_tm; exact row|].
  exact (substitute_local_premises Σ Ω Γ Δ F f ps qs shape typed local IH images).
Qed.

Lemma substitute_type_under_prefix Σ Ω T C :
  substitution_preserves_at Σ (j_ty (T ++ Ω) C) ->
  substitute_under Σ Ω (fun target f =>
    derivable Σ (j_ty (sub_ctx f T ++ target) (sub_ty (up_sub (length T) f) C))).
Proof.
  intros IH Γ Δ F f shape typed.
  pose proof (IH Γ Δ (T ++ F) f ltac:(now rewrite <- app_assoc, <- shape) typed) as image.
  change (derivable Σ (j_ty (sub_ctx f (T ++ F) ++ Δ)
    (sub_ty (up_sub (length (T ++ F)) f) C))) in image.
  rewrite sub_ctx_app, <- app_assoc, length_app in image.
  rewrite (RenamingSyntax.sub_ty_ext C _ _ (up_sub_nested f (length T) (length F))).
  exact image.
Qed.
