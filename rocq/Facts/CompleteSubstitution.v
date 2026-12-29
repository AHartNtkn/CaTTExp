(* Substitution under a relative prefix and by complete argument lists. *)
From Stdlib Require Import List.
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NaturalityPremiseActions PlacesAmbientPlacement RenamingSound
  RenamingSyntax SignatureContextSubstitution SignatureInversePremises
  SignaturePlacedContextSubstitution SignatureTermActions SourceSubstitution
  StructureSourceSubstitution SubstitutionContractions SubstitutionInduction
  SubstitutionInductionRows SignatureContractionActions TypedSignaturePremises.
Import ListNotations.

Theorem derivable_substitution_induction Σ :
  definitions_ok Σ -> remaining_substitution_steps Σ ->
  forall J, derivable Σ J -> substitution_preserves_at Σ J.
Proof.
  intros checked. apply derivable_substitution_induction_with; [|exact checked].
  intros Δ F t A. exact (weaken_typed_term_aligned Σ Δ F t A checked).
Qed.

Theorem derivable_substitution_aligned Σ :
  definitions_ok Σ -> forall J, derivable Σ J -> substitution_preserves_at Σ J.
Proof.
  intros checked. apply (derivable_substitution_induction Σ checked). constructor.
  - intros Ω E C p e A ps. apply substitute_con_with. now apply substitute_contraction_action_aligned.
  - intros Ω E C p A ps. apply substitute_conb_with. now apply substitute_contraction_action_aligned.
  - intros Ω P i A ps. now apply substitute_generator_aligned.
  - intros Ω P s i A ps. now apply substitute_lift_aligned.
  - intros Ω P C D. now apply substitute_natural_aligned.
Qed.

Definition signature_over_substitution Σ : Prop :=
  forall Γ Δ F f d es,
    typed_substitution_action Σ Γ Δ f ->
    signature_over Σ (F ++ Γ) d es ->
    let lifted := up_sub (length F) f in
    signature_over Σ (sub_ctx f F ++ Δ) d
      (entries (sub_sg lifted (Sg d es))).

Definition multimap_over_substitution Σ : Prop :=
  forall Γ Δ F f t Xs Z,
    typed_substitution_action Σ Γ Δ f ->
    multimap_over Σ (F ++ Γ) t Xs Z ->
    let lifted := up_sub (length F) f in
    multimap_over Σ (sub_ctx f F ++ Δ) (sub lifted t) (sub_args lifted Xs) (sub lifted Z).

Section Aligned.
Context (Σ : list opaque) (checked : definitions_ok Σ).

Theorem substitute_telescope_contracts_aligned : telescope_contracts_substitution Σ.
Proof.
  apply substitute_telescope_contracts_with.
  - exact (derivable_substitution_aligned Σ checked).
  - exact (substitute_contraction_input_aligned Σ checked).
Qed.

Theorem substitute_signature_over_aligned : signature_over_substitution Σ.
Proof.
  intros Γ Δ F f d es typed signature lifted.
  destruct signature as [es placed premises].
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { unfold first_or_last in placed. now inversion placed. }
  pose proof (placed_signature_context_action lifted d _ [] [] None es entries_ok) as context.
  pose proof (signature_entry_action_from_checked_entries lifted d _ [] [] None es entries_ok) as entry.
  assert (IH : Forall (substitution_preserves_at Σ) (sg_ok (F ++ Γ) (Sg d es))).
  { eapply Forall_impl; [exact (derivable_substitution_aligned Σ checked)|exact premises]. }
  constructor.
  - change (first_or_last (sub_sg lifted (Sg d es))). now apply first_or_last_ambient_substitution.
  - exact (substitute_signature_ok Σ (F ++ Γ) Γ Δ F f d es eq_refl typed context entry IH).
Qed.

Theorem substitute_multimap_over_aligned : multimap_over_substitution Σ.
Proof.
  intros Γ Δ F f t Xs Z typed judgment lifted.
  exact (derivable_substitution_aligned Σ checked
    (j_tm (F ++ Γ) t (maps Xs Z)) judgment Γ Δ F f eq_refl typed).
Qed.
End Aligned.

Theorem substitute_context_indexed_judgments_aligned Σ :
  definitions_ok Σ ->
  ((forall J, derivable Σ J -> substitution_preserves_at Σ J) /\
   telescope_contracts_substitution Σ /\ signature_over_substitution Σ /\ multimap_over_substitution Σ).
Proof.
  intros checked.
  split; [exact (derivable_substitution_aligned Σ checked)|].
  split; [exact (substitute_telescope_contracts_aligned Σ checked)|].
  split; [exact (substitute_signature_over_aligned Σ checked)|].
  exact (substitute_multimap_over_aligned Σ checked).
Qed.

Local Lemma sub_arguments_ext s f g : (forall i, f i = g i) -> sub_args f s = sub_args g s.
Proof. intros agreement. apply map_ext. intro t. now apply SourceSubstitution.sub_agree. Qed.

Local Lemma sub_telescope_ext E f g : (forall i, f i = g i) -> sub_tel f E = sub_tel g E.
Proof.
  intros agreement. exact (f_equal (fun t => match t with conb E' _ _ => motive_tel E' | _ => E end)
    (SourceSubstitution.sub_agree (conb E star (var 0)) f g agreement)).
Qed.

Local Lemma sub_signature_ext P f g : (forall i, f i = g i) -> sub_sg f P = sub_sg g P.
Proof.
  intros agreement. exact (f_equal (fun t => match t with gen P' _ => P' | _ => P end)
    (SourceSubstitution.sub_agree (gen P 0) f g agreement)).
Qed.

Local Lemma sub_context_ext T f g : (forall i, f i = g i) -> sub_ctx f T = sub_ctx g T.
Proof.
  intros agreement. induction T as [|A T IH]; [reflexivity|].
  cbn [sub_ctx]. rewrite IH. f_equal. apply sub_ty_ext.
  intro i. unfold up_sub. now rewrite agreement.
Qed.

Section Complete.
Context (Σ : list opaque) (checked : definitions_ok Σ).

Theorem substitute_complete_type Γ Δ s A :
  derivable Σ (j_sub Δ s Γ) -> derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (A[^ s])).
Proof.
  intros σ type.
  pose proof (derivable_substitution_aligned Σ checked _ type Γ Δ [] _ eq_refl
    (complete_substitution_action Σ Γ Δ s σ)) as image.
  change (derivable Σ (j_ty Δ (sub_ty (up_sub 0 (at_ s)) A))) in image.
  now rewrite (sub_ty_ext A _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))) in image.
Qed.

Theorem substitute_complete_term Γ Δ s t A :
  derivable Σ (j_sub Δ s Γ) -> derivable Σ (j_tm Γ t A) ->
  derivable Σ (j_tm Δ (t[! s]) (A[^ s])).
Proof.
  intros σ term.
  pose proof (derivable_substitution_aligned Σ checked _ term Γ Δ [] _ eq_refl
    (complete_substitution_action Σ Γ Δ s σ)) as image.
  change (derivable Σ (j_tm Δ (sub (up_sub 0 (at_ s)) t) (sub_ty (up_sub 0 (at_ s)) A))) in image.
  now rewrite (SourceSubstitution.sub_agree t _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))),
    (sub_ty_ext A _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))) in image.
Qed.

Theorem substitute_complete_substitution Γ Δ s args T :
  derivable Σ (j_sub Δ s Γ) -> derivable Σ (j_sub Γ args T) ->
  derivable Σ (j_sub Δ (compose_args args s) T).
Proof.
  intros σ τ.
  pose proof (derivable_substitution_aligned Σ checked _ τ Γ Δ [] _ eq_refl
    (complete_substitution_action Σ Γ Δ s σ)) as image.
  change (derivable Σ (j_sub Δ (sub_args (up_sub 0 (at_ s)) args) T)) in image.
  now rewrite (sub_arguments_ext args _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))) in image.
Qed.

Theorem substitute_complete_telescope Γ Δ s E T δ :
  derivable Σ (j_sub Δ s Γ) -> telescope_contracts Σ Γ E T δ ->
  telescope_contracts Σ Δ (sub_tel (at_ s) E) (sub_ctx (at_ s) T) (sub_args (at_ s) δ).
Proof.
  intros σ telescope.
  pose proof (substitute_telescope_contracts_aligned Σ checked Γ Δ [] _ E T δ
    (complete_substitution_action Σ Γ Δ s σ) telescope) as image.
  set (agree := SignatureContextSubstitution.up_sub_zero (at_ s)).
  change (telescope_contracts Σ Δ (sub_tel (up_sub 0 (at_ s)) E)
    (sub_ctx (up_sub 0 (at_ s)) T) (sub_args (up_sub 0 (at_ s)) δ)) in image.
  now rewrite (sub_telescope_ext E _ _ agree), (sub_context_ext T _ _ agree),
    (sub_arguments_ext δ _ _ agree) in image.
Qed.

Theorem substitute_complete_signature Γ Δ s d es :
  derivable Σ (j_sub Δ s Γ) -> signature_over Σ Γ d es ->
  signature_over Σ Δ d (entries (sub_sg (at_ s) (Sg d es))).
Proof.
  intros σ signature.
  pose proof (substitute_signature_over_aligned Σ checked Γ Δ [] _ d es
    (complete_substitution_action Σ Γ Δ s σ) signature) as image.
  change (signature_over Σ Δ d (entries (sub_sg (up_sub 0 (at_ s)) (Sg d es)))) in image.
  now rewrite (sub_signature_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (at_ s))) in image.
Qed.

Theorem substitute_complete_multimap Γ Δ s t Xs Z :
  derivable Σ (j_sub Δ s Γ) -> multimap_over Σ Γ t Xs Z ->
  multimap_over Σ Δ (t[! s]) (sub_args (at_ s) Xs) (Z[! s]).
Proof. exact (substitute_complete_term Γ Δ s t (maps Xs Z)). Qed.

End Complete.

Theorem complete_substitution : Statements.Thm3.
Proof.
  intros Σ checked Γ Δ σ typed.
  split; [intros A; exact (substitute_complete_type Σ checked Γ Δ σ A typed)|].
  split; [intros t A; exact (substitute_complete_term Σ checked Γ Δ σ t A typed)|].
  split; [intros t Xs Z; exact (substitute_complete_multimap Σ checked Γ Δ σ t Xs Z typed)|].
  split; [intros τ Θ; exact (substitute_complete_substitution Σ checked Γ Δ σ τ Θ typed)|].
  split; [intros E T δ; exact (substitute_complete_telescope Σ checked Γ Δ σ E T δ typed)|].
  split.
  - intros es. exact (substitute_complete_signature Σ checked Γ Δ σ First es typed).
  - intros es. exact (substitute_complete_signature Σ checked Γ Δ σ Last es typed).
Qed.
