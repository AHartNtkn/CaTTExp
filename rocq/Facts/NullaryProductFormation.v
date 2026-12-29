(* Thm 6(6). Formation of the two nullary product symbols of sheet §6. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import JudgmentPresentations ObjectArrowTyping Presupposition
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Section Formation.
Context (Σ : list opaque).
Local Abbreviation holds := (derivable Σ).

Local Lemma empty_context : holds (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma extend_context Γ A : holds (j_ty Γ A) -> holds (j_ctx (A :: Γ)).
Proof. intros formed. eapply derive; [apply r_ext|now repeat constructor]. Qed.

Local Lemma form_star Γ : holds (j_ctx Γ) -> holds (j_ty Γ star).
Proof. intros formed. eapply derive; [apply r_star|now repeat constructor]. Qed.

Local Lemma form_maps Γ Xs Z :
  holds (j_ctx Γ) -> holds (j_tm Γ Z star) ->
  Forall (fun X => holds (j_tm Γ X star)) Xs -> holds (j_ty Γ (maps Xs Z)).
Proof.
  intros formed target sources. eapply derive; [apply r_maps|].
  constructor; [exact formed|]. apply Forall_map. now constructor.
Qed.

Local Lemma form_equal Γ k A t u :
  holds (j_ty Γ A) -> holds (j_tm Γ t A) -> holds (j_tm Γ u A) ->
  side_holds (s_gap Eq k A) -> holds (j_ty Γ (cell Eq k A t u)).
Proof.
  intros formed source target gap. eapply derive; [apply r_cell|].
  constructor; [exact formed|]. constructor; [exact source|]. constructor; [exact target|].
  constructor; [eapply derive; [now apply r_side|constructor]|constructor].
Qed.

Local Lemma carrier_signature_placement d : first_or_last (Sg d [carrier]).
Proof.
  apply ordinary_signature, placed_sg.
  - apply more_entries; [apply no_entries|now apply ok_carrier].
  - constructor; [exact I|constructor].
  - exact I.
Qed.

Local Lemma top_signature Γ : holds (j_ctx Γ) -> last_signature_over Σ Γ [carrier].
Proof.
  intros formed. constructor; [apply carrier_signature_placement|].
  change (Forall holds [j_ctx (star :: Γ)]).
  constructor; [now apply extend_context, form_star|constructor].
Qed.

Lemma point_signature Γ : holds (j_ctx Γ) ->
  first_signature_over Σ Γ [field (maps [] (var 0)) []; carrier].
Proof.
  intros formed. constructor.
  - apply ordinary_signature, placed_sg.
    + apply more_entries.
      * apply more_entries; [apply no_entries|now apply ok_carrier].
      * apply ok_field.
        -- exact I.
        -- exact I.
        -- constructor.
        -- change (between FirstOnly [] [] None [carrier] [] (var 0)).
           apply (between_first FirstOnly [] [] None [carrier] [] 0 eq_refl).
           ++ exact (Forall_nil _).
           ++ exact (carrier_at_prefix [] []).
        -- intros impossible; exact (False_rect _ (impossible eq_refl)).
    + repeat constructor.
    + split; reflexivity.
  - change (Forall holds [j_ctx (maps [] (var 0) :: star :: Γ)]).
    constructor; [|constructor]. apply extend_context, form_maps.
    + now apply extend_context, form_star.
    + apply (variable_derivable Σ (star :: Γ) 0 star); [now apply extend_context, form_star|reflexivity].
    + constructor.
Qed.

Lemma top_typed Γ : holds (j_ctx Γ) -> holds (j_tm Γ top star).
Proof.
  intros formed. apply top_signature, signature_over_iff in formed.
  eapply derive; [apply r_tm; reflexivity|exact formed].
Qed.

Lemma point_typed Γ : holds (j_ctx Γ) -> holds (j_tm Γ point star).
Proof.
  intros formed. apply point_signature, signature_over_iff in formed.
  eapply derive; [apply r_tm; reflexivity|exact formed].
Qed.

Lemma bang_typed Γ X : holds (j_tm Γ X star) ->
  holds (j_tm Γ (bang X) (maps [X] top)).
Proof.
  intros X_typed. pose proof (term_context Σ Γ X star X_typed) as formed.
  pose proof (top_signature Γ formed) as signature.
  apply signature_over_iff in signature. eapply derive.
  - apply r_tm. unfold bang. reflexivity.
  - change (Forall holds ((j_side (s_signature top_sg) :: sg_ok Γ top_sg) ++
      [j_args Γ [X] [star]])).
    apply Forall_app. split; [exact signature|].
    constructor; [|constructor]. apply arguments_ext_iff. split.
    + now apply arguments_empty_iff.
    + exact X_typed.
Qed.

Local Lemma first_component_formed Γ : holds (j_ctx Γ) -> holds (j_ty Γ (Inv1 point top)).
Proof.
  intros formed. apply form_equal.
  - now apply form_star.
  - now apply point_typed.
  - now apply top_typed.
  - split; [exact (fun _ => I)|now split].
Qed.

Theorem nullary_product_first_formation :
  holds (j_ctx (fst (kernel_symbol 0))) /\
  holds (j_ty (fst (kernel_symbol 0)) (snd (kernel_symbol 0))).
Proof. split; [exact empty_context|apply first_component_formed, empty_context]. Qed.

Lemma first_component_typed Γ : holds (j_ctx Γ) -> holds (j_tm Γ (op 0 []) (Inv1 point top)).
Proof.
  intros formed. eapply (derive Σ _ [j_sub Γ [] []]); [apply r_tm; reflexivity|].
  constructor; [now apply substitution_empty_iff|constructor].
Qed.

Local Lemma second_component_formed Γ :
  holds (j_ctx Γ) -> holds (j_ty Γ (Inv2 point top (bang point) (op 0 []))).
Proof.
  intros formed. pose proof (point_typed Γ formed) as source.
  pose proof (top_typed Γ formed) as target.
  apply form_equal.
  - apply form_maps; [exact formed|exact target|now constructor].
  - apply object_arrow_typed; [exact source|exact target|now apply first_component_typed].
  - exact (bang_typed Γ point source).
  - split; [exact (fun _ => I)|apply Nat.le_refl].
Qed.

Theorem nullary_product_second_formation :
  holds (j_ctx (fst (kernel_symbol 1))) /\
  holds (j_ty (fst (kernel_symbol 1)) (snd (kernel_symbol 1))).
Proof. split; [exact empty_context|apply second_component_formed, empty_context]. Qed.

Theorem nullary_product_symbols_formation h :
  h < 2 -> holds (j_ctx (fst (kernel_symbol h))) /\
  holds (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h))).
Proof.
  destruct h as [|[|h]]; intros bound.
  - exact nullary_product_first_formation.
  - exact nullary_product_second_formation.
  - lia.
Qed.

(* The same formation premises also suffice for an application in any context. *)
Theorem nullary_product_rule_formation Γ h s A ps :
  h < 2 -> rule_tm Σ Γ (op h s) = Some (ps, A) ->
  Forall holds ps -> holds (j_ty Γ A).
Proof.
  destruct h as [|[|h]]; intros bound row premises; try lia.
  - change (Some ([j_sub Γ s []], (Inv1 point top)[^ s]) = Some (ps, A)) in row.
    injection row as <- <-.
    apply first_component_formed, (substitution_source Σ Γ s []). exact (Forall_inv premises).
  - change (Some ([j_sub Γ s []], (Inv2 point top (bang point) (op 0 []))[^ s]) = Some (ps, A)) in row.
    injection row as <- <-.
    apply second_component_formed, (substitution_source Σ Γ s []). exact (Forall_inv premises).
Qed.
End Formation.
