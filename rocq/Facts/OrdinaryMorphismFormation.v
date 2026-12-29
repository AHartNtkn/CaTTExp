(* Formation at ordinary morphism components and their initial parts. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution JudgmentPresentations LiftCarrierFormation
  LiftRenaming PlacesAmbientSyntax Presupposition ProductProjectionTyping RenamingSound RenamingSyntax
  ResidualFormation RuleWidths SignatureContextSubstitution SignaturePrefixes
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming TypingScope.
Import ListNotations.

Definition morphism_frame (P : sg) (s : list tm) : list ty :=
  let n := sg_size P in
  mor_ctx (wk_sg n P) (wks n s) (vs 0 n)
    (wks n (one_mor (dir_of P) (entries P) s)) ++ sg_ctx (entries P).

Definition morphism_point (P : sg) (s : list tm) : list tm :=
  one_mor (dir_of P) (entries P) s ++ s.

Lemma ordinary_morphism_contraction Σ Γ P s :
  any_signature P ->
  Forall (derivable Σ) (sg_ok Γ P) ->
  derivable Σ (j_args Γ s (sg_ctx (entries P))) ->
  telescope_contracts Σ Γ (eMor P s) (morphism_frame P s) (morphism_point P s).
Proof.
  intros placed checked structure.
  apply arguments_premises_iff in structure as (ps & flat & typed).
  assert (computed : contracts_to Γ (eMor P s) =
    Some (Contraction (j_side (s_any P) :: sg_ok Γ P ++ ps)
      (morphism_frame P s) (morphism_point P s)
      (fun C => j_natural (morphism_frame P s ++ Γ) P C no_families))).
  { unfold contracts_to. cbv beta iota zeta. now rewrite flat. }
  apply telescope_contracts_iff. eexists. split; [exact computed|].
  split; [reflexivity|]. split; [reflexivity|].
  constructor.
  - eapply derive; [apply r_side; exact placed|constructor].
  - now apply Forall_app.
Qed.

Lemma ordinary_morphism_contraction_rules Σ Γ P s C p :
  telescope_contracts Σ Γ (eMor P s) (morphism_frame P s) (morphism_point P s) ->
  derivable Σ (j_ty (morphism_frame P s ++ Γ) C) ->
  displayed_natural P C no_families ->
  derivable Σ (j_tm Γ p (C[^ morphism_point P s])) ->
  derivable Σ (j_tm Γ (conb (ordinary_motive (eMor P s)) C p)
    (eqT (C[^ morphism_point P s])
      (con (ordinary_motive (eMor P s)) C p (morphism_point P s)) p)) /\
  forall args, derivable Σ (j_args Γ args (morphism_frame P s)) ->
    derivable Σ (j_tm Γ (con (ordinary_motive (eMor P s)) C p args) (C[^ args])).
Proof.
  intros contract formed natural point.
  apply telescope_contracts_iff in contract as (K & computed & frame & same_point & checked).
  assert (condition_eq : condition K C =
    j_natural (telescope K ++ Γ) P C no_families).
  { cbn [contracts_to] in computed.
    destruct (subst_ok Γ s (sg_ctx (entries P))); [|discriminate].
    injection computed as <-. reflexivity. }
  rewrite frame, same_point in *.
  assert (guard : derivable Σ (condition K C)).
  { rewrite condition_eq. eapply derive; [apply r_natural; exact natural|constructor]. }
  split.
  - eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite computed; reflexivity|].
    apply Forall_app. split; [exact checked|].
    change (Forall (derivable Σ) [j_ty (telescope K ++ Γ) C; condition K C; j_tm Γ p (C[^ point_ K])]).
    now repeat constructor.
  - intros args typed. eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite computed; reflexivity|].
    apply Forall_app. split; [exact checked|].
    change (Forall (derivable Σ) [j_ty (telescope K ++ Γ) C; condition K C; j_tm Γ p (C[^ point_ K]);
      j_args Γ args (telescope K)]).
    now repeat constructor.
Qed.

Lemma morphism_frame_context Σ Γ P s :
  derivable Σ (j_ctx (morphism_frame P s ++ Γ)) ->
  derivable Σ (j_ctx (sg_ctx (entries P) ++ Γ)).
Proof.
  unfold morphism_frame. rewrite <- app_assoc.
  apply context_suffix.
Qed.

Local Lemma instantiate_context_head s h A :
  (sub_ty (up_sub (length h) (at_ s)) A)[^ h] = A[^ h ++ s].
Proof.
  apply sub_ty_comp. intros i. unfold compose_sub.
  destruct (Nat.lt_ge_cases i (length h)) as [earlier|ambient].
  - rewrite up_sub_keeps by exact earlier.
    unfold at_. cbn [tr_tm]. rewrite app_nth1 by exact earlier.
    now apply nth_indep.
  - replace i with (length h + (i - length h)) at 1 by lia.
    rewrite up_sub_shift.
    rewrite wk_as_sub, (sub_tm_comp _ _ _ (fun j => at_ h (length h + j))) by reflexivity.
    rewrite (sub_tm_identity _ _).
    + unfold at_. rewrite app_nth2 by exact ambient.
      rewrite length_app. f_equal. f_equal. lia.
    + intros j. unfold at_. rewrite nth_overflow by lia. f_equal. lia.
Qed.

Lemma append_relative_arguments Σ Γ T H s h :
  derivable Σ (j_args Γ s T) ->
  derivable Σ (j_args Γ h (sub_ctx (at_ s) H)) ->
  derivable Σ (j_args Γ (h ++ s) (H ++ T)).
Proof.
  intros base. revert h.
  induction H as [|A H IH]; intros [|t h] typed;
    cbn [sub_ctx app] in *; try (apply arguments_length in typed; discriminate).
  - exact base.
  - apply arguments_ext_iff in typed as [tail head].
    apply arguments_ext_iff. split; [now apply IH|].
    pose proof (arguments_length Σ Γ _ _ tail) as width.
    rewrite sub_ctx_length in width. rewrite <- width in head.
    now rewrite instantiate_context_head in head.
Qed.

Section Operations.
Context (Σ : list opaque) (Γ : list ty) (d : dir) (es : list entry).
Local Abbreviation P := (Sg d es).

Lemma ordinary_operation_component_and_identity a σ τ h ones x y Xs Z :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (eMor P σ) (morphism_frame P σ) (morphism_point P σ) ->
  derivable Σ (j_ty (morphism_frame P σ ++ Γ) (gen_C self_pull d es a σ ones)) ->
  displayed_natural P (gen_C self_pull d es a σ ones) no_families ->
  derivable Σ (j_tm Γ (point_of self_pull d es a σ ones x)
    ((gen_C self_pull d es a σ ones)[^ morphism_point P σ])) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame P σ)) ->
  let R := along self_pull d es a σ τ h ones y in
  (gen_C self_pull d es a σ ones)[^ h ++ τ] = ty_of (hom_of R) ->
  derivable Σ (j_tm Γ (term R) (ty_of (hom_of R))) ->
  ty_of (hom_of R) = maps Xs Z ->
  derivable Σ (j_ty Γ (comp_at self_pull d es a σ τ h ones x y)) /\
  derivable Σ (j_tm Γ (one_at self_pull d es a σ ones x)
    (eqT ((gen_C self_pull d es a σ ones)[^ morphism_point P σ])
      (carried self_pull d es a σ σ (one_mor d es σ) ones x)
      (point_of self_pull d es a σ ones x))).
Proof.
  intros checked frame motive guard point args R computed right map_type.
  destruct (ordinary_morphism_contraction_rules Σ Γ P σ _ _ frame motive guard point)
    as [beta action].
  split; [|exact beta].
  unfold comp_at. fold R. rewrite map_type in computed, right |- *.
  pose proof (action _ args) as carried_typed.
  fold (carried self_pull d es a σ τ h ones x) in carried_typed.
  rewrite computed in carried_typed.
  pose proof (substitute_relative_type Σ Γ _ _ _ checked args motive) as formed.
  rewrite computed in formed.
  cbn [eqT eq_ last_gap view faces inputs set_gap ty_of fold_left base_ty gap_of].
  eapply derive; [apply r_cell|]. repeat constructor; try assumption.
  eapply derive; [apply r_side|constructor].
  cbn [side_holds]. split; [discriminate|apply Nat.le_refl].
Qed.
End Operations.

Lemma morphism_frame_width P σ :
  length (morphism_frame P σ) = sg_size P + sg_mor P.
Proof.
  unfold morphism_frame. rewrite length_app, mor_ctx_length, sg_ctx_length.
  assert (mor : sg_mor (wk_sg (sg_size P) P) = sg_mor P).
  { destruct P as [d es]. unfold wk_sg, sg_mor. apply total_tr, mor_size_tr. }
  rewrite mor. unfold sg_size. lia.
Qed.

Lemma substitute_weakened_morphism_term f k t :
  sub f (wk k t) = sub (fun i => f (k + i)) t.
Proof. rewrite wk_as_sub. apply sub_tm_comp. reflexivity. Qed.

Lemma morphism_arguments_lookup_ambient s k j :
  length s = k -> at_ s (k + j) = var j.
Proof.
  intro width. unfold at_. rewrite nth_overflow, width; [f_equal; lia|lia].
Qed.

Lemma morphism_dummies_width m :
  total entry_size (dummies m) = m.
Proof. induction m; [reflexivity|]. change (S (total entry_size (dummies m)) = S m). now rewrite IHm. Qed.

Local Lemma single_carrier_frame d X :
  morphism_frame (Sg d [carrier]) [X] = [maps [wk 1 X] (var 0); star].
Proof.
  change ([maps [wk 0 (wk 1 X)] (var 0); star] = [maps [wk 1 X] (var 0); star]).
  now rewrite wk_zero.
Qed.

Lemma single_carrier_morphism_frame_formed Σ Γ d X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_ctx (morphism_frame (Sg d [carrier]) [X] ++ Γ)).
Proof.
  intros checked typed.
  pose proof (term_context Σ Γ X star typed) as ctx.
  assert (extended : derivable Σ (j_ctx (star :: Γ))).
  { eapply derive; [apply r_ext|]. constructor; [|constructor].
    eapply derive; [apply r_star|now constructor]. }
  rewrite single_carrier_frame. eapply derive; [apply r_ext|].
  constructor; [|constructor]. apply maps_formation_iff.
  split; [exact extended|]. split.
  - now apply (variable_derivable Σ _ 0 star).
  - constructor; [|constructor].
    change (derivable Σ (j_tm ([star] ++ Γ) (wk (length [star]) X) (wk_ty 1 star))).
    now apply weaken_typed_term_aligned.
Qed.

Lemma single_carrier_morphism_arguments Σ Γ d X Y h :
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ h (maps [X] Y)) ->
  derivable Σ (j_args Γ [h; Y] (morphism_frame (Sg d [carrier]) [X])).
Proof.
  intros target component.
  rewrite single_carrier_frame, !arguments_ext_iff.
  split.
  - split; [|exact target]. apply arguments_empty_iff. exact (term_context Σ Γ Y star target).
  - change (derivable Σ (j_tm Γ h (maps [(wk 1 X)[! [Y]]] Y))).
    now rewrite drop_object_weaken.
Qed.

Lemma single_carrier_ordinary_contraction Σ Γ d X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  telescope_contracts Σ Γ (eMor (Sg d [carrier]) [X])
    (morphism_frame (Sg d [carrier]) [X]) (morphism_point (Sg d [carrier]) [X]).
Proof.
  intros checked typed. apply ordinary_morphism_contraction.
  - split; [left|constructor].
    apply more_entries; [constructor|]. constructor. exact I.
  - constructor; [|constructor].
    change (derivable Σ (j_ctx (sg_ctx (entries (Sg d [carrier])) ++ Γ))).
    eapply morphism_frame_context. exact (single_carrier_morphism_frame_formed Σ Γ d X checked typed).
  - apply arguments_ext_iff. split; [|exact typed].
    apply arguments_empty_iff. exact (term_context Σ Γ X star typed).
Qed.

Theorem single_carrier_morphism_contraction_formation Σ Γ d X :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) ->
  let P := Sg d [carrier] in
  telescope_contracts Σ Γ (eMor P [X]) (morphism_frame P [X]) (morphism_point P [X]) /\
  derivable Σ (j_ctx (morphism_frame P [X] ++ Γ)) /\
  derivable Σ (j_args Γ (morphism_point P [X]) (morphism_frame P [X])).
Proof.
  intros checked typed P. split.
  - now apply single_carrier_ordinary_contraction.
  - split; [now apply single_carrier_morphism_frame_formed|].
    change (derivable Σ (j_args Γ [id_ob X; X] (morphism_frame P [X]))).
    apply single_carrier_morphism_arguments; [exact typed|now apply object_identity_typed].
Qed.
