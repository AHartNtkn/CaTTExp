(* The kernel component constructors covered by the joint prefix induction. *)
From Stdlib Require Import List Lia Arith.Wf_nat.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Export CheckedSignaturePrefixes.
From CaTTExp.Facts Require Import BasedProjectionFormation BasedOrdinaryFormation BasedOverFormation BasedSourceActions
  ConeSubstitution ElMorphismPrefixFormation JudgmentPresentations
  MorphismPrefixFormation MorphismTelescopeFormation OperationFramePlugs OrdinaryMorphismFormation
  PlacesAmbientPlacement PlacesAmbientSyntax Presupposition ProductProjectionTyping TermFormation RecordedMotivePlacement RecordedSignatureSyntax
  RelativePlacementTransport ResidualFormation RuleWidths SourceSubstitution StructureSourceSubstitution
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Inductive ordinary_based_entries : list entry -> Prop :=
| ordinary_based_nil : ordinary_based_entries []
| ordinary_based_carrier es : ordinary_based_entries es -> ordinary_based_entries (carrier :: es)
| ordinary_based_projection B es : ordinary_based_entries es -> ordinary_based_entries (proj B :: es)
| ordinary_based_el v s es : ordinary_based_entries es -> ordinary_based_entries (el v s :: es)
| ordinary_based_field A R es : ordinary_based_entries es -> of_maps A ->
    Forall2 (operation_source es) (fst (base_type A)) R -> cov es [] None (snd (base_type A)) ->
    ordinary_based_entries (field A R :: es)
| ordinary_based_over w A R es : ordinary_based_entries (field A R :: es) ->
    ordinary_based_entries (over w :: field A R :: es).

Local Lemma ordinary_based_entries_tail e es :
  ordinary_based_entries (e :: es) -> ordinary_based_entries es.
Proof. now inversion 1. Qed.

Local Lemma ordinary_based_entries_suffix later earlier :
  ordinary_based_entries (later ++ earlier) -> ordinary_based_entries earlier.
Proof.
  induction later as [|e later IH]; cbn [app]; [exact (fun accepted => accepted)|].
  intro accepted. apply IH. now apply ordinary_based_entries_tail in accepted.
Qed.

Lemma ordinary_based_entries_substitution f es :
  ordinary_based_entries es -> ordinary_based_entries (substitute_entries f es).
Proof.
  induction 1 as [|es _ IH|B es _ IH|v s es _ IH|A R es _ IH maps sources target|w A R es _ IH];
    [constructor| | | | |]; rewrite substitute_entries_cons.
  - now constructor.
  - now constructor.
  - now constructor.
  - change (ordinary_based_entries
      (field (sub_ty (up_sub (total entry_size es) f) A) R :: substitute_entries f es)).
    apply ordinary_based_field; [exact IH|now apply of_maps_substitution| |].
    + rewrite base_type_substitution by exact maps. cbn [fst].
      induction sources; cbn [sub_args map]; constructor; auto using operation_source_substitution.
    + rewrite base_type_substitution by exact maps. cbn [snd].
      now apply (Logic.proj1 covariance_and_star_terms_ambient).
  - rewrite substitute_entries_cons in IH |- *. now constructor.
Qed.

Lemma ordinary_based_entries_weaken d es k :
  ordinary_based_entries es -> ordinary_based_entries (entries (wk_sg k (Sg d es))).
Proof.
  rewrite CheckedSignaturePrefixes.weakened_entries_eq. apply ordinary_based_entries_substitution.
Qed.

Definition ordinary_based_predecessors Σ d n :=
  forall es, length es <= n -> ordinary_based_entries es -> checked_signature_morphism_formation Σ d es.

Local Lemma covered_predecessor_width d es k : length (entries (wk_sg k (Sg d es))) = length es.
Proof. rewrite CheckedSignaturePrefixes.weakened_entries_eq. apply substitute_entries_length. Qed.

Local Lemma covered_frame_from_predecessors Σ Γ d es σ n :
  definitions_ok Σ -> ordinary_based_predecessors Σ d n -> length es <= n ->
  ordinary_based_entries es -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) -> derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_ctx (morphism_frame (Sg d es) σ ++ Γ)).
Proof.
  intros checked available bound shape any premises src.
  apply morphism_frame_from_checked_tail; try assumption.
  apply available; [now rewrite covered_predecessor_width|now apply ordinary_based_entries_weaken].
Qed.

Local Lemma covered_suffix_frames Σ Γ d es n :
  definitions_ok Σ -> ordinary_based_predecessors Σ d n -> length es <= n ->
  ordinary_based_entries es -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) -> checked_suffix_frames Σ Γ d es.
Proof.
  intros checked available bound shape any premises later earlier σ <- source.
  destruct (checked_signature_suffix Σ Γ d later earlier any premises) as [any_suffix premises_suffix].
  assert (length earlier <= n) by (rewrite length_app in bound; lia).
  eapply covered_frame_from_predecessors; [exact checked|exact available|eassumption| |eassumption|eassumption|exact source].
  now apply ordinary_based_entries_suffix in shape.
Qed.

(* The support for a head entry is independent of how its prefix was formed. *)
Inductive ordinary_based_head : list entry -> entry -> Prop :=
| ordinary_head_carrier es : ordinary_based_head es carrier
| ordinary_head_projection B es : ordinary_based_head es (proj B)
| ordinary_head_el v s es : ordinary_based_head es (el v s)
| ordinary_head_field A R es : of_maps A ->
    Forall2 (operation_source es) (fst (base_type A)) R -> cov es [] None (snd (base_type A)) ->
    ordinary_based_head es (field A R)
| ordinary_head_over w A R es : of_maps A -> Forall2 (operation_source es) (fst (base_type A)) R ->
    ordinary_based_head (field A R :: es) (over w).

Lemma ordinary_based_supported_head es e :
  ordinary_based_entries (e :: es) -> ordinary_based_head es e.
Proof.
  intros covered. inversion covered; subst; try now constructor.
  apply ordinary_head_over; match goal with H : ordinary_based_entries (field _ _ :: _) |- _ => now inversion H end.
Qed.

Lemma ordinary_based_head_substitution f es e :
  ordinary_based_head es e ->
  ordinary_based_head (substitute_entries f es) (sub_entry (up_sub (total entry_size es) f) e).
Proof.
  intros head. destruct head as [es|B es|v s es|A R es based sources target|w A R es based sources];
    try (now constructor).
  - change (ordinary_based_head (substitute_entries f es)
      (field (sub_ty (up_sub (total entry_size es) f) A) R)).
    apply ordinary_head_field; [now apply of_maps_substitution| |].
    + rewrite base_type_substitution by exact based. cbn [fst].
      induction sources; cbn [sub_args map]; constructor; auto using operation_source_substitution.
    + rewrite base_type_substitution by exact based. cbn [snd].
      now apply (Logic.proj1 covariance_and_star_terms_ambient).
  - rewrite substitute_entries_cons. apply ordinary_head_over; [now apply of_maps_substitution|].
    change (Forall2 (operation_source (substitute_entries f es))
      (fst (base_type (sub_ty (up_sub (total entry_size es) f) A))) R).
    rewrite base_type_substitution by exact based. cbn [fst].
    induction sources; cbn [sub_args map]; constructor; auto using operation_source_substitution.
Qed.

Lemma supported_head_component Σ Γ d es e σ τ h x y :
  definitions_ok Σ ->
  ordinary_based_head es e -> entry_size e = 1 ->
  any_signature (Sg d (e :: es)) -> Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_ctx (morphism_frame P σ ++ Γ)) ->
  checked_suffix_frames Σ Γ d es ->
  checked_suffix_frames Σ (morphism_frame P σ ++ Γ) d
    (entries (wk_sg (sg_size P + sg_mor P) P)) ->
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked shape width any premises full_src full_tgt P ones frame frames typedW morphism identity.
  pose proof (any_signature_tail _ _ _ any) as any_tail.
  pose proof (checked_signature_premises_tail _ _ _ _ _ premises) as premises_tail.
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite width. }
  pose proof full_src as src. pose proof full_tgt as tgt.
  rewrite split_ctx in src, tgt.
  apply arguments_ext_iff in src as [source x_typed]. apply arguments_ext_iff in tgt as [target y_typed].
  destruct (any_signature_entries _ any) as [bz placed].
  destruct shape as [tail|B tail|v sign tail|A R tail maps records guard|w A R tail _ records].
  - change (derivable Σ (j_tm Γ x star)) in x_typed.
    change (derivable Σ (j_tm Γ y star)) in y_typed.
    split; [|now apply object_identity_typed].
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ x_typed)|].
    split; [exact y_typed|now constructor].
  - assert (carrier_first : exists older, tail = carrier :: older).
    { inversion placed as [|? ? ? ? ? ? _ head]; subst. inversion head; subst. now eexists. }
    destruct carrier_first as [older ->].
    destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any_tail premises_tail) as [scope display].
    exact (projection_component_and_identity Σ Γ AnySignature bz d older B σ τ h x y
      checked placed scope display any_tail premises_tail (Forall_inv premises) full_src full_tgt frame morphism identity).
  - discriminate.
  - exact (checked_field_component_and_identity Σ Γ d tail A R σ τ h x y
      checked any premises records (covariance_after_morphism_dummies tail _ guard)
      full_src full_tgt frame frames typedW morphism identity).
  - exact (checked_over_component_and_identity Σ Γ d tail A R w σ τ h x y checked any premises records
      full_src full_tgt frame frames typedW morphism identity).
Qed.

Local Lemma covered_step_component Σ Γ d es e n σ τ h x y :
  definitions_ok Σ ->
  ordinary_based_predecessors Σ d n -> length es <= n ->
  ordinary_based_entries (e :: es) -> entry_size e = 1 ->
  any_signature (Sg d (e :: es)) -> Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (e :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (e :: es))) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_args Γ ones (mor_ctx P σ σ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es e 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es e 0 (x :: σ) ones)
    (comp_ty d es e 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked available count shape width any premises full_src full_tgt P ones morphism identity.
  pose proof (any_signature_tail _ _ _ any) as any_tail.
  pose proof (checked_signature_premises_tail _ _ _ _ _ premises) as premises_tail.
  pose proof (ordinary_based_entries_tail _ _ shape) as tail_shape.
  assert (split_ctx : sg_ctx (e :: es) = part_ty es e 0 :: sg_ctx es).
  { cbn [sg_ctx]. now rewrite width. }
  pose proof full_src as src. pose proof full_tgt as tgt.
  rewrite split_ctx in src, tgt.
  apply arguments_ext_iff in src as [source x_typed]. apply arguments_ext_iff in tgt as [target y_typed].
  destruct (any_signature_entries _ any_tail) as [bz_tail placed_tail].
  pose proof (covered_frame_from_predecessors Σ Γ d es σ n checked available count tail_shape
    any_tail premises_tail source) as frame.
  pose proof (covered_suffix_frames Σ Γ d es n checked available count tail_shape any_tail premises_tail)
    as frames.
  set (F := morphism_frame P σ).
  set (W := wk_sg (sg_size P + sg_mor P) P).
  assert (typedW : checked_suffix_frames Σ (F ++ Γ) d (entries W)).
  {
    assert (W_form : W = Sg d (entries W)) by reflexivity.
    apply (covered_suffix_frames _ _ _ _ n checked available).
    - unfold W, P. now rewrite covered_predecessor_width.
    - unfold W, P. now apply ordinary_based_entries_weaken.
    - rewrite <- W_form. unfold W. rewrite ConeSubstitution.wk_sg_as_sub.
      now apply any_signature_ambient_substitution.
    - rewrite <- W_form. unfold W. rewrite <- (morphism_frame_width P σ).
      exact (checked_signature_premises_weaken Σ Γ F AnySignature bz_tail d es checked frame placed_tail premises_tail).
  }
  exact (supported_head_component Σ Γ d es e σ τ h x y checked
    (ordinary_based_supported_head es e shape) width any premises full_src full_tgt
    frame frames typedW morphism identity).
Qed.

Theorem ordinary_based_signature_morphism_formation Σ d entries0 :
  definitions_ok Σ -> ordinary_based_entries entries0 -> checked_signature_morphism_formation Σ d entries0.
Proof.
  intros checked finish_shape.
  assert (built : forall n es, length es = n -> ordinary_based_entries es ->
    checked_signature_morphism_formation Σ d es).
  {
    induction n using lt_wf_ind. intros [|e es] length_eq shape Γ σ τ any premises source target.
    - cbn [mor_ctx sg_mor entries total seq rev map one_mor app].
      pose proof (Forall_inv premises) as formed.
      change (derivable Σ (j_ctx Γ)) in formed. split; [exact formed|now apply arguments_empty_iff].
    - cbv zeta.
      assert (available : ordinary_based_predecessors Σ d (length es)).
      {
        intros earlier length_le accepted.
        apply (H (length earlier)); [cbn [length] in length_eq; lia|reflexivity|exact accepted].
      }
      pose proof (ordinary_based_entries_tail _ _ shape) as tail.
      pose proof (any_signature_tail _ _ _ any) as any_tail.
      pose proof (checked_signature_premises_tail _ _ _ _ _ premises) as premises_tail.
      destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d _ checked any premises) as [scope display].
      destruct (any_signature_entries _ any) as [bz placed].
      pose proof (signature_context_suffix [e] es) as cut.
      cbn [total app] in cut. rewrite Nat.add_0_r in cut.
      assert (src : derivable Σ (j_args Γ (skipn (entry_size e) σ) (sg_ctx es))).
      { rewrite <- cut. now apply arguments_skipn. }
      assert (tgt : derivable Σ (j_args Γ (skipn (entry_size e) τ) (sg_ctx es))).
      { rewrite <- cut. now apply arguments_skipn. }
      pose proof (available es (Nat.le_refl _) tail Γ _ _ any_tail premises_tail src tgt) as [context _].
      pose proof (available es (Nat.le_refl _) tail Γ _ _ any_tail premises_tail src src) as [_ identity].
      assert (kind : (exists v s, e = el v s) \/ (entry_size e = 1 /\ mor_size e = 1)).
      { inversion shape; subst; try (right; now split). left. now do 2 eexists. }
      destruct kind as [(v & s & ->) | [entry_width mor_width]].
      + exact (el_entry_morphism_formation Σ Γ AnySignature bz d v s es σ τ checked placed scope
          display source target context identity).
      + destruct σ as [|x σ], τ as [|y τ].
        all: try match goal with H : derivable _ (j_args _ [] (sg_ctx (?head :: ?tail))) |- _ =>
          apply arguments_length in H; rewrite sg_ctx_length in H; cbn [length total] in H;
          rewrite entry_width in H; discriminate
        end.
        apply (morphism_entry_prefix_formation Σ Γ AnySignature bz d es e (x :: σ) (y :: τ));
          [exact placed|exact scope|exact display|exact source|exact context|exact identity| |].
        * intros j bound. replace j with 0 by lia. rewrite Nat.add_0_r.
          apply checked_single_slot_numbered_type; try assumption.
          -- intros k a. apply available.
             ++ replace (wk_sg k (Sg d es)) with (Sg d (entries (wk_sg k (Sg d es)))) by reflexivity.
                now rewrite !covered_predecessor_width.
             ++ replace (wk_sg k (Sg d es)) with (Sg d (entries (wk_sg k (Sg d es)))) by reflexivity.
                now apply ordinary_based_entries_weaken, ordinary_based_entries_weaken.
          -- intros k G u v h t u' earlier next ones prefix_any prefix_premises
               prefix_src prefix_tgt _ prefix_h prefix_identity.
             assert (supported : ordinary_based_entries (next :: earlier)).
             {
               pose proof (ordinary_based_entries_substitution (shift_variables k) (e :: es) shape) as image.
               rewrite substitute_entries_cons in image. unfold next, earlier.
               now rewrite CheckedSignaturePrefixes.weakened_entries_eq.
             }
             assert (next_width : entry_size next = 1).
             { unfold next, sub_entry. now rewrite entry_size_tr. }
             assert (below : length earlier <= length es) by (unfold earlier; now rewrite covered_predecessor_width).
             exact (Logic.proj1 (covered_step_component Σ G d earlier next (length es) u v h t u'
               checked available below supported next_width prefix_any prefix_premises prefix_src prefix_tgt
               prefix_h prefix_identity)).
        * intros j bound. replace j with 0 by lia. cbv zeta. intros prefix_formed.
          cbn [entry_identity_prefix seq fold_left]. rewrite entry_width in identity |- *.
          exact (Logic.proj2 (covered_step_component Σ Γ d es e (length es) σ σ (one_mor d es σ) x x
            checked available (Nat.le_refl _) shape entry_width any premises source source identity identity)).
  }
  now apply (built (length entries0)).
Qed.

Definition ordinary_based_entry (e : entry) : Prop :=
  match e with carrier | proj _ | el _ _ | field _ _ | over _ => True | _ => False end.

Theorem ordinary_based_entries_from_placement bz es :
  all_entries AnySignature [] [] bz es -> Forall ordinary_based_entry es -> ordinary_based_entries es.
Proof.
  induction es as [|e es IH]; intros placed shape; [constructor|].
  inversion placed as [|? ? ? ? ? ? prior head]; subst.
  apply Forall_cons_iff in shape as [entry_shape tail_shape].
  specialize (IH prior tail_shape).
  destruct e as [|B|v s|A R|w| | | | | |]; try contradiction.
  - now apply ordinary_based_carrier.
  - now apply ordinary_based_projection.
  - now apply ordinary_based_el.
  - inversion head as [| | |? ? ? ? ? ? ? _ based records boundaries _| | | | | | |]; subst.
    inversion boundaries as [m vis hid base tail Xs Z mode inputs target safe| |]; subst; try discriminate.
    rewrite app_nil_r in inputs, target.
    apply ordinary_based_field; [exact IH|exact based| |now apply (covariance_without_base es bz)].
    apply operation_sources_from_recorded; [exact records|].
    intros X r member record. apply operation_source_from_covariance; [|exact record].
    apply (covariance_without_base es bz).
    exact (Logic.proj1 (Forall_forall _ _) inputs X member).
  - assert (declared : exists A R older, es = field A R :: older)
      by (inversion head; now do 3 eexists).
    destruct declared as (A & R & older & ->). now apply ordinary_based_over.
Qed.

Fixpoint plain_based_entries (es : list entry) : Prop :=
  match es with
  | [] => True
  | carrier :: earlier | proj _ :: earlier | el _ _ :: earlier | over _ :: earlier => plain_based_entries earlier
  | field A R :: earlier =>
    plain_based_entries earlier /\
    Forall2 (fun X r => r <> None -> plain_operation_object earlier X) (fst (base_type A)) R /\
    plain_operation_object earlier (snd (base_type A))
  | _ => False
  end.

Lemma ordinary_based_entries_from_plain bz es :
  all_entries AnySignature [] [] bz es -> plain_based_entries es -> ordinary_based_entries es.
Proof.
  induction es as [|e es IH]; intros placed plain; [constructor|].
  inversion placed as [|? ? ? ? ? ? prior entry]; subst.
  destruct e as [|B|v s|A R|w| | | | | |]; cbn [plain_based_entries] in plain; try contradiction.
  - now apply ordinary_based_carrier, IH.
  - now apply ordinary_based_projection, IH.
  - now apply ordinary_based_el, IH.
  - destruct plain as (earlier & source_shapes & target_shape).
    destruct (plain_field_placement_guards bz es A R placed source_shapes target_shape) as [records _].
    assert (multimap : of_maps A) by now inversion entry.
    assert (between_shapes : between AnySignature [] [] bz es (fst (base_type A)) (snd (base_type A)))
      by now inversion entry.
    apply ordinary_based_field; [now apply IH|exact multimap|exact records|].
    apply (plain_operation_covariance es bz); [exact target_shape|].
    inversion between_shapes; try discriminate. now rewrite app_nil_r in *.
  - assert (declared : exists A R older, es = field A R :: older) by (inversion entry; now do 3 eexists).
    destruct declared as (A & R & older & ->). now apply ordinary_based_over, IH.
Qed.


Theorem ordinary_based_morphism_contraction_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> ordinary_based_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked shape. apply morphism_contraction_formation_from_checked_prefixes; [exact checked|].
  intros any. split; apply ordinary_based_signature_morphism_formation; try assumption.
  now apply ordinary_based_entries_weaken.
Qed.

Theorem plain_based_morphism_contraction_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> plain_based_entries es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked plain. apply morphism_contraction_formation_from_checked_prefixes; [exact checked|].
  intros any. destruct (any_signature_entries _ any) as [bz placed].
  pose proof (ordinary_based_entries_from_plain bz es placed plain) as shape.
  split; apply ordinary_based_signature_morphism_formation; try assumption.
  now apply ordinary_based_entries_weaken.
Qed.

Definition based_carrier_entry e : Prop :=
  match e with carrier | proj _ | el _ _ => True | _ => False end.

Local Lemma based_carrier_entries_weaken d k es :
  Forall based_carrier_entry es -> Forall based_carrier_entry (entries (wk_sg k (Sg d es))).
Proof.
  rewrite CheckedSignaturePrefixes.weakened_entries_eq. induction 1 as [|e es shape tail IH].
  - constructor.
  - rewrite substitute_entries_cons. constructor; [now destruct e|exact IH].
Qed.

Theorem plain_based_signature_morphism_formation Σ d es :
  definitions_ok Σ -> plain_based_entries es -> checked_signature_morphism_formation Σ d es.
Proof.
  intros checked plain Γ σ τ any premises source target.
  destruct (any_signature_entries _ any) as [bz placed].
  exact (ordinary_based_signature_morphism_formation Σ d es checked
    (ordinary_based_entries_from_plain bz es placed plain) Γ σ τ any premises source target).
Qed.

Local Lemma ordinary_based_entries_of_carriers es :
  Forall based_carrier_entry es -> ordinary_based_entries es.
Proof.
  induction 1 as [|e es entry _ IH]; [constructor|].
  destruct e; cbn [based_carrier_entry] in entry; try contradiction; now constructor.
Qed.

Theorem based_carrier_signature_morphism_formation Σ d es :
  definitions_ok Σ -> Forall based_carrier_entry es -> checked_signature_morphism_formation Σ d es.
Proof.
  intros checked shape. apply ordinary_based_signature_morphism_formation; [exact checked|].
  now apply ordinary_based_entries_of_carriers.
Qed.

Theorem based_carrier_morphism_contraction_formation Σ Γ d es σ T δ :
  definitions_ok Σ -> Forall based_carrier_entry es ->
  telescope_contracts Σ Γ (eMor (Sg d es) σ) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked shape. apply ordinary_based_morphism_contraction_formation; [exact checked|].
  now apply ordinary_based_entries_of_carriers.
Qed.

Lemma based_carrier_suffix_frames Σ Γ d es :
  definitions_ok Σ -> Forall based_carrier_entry es ->
  any_signature (Sg d es) -> Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  checked_suffix_frames Σ Γ d es.
Proof.
  intros checked shape any premises later earlier s <- source.
  destruct (checked_signature_suffix Σ Γ d later earlier any premises) as [any_tail premises_tail].
  apply Forall_app in shape as [_ tail].
  apply morphism_frame_from_checked_tail; try assumption.
  apply based_carrier_signature_morphism_formation; [exact checked|now apply based_carrier_entries_weaken].
Qed.

Theorem plain_field_component_after_based_carriers Σ Γ d es A R σ τ h x y :
  definitions_ok Σ -> Forall based_carrier_entry es ->
  any_signature (Sg d (field A R :: es)) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (field A R :: es))) ->
  Forall2 (fun X r => r <> None -> plain_operation_object es X) (fst (base_type A)) R ->
  plain_operation_object es (snd (base_type A)) ->
  derivable Σ (j_args Γ (x :: σ) (sg_ctx (field A R :: es))) ->
  derivable Σ (j_args Γ (y :: τ) (sg_ctx (field A R :: es))) ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (mor_ctx P σ τ ones)) ->
  derivable Σ (j_ty Γ (comp_ty d es (field A R) 0 (x :: σ) (y :: τ) h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (field A R) 0 (x :: σ) ones)
    (comp_ty d es (field A R) 0 (x :: σ) (x :: σ) ones ones)).
Proof.
  intros checked shape any premises plain_inputs plain_target full_source full_target P ones morphism.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (plain_field_placement_guards bz es A R placed plain_inputs plain_target) as [records guard].
  pose proof (any_signature_tail _ _ _ any) as any_tail.
  pose proof (checked_signature_premises_tail _ _ _ _ _ premises) as premises_tail.
  assert (source : derivable Σ (j_args Γ σ (sg_ctx es))).
  { apply arguments_ext_iff in full_source as [source _]. exact source. }
  assert (frames : checked_suffix_frames Σ Γ d es)
    by exact (based_carrier_suffix_frames Σ Γ d es checked shape any_tail premises_tail).
  assert (frame : derivable Σ (j_ctx (morphism_frame P σ ++ Γ))).
  { exact (frames [] es σ eq_refl source). }
  apply (checked_field_component_and_identity Σ Γ d es A R σ τ h x y
    checked any premises records guard full_source full_target); cbv zeta.
  - exact frame.
  - exact frames.
  - set (F := morphism_frame P σ). set (n := sg_size P + sg_mor P).
    set (W := wk_sg n P).
    change (checked_suffix_frames Σ (F ++ Γ) d (entries W)).
    assert (dir_W : W = Sg d (entries W)) by reflexivity.
    apply based_carrier_suffix_frames; [exact checked| | |].
    + unfold W, P. now apply based_carrier_entries_weaken.
    + rewrite <- dir_W. unfold W. rewrite ConeSubstitution.wk_sg_as_sub.
      now apply PlacesAmbientPlacement.any_signature_ambient_substitution.
    + rewrite <- dir_W. unfold W, n. rewrite <- (morphism_frame_width P σ).
      destruct (any_signature_entries _ any_tail) as [base tail_placed].
      exact (checked_signature_premises_weaken Σ Γ F AnySignature base d es checked frame tail_placed premises_tail).
  - exact morphism.
  - exact (Logic.proj2 (based_carrier_signature_morphism_formation Σ d es checked shape Γ σ σ
      any_tail premises_tail source source)).
Qed.
