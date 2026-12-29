(* Transport of structural judgments and of term rows with local premises. *)
From CaTTExp.Kernel Require Import Renaming Rules Scope.
From CaTTExp.Facts Require Import FiniteSubstitution SubstitutionInduction ArrowRuleSubstitution ContractionEndpointClosure
  ConeSubstitution ContractionNameSupport ContractionRank ContractionTypedSupport InverseResidualSubstitution RenamingSyntax
  LocalTypingActions NamedTermSubstitution Presupposition RenamingInduction
  SubstitutionJudgment SupportedSubstitution TypingScope.

Local Definition supported_ordinary_substitution_at Σ J : Prop :=
  match J with
  | j_ctx Γ =>
      forall Δ W f, supported_substitution Σ Γ Δ W f -> derivable Σ (j_ctx Δ)
  | j_ty Γ A =>
      forall Δ W f, supported_substitution Σ Γ Δ W f ->
        List.incl (ty_names (length Γ) A) W -> derivable Σ (j_ty Δ (sub_ty f A))
  | j_tm Γ t A =>
      forall Δ W f, supported_substitution Σ Γ Δ W f ->
        List.incl (endpoint_support Γ A t) W ->
        derivable Σ (j_tm Δ (sub f t) (sub_ty f A))
  | j_args Γ s T =>
      forall Δ W f, supported_substitution Σ Γ Δ W f ->
        List.incl (ambient_context_names (length Γ) T ++ argument_names (length Γ) s) W ->
        derivable Σ (j_args Δ (sub_args f s) (sub_ctx f T))
  | j_sub Γ s T =>
      forall Δ W f, supported_substitution Σ Γ Δ W f ->
        List.incl (argument_names (length Γ) s) W -> derivable Σ (j_sub Δ (sub_args f s) T)
  | j_side condition => derivable Σ (j_side condition)
  | j_natural _ _ _ _ => True
  end.

Definition supported_substitution_preserves_at Σ J : Prop :=
  match J with
  | j_natural Γ P C D =>
      displayed_natural P C D /\ Forall (derivable Σ) (natural_data_ok Γ D) /\
        Forall (supported_ordinary_substitution_at Σ) (natural_data_ok Γ D)
  | _ => supported_ordinary_substitution_at Σ J
  end.

Lemma supported_family_premises_ordinary Σ Γ fs :
  Forall (supported_substitution_preserves_at Σ) (families_ok Γ fs) <->
  Forall (supported_ordinary_substitution_at Σ) (families_ok Γ fs).
Proof.
  rewrite !Forall_forall. split; intros assumptions J member;
    pose proof (assumptions J member) as transport;
    unfold families_ok in member;
    apply in_flat_map in member as (F & _ & member);
    apply in_map_iff in member as (i & <- & _);
    exact transport.
Qed.

Lemma supported_natural_data_premises_ordinary Σ Γ D :
  Forall (supported_substitution_preserves_at Σ) (natural_data_ok Γ D) <->
  Forall (supported_ordinary_substitution_at Σ) (natural_data_ok Γ D).
Proof.
  unfold natural_data_ok.
  rewrite !Forall_app, supported_family_premises_ordinary.
  assert (empty : Forall (supported_substitution_preserves_at Σ) [] <->
    Forall (supported_ordinary_substitution_at Σ) []) by (split; constructor).
  destruct D as [|sources d F G]; [now rewrite empty|].
  rewrite !Forall_app, !Forall_map, !Forall_cons_iff, empty. reflexivity.
Qed.

Local Lemma supported_star_at Σ Γ :
  supported_substitution_preserves_at Σ (j_ty Γ star).
Proof.
  intros Δ W f typed _. eapply derive; [apply r_star|].
  constructor; [exact (supported_target_formed typed)|constructor].
Qed.

Local Lemma supported_maps_at Σ Γ Xs Z :
  Forall (supported_substitution_preserves_at Σ) (map (fun X => j_tm Γ X star) (Z :: Xs)) ->
  supported_substitution_preserves_at Σ (j_ty Γ (maps Xs Z)).
Proof.
  intros parts Δ W f typed used.
  eapply derive; [apply r_maps|constructor; [exact (supported_target_formed typed)|]].
  change (Forall (derivable Σ)
    (map (fun X => j_tm Δ X star) (map (sub f) (Z :: Xs)))).
  rewrite map_map, Forall_forall. rewrite Forall_forall in parts.
  intros J inside.
  apply in_map_iff in inside as (X & <- & listed).
  pose proof (parts (j_tm Γ X star) ltac:(apply in_map_iff; now exists X)) as IH.
  apply (IH Δ W f typed). unfold endpoint_support.
  rewrite ContractionTypedSupport.star_names_empty. cbn [app].
  intros x occurs. apply used, maps_support, in_flat_map. now exists X.
Qed.

Local Lemma supported_cell_at Σ Γ k g A t u :
  supported_substitution_preserves_at Σ (j_ty Γ A) ->
  supported_substitution_preserves_at Σ (j_tm Γ t A) ->
  supported_substitution_preserves_at Σ (j_tm Γ u A) ->
  derivable Σ (j_side (s_gap k g A)) ->
  supported_substitution_preserves_at Σ (j_ty Γ (cell k g A t u)).
Proof.
  intros base left right gap Δ W f typed used.
  eapply substitute_cell_row.
  - apply (base Δ W f typed). intros x in_base. apply used, cell_support, in_or_app. now left.
  - apply (left Δ W f typed). intros x premise. apply used, cell_support.
    unfold endpoint_support in premise. repeat rewrite in_app_iff in *. tauto.
  - apply (right Δ W f typed). intros x premise. apply used, cell_support.
    unfold endpoint_support in premise. repeat rewrite in_app_iff in *. tauto.
  - now apply (derivable_side_holds Σ).
Qed.

Local Lemma supported_arguments_empty_at Σ Γ :
  supported_substitution_preserves_at Σ (j_args Γ [] []).
Proof.
  intros Δ W f typed _. apply arguments_empty_iff. exact (supported_target_formed typed).
Qed.

Local Lemma supported_arguments_extend_at Σ Γ s T t A :
  definitions_ok Σ ->
  derivable Σ (j_args Γ (t :: s) (A :: T)) ->
  supported_substitution_preserves_at Σ (j_args Γ s T) ->
  supported_substitution_preserves_at Σ (j_tm Γ t (A[^ s])) ->
  supported_substitution_preserves_at Σ (j_args Γ (t :: s) (A :: T)).
Proof.
  intros checked args tail head Δ W f typed used.
  destruct (checked_arguments_scope Σ checked Γ (t :: s) (A :: T) args)
    as (_ & _ & [scope _] & sizes).
  injection sizes as width.
  apply substitute_arguments_extend_row; [exact width| |].
  - apply (tail Δ W f typed).
    intros x occurrence. apply used. cbn [ambient_context_names argument_names flat_map].
    repeat rewrite in_app_iff in *. tauto.
  - apply (head Δ W f typed). unfold endpoint_support.
    intros x occurrence. apply in_app_or in occurrence as [instantiated|term].
    + apply instantiation_support in instantiated; [|now rewrite width].
      rewrite width in instantiated. apply used.
      cbn [ambient_context_names argument_names flat_map].
      repeat rewrite in_app_iff in *. tauto.
    + apply used. cbn [ambient_context_names argument_names flat_map].
      repeat rewrite in_app_iff in *. tauto.
Qed.

Local Lemma supported_substitution_at Σ Γ s T :
  definitions_ok Σ -> derivable Σ (j_ctx T) ->
  supported_substitution_preserves_at Σ (j_args Γ s T) ->
  supported_substitution_preserves_at Σ (j_sub Γ s T).
Proof.
  intros checked target args Δ W f typed used.
  pose proof (checked_context_scope Σ checked T target) as closed.
  apply substitution_iff. split; [exact target|].
  rewrite <- (substitute_closed_context f T closed) at 1.
  apply (args Δ W f typed).
  now rewrite ContractionTypedSupport.ambient_names_closed_ctx.
Qed.

Local Lemma supported_var_at Σ Γ i A ps :
  rule_tm Σ Γ (var i) = Some (ps, A) ->
  supported_substitution_preserves_at Σ (j_tm Γ (var i) A).
Proof.
  intros row Δ W f typed used.
  eapply supported_substitution_variable_row; [exact typed| |exact row].
  apply used, in_or_app. right. apply endpoint_variable_name.
  cbn [rule_tm] in row. apply nth_error_Some.
  destruct (nth_error Γ i); [discriminate 1|discriminate row].
Qed.

Local Lemma supported_coherence_at Σ Γ T A s B ps :
  definitions_ok Σ -> rule_tm Σ Γ (coh T A s) = Some (ps, B) ->
  Forall (derivable Σ) ps -> Forall (supported_substitution_preserves_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (coh T A s) B).
Proof.
  intros checked [= <- <-] premises IH Δ W f typed used.
  apply substitute_coherence_row.
  - exact checked.
  - exact (Forall_inv premises).
  - exact (Forall_inv (Forall_inv_tail premises)).
  - apply (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) Δ W f typed).
    intros x inside. apply used, in_or_app. right. now apply coherence_names.
Qed.

Local Lemma supported_operation_at Σ Γ h s B ps :
  definitions_ok Σ -> rule_tm Σ Γ (op h s) = Some (ps, B) ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (op h s) B).
Proof.
  intros checked row IH Δ W f typed used.
  cbn [rule_tm] in row. destruct (symbol Σ h) as [[T A]|] eqn:lookup; [|discriminate].
  injection row as <- <-.
  eapply substitute_operation_row; [exact checked|exact lookup|].
  apply (Forall_inv IH Δ W f typed).
  intros x inside. apply used, in_or_app. right. now apply operation_names.
Qed.

Definition local_typing_names (Γ : list ty) J :=
  match J with
  | j_ty _ A => ty_names (length Γ) A
  | j_tm _ t A => endpoint_support Γ A t
  | _ => []
  end.

Lemma local_typing_name_bound Γ J x :
  In x (local_typing_names Γ J) -> x < length Γ.
Proof.
  destruct J; cbn [local_typing_names]; intros used; try contradiction.
  - exact (ty_name_bound _ _ _ used).
  - apply in_app_or in used as [type|term].
    + exact (ty_name_bound _ _ _ type).
    + exact (tm_name_bound _ _ _ term).
Qed.

Lemma fixed_local_premise_omits_name Γ J x :
  x < length Γ -> substitute_local_judgment Γ (omit_name x) J = Some J ->
  ~ In x (local_typing_names Γ J).
Proof.
  intros within. destruct J; cbn [local_typing_names]; try tauto.
  - intros [= _ fixed]. now apply (Logic.proj2 (ty_name_detection _ _ _ within)).
  - intros [= _ term type]. unfold endpoint_support. rewrite in_app_iff.
    pose proof (Logic.proj2 (ty_name_detection _ _ _ within) type) as outside_type.
    pose proof (Logic.proj2 (tm_name_detection _ _ _ within) term) as outside_term.
    tauto.
Qed.

Lemma local_row_premise_names Σ Γ t A ps :
  rule_tm Σ Γ t = Some (ps, A) ->
  (forall f, local_row_substitution Σ Γ Γ f t) ->
  forall J, In J ps ->
  List.incl (local_typing_names Γ J) (tm_names (length Γ) t).
Proof.
  intros row stable J member x used.
  destruct (in_dec Nat.eq_dec x (tm_names (length Γ) t)) as [inside|outside]; [exact inside|].
  exfalso. pose proof (local_typing_name_bound _ _ _ used) as within.
  pose proof (Logic.proj1 (tm_name_detection _ _ _ within) outside) as fixed.
  destruct (stable (omit_name x) _ _ row) as (qs & image & images).
  rewrite fixed, row in image. injection image as <- _.
  rewrite map_ext_in_iff in images.
  exact (fixed_local_premise_omits_name _ _ _ within (images J member) used).
Qed.

Local Lemma supported_local_premise Σ Γ Δ W f J image :
  supported_substitution Σ Γ Δ W f ->
  local_premise_in Γ J -> supported_substitution_preserves_at Σ J ->
  List.incl (local_typing_names Γ J) W ->
  substitute_local_judgment Δ f J = Some image ->
  derivable Σ image.
Proof.
  intros typed local IH used action.
  destruct J as [G|G A|G t A|G s T|G s T|guard|G P C]; try contradiction.
  - cbn [local_premise_in] in local. subst G. injection action as <-.
    exact (IH Δ W f typed used).
  - cbn [local_premise_in] in local. subst G. injection action as <-.
    exact (IH Δ W f typed used).
  - destruct guard as [k g A| | | | |]; try contradiction.
    injection action as <-.
    eapply derive; [apply r_side, substitute_gap, (derivable_side_holds Σ), IH | constructor].
Qed.

Lemma supported_local_premises Σ Γ Δ W f ps qs :
  supported_substitution Σ Γ Δ W f ->
  Forall (local_premise_in Γ) ps -> Forall (supported_substitution_preserves_at Σ) ps ->
  (forall J, In J ps -> List.incl (local_typing_names Γ J) W) ->
  map (substitute_local_judgment Δ f) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros typed local. revert qs.
  induction local as [|J ps local locals IH]; intros [|image qs] hypotheses used action;
    cbn [map] in action; try discriminate; [constructor|].
  injection action as premise_action tail_action. constructor.
  - eapply supported_local_premise; [exact typed | exact local | exact (Forall_inv hypotheses) | |exact premise_action].
    apply used. now left.
  - apply IH; [exact (Forall_inv_tail hypotheses)| |exact tail_action].
    intros K member. apply used. now right.
Qed.

Lemma supported_local_term_row Σ Γ t A ps :
  rule_tm Σ Γ t = Some (ps, A) ->
  Forall (local_premise_in Γ) ps -> Forall (supported_substitution_preserves_at Σ) ps ->
  (forall Δ f, local_row_substitution Σ Γ Δ f t) ->
  supported_substitution_preserves_at Σ (j_tm Γ t A).
Proof.
  intros row local IH stable Δ W f typed used.
  destruct (stable Δ f _ _ row) as (qs & image & images).
  eapply derive; [apply r_tm; exact image|].
  apply (supported_local_premises Σ Γ Δ W f ps qs typed local IH); [|exact images].
  intros J member x inside. apply used, in_or_app. right.
  exact (local_row_premise_names Σ Γ t A ps row (stable Γ) J member x inside).
Qed.

Definition supported_context_suffix_at Σ J : Prop :=
  forall E Γ Δ F W f, In (E ++ F ++ Γ) (judgment_contexts J) ->
    supported_substitution Σ Γ Δ W f ->
    List.incl (ambient_context_names (length Γ) F) W ->
    derivable Σ (j_ctx (sub_ctx f F ++ Δ)).

Local Lemma supported_context_suffix_premise Σ ps J :
  Forall (supported_context_suffix_at Σ) ps -> In J ps -> supported_context_suffix_at Σ J.
Proof. rewrite Forall_forall. auto. Qed.

Lemma supported_type_under_frame Σ Γ Δ W f F A :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_substitution Σ Γ Δ W f ->
  List.incl (ambient_context_names (length Γ) F) W ->
  List.incl (ambient_type_names (length Γ) (length F) A) W ->
  derivable Σ (j_ctx (F ++ Γ)) -> derivable Σ (j_ctx (sub_ctx f F ++ Δ)) ->
  supported_substitution_preserves_at Σ (j_ty (F ++ Γ) A) ->
  derivable Σ (j_ty (sub_ctx f F ++ Δ) (sub_ty (up_sub (length F) f) A)).
Proof.
  intros checked weaken typed frame motive source target IH.
  eapply IH.
  - exact (supported_substitution_prefix Σ Γ Δ W f F checked weaken typed frame source target).
  - now apply ambient_type_names_to_frame.
Qed.

Local Lemma supported_context_suffix_step Σ J ps :
  definitions_ok Σ -> typed_term_weakening Σ -> rule Σ J ps -> Forall (derivable Σ) ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  Forall (supported_context_suffix_at Σ) ps -> supported_context_suffix_at Σ J.
Proof.
  intros checked weaken row premises transport suffixes.
  destruct row as [|Ω A|Ω|Ω Xs Z|Ω k g A t u|Ω|Ω s T t A|Ω s T|Ω t A ps table|guard holds|Ω P C D valid];
    intros E Γ Δ F W f member typed frame; cbn [judgment_contexts] in member; try contradiction.
  - destruct member as [empty|[]]. symmetry in empty.
    apply app_eq_nil in empty as [_ empty]. apply app_eq_nil in empty as [-> _].
    exact (supported_target_formed typed).
  - destruct member as [shape|[]]. destruct E as [|B E].
    + cbn [app] in shape. destruct F as [|B F]; [exact (supported_target_formed typed)|].
      injection shape as same shape. subst B. cbn [sub_ctx].
      assert (tail_frame : List.incl (ambient_context_names (length Γ) F) W).
      { intros x used. apply frame, in_or_app. now right. }
      assert (head_frame : List.incl (ambient_type_names (length Γ) (length F) A) W).
      { intros x used. apply frame, in_or_app. now left. }
      subst Ω.
      assert (target : derivable Σ (j_ctx (sub_ctx f F ++ Δ))).
      { exact (Forall_inv suffixes [] Γ Δ F W f (or_introl eq_refl) typed tail_frame). }
      assert (source : derivable Σ (j_ctx (F ++ Γ))).
      { exact (type_context Σ (F ++ Γ) A (Forall_inv premises)). }
      eapply derive; [apply r_ext|constructor; [|constructor]].
      exact (supported_type_under_frame Σ Γ Δ W f F A checked weaken typed tail_frame head_frame
        source target (Forall_inv transport)).
    + injection shape as _ shape.
      exact (Forall_inv suffixes E Γ Δ F W f (or_introl shape) typed frame).
  - exact (Forall_inv suffixes E Γ Δ F W f member typed frame).
  - exact (Forall_inv suffixes E Γ Δ F W f member typed frame).
  - exact (Forall_inv suffixes E Γ Δ F W f member typed frame).
  - exact (Forall_inv suffixes E Γ Δ F W f member typed frame).
  - exact (Forall_inv suffixes E Γ Δ F W f member typed frame).
  - destruct member as [source|[target|[]]].
    + exact (Forall_inv (Forall_inv_tail suffixes) E Γ Δ F W f (or_introl source) typed frame).
    + exact (Forall_inv suffixes E Γ Δ F W f (or_introl target) typed frame).
  - destruct member as [shape|[]].
    apply rule_tm_iff in table.
    destruct (Presupposition.term_rule_context Σ Ω t A ps table)
      as (D & premise & listed & context).
    apply (supported_context_suffix_premise Σ ps premise suffixes listed (D ++ E) Γ Δ F W f);
      [now rewrite <- app_assoc, <- shape|exact typed|exact frame].
Qed.

Definition remaining_supported_substitution_steps Σ : Prop :=
  forall Γ t A ps,
    (match t with var _ | coh _ _ _ | op _ _ | inv _ _ _ _ _ _ _ _ _ _ |
       arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _ => False | _ => True end) ->
    rule_tm Σ Γ t = Some (ps, A) -> Forall (derivable Σ) ps ->
    Forall (supported_substitution_preserves_at Σ) ps ->
    Forall (supported_context_suffix_at Σ) ps ->
    supported_substitution_preserves_at Σ (j_tm Γ t A).

Theorem derivable_supported_substitution Σ :
  definitions_ok Σ -> typed_term_weakening Σ -> remaining_supported_substitution_steps Σ ->
  forall J, derivable Σ J ->
  supported_substitution_preserves_at Σ J /\ supported_context_suffix_at Σ J.
Proof.
  intros checked weaken remaining. apply derivable_induction.
  intros J ps row premises IH.
  assert (transport : Forall (supported_substitution_preserves_at Σ) ps).
  { eapply Forall_impl; [|exact IH]. intros K. apply Logic.proj1. }
  assert (suffixes : Forall (supported_context_suffix_at Σ) ps).
  { eapply Forall_impl; [|exact IH]. intros K. apply Logic.proj2. }
  split; [|exact (supported_context_suffix_step Σ J ps checked weaken row premises transport suffixes)].
  destruct row as [|Γ A|Γ|Γ Xs Z|Γ k g A t u|Γ|Γ s T t A|Γ s T|Γ t A ps table|guard holds|Γ P C D valid].
  - intros Δ W f typed. exact (supported_target_formed typed).
  - intros Δ W f typed. exact (supported_target_formed typed).
  - apply supported_star_at.
  - apply supported_maps_at. exact (Forall_inv_tail transport).
  - apply supported_cell_at.
    + exact (Forall_inv transport).
    + exact (Forall_inv (Forall_inv_tail transport)).
    + exact (Forall_inv (Forall_inv_tail (Forall_inv_tail transport))).
    + exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail transport)))).
  - apply supported_arguments_empty_at.
  - apply supported_arguments_extend_at; [exact checked| |exact (Forall_inv transport)|].
    + exact (derive Σ _ _ (r_args_ext Σ Γ s T t A) premises).
    + exact (Forall_inv (Forall_inv_tail transport)).
  - apply supported_substitution_at; [exact checked|exact (Forall_inv premises)|].
    exact (Forall_inv (Forall_inv_tail transport)).
  - apply rule_tm_iff in table.
    destruct t as [i|T B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i
                  |Xs Ys B bs p q r i|left B C Ws t i].
    + eapply supported_var_at. exact table.
    + eapply supported_coherence_at; [exact checked|exact table|exact premises|exact transport].
    + eapply supported_operation_at; [exact checked|exact table|exact transport].
    + exact (remaining Γ (con E C p s) A ps I table premises transport suffixes).
    + exact (remaining Γ (conb E C p) A ps I table premises transport suffixes).
    + eapply supported_local_term_row; [exact table| |exact transport|].
      * exact (inverse_premises_local Σ Γ b g B x y t s s' l r A ps table).
      * intros Δ f. apply inverse_row_substitution.
    + exact (remaining Γ (gen P i) A ps I table premises transport suffixes).
    + exact (remaining Γ (lft P s i) A ps I table premises transport suffixes).
    + eapply supported_local_term_row; [exact table| |exact transport|].
      * exact (arrow_premises_local Σ Γ Xs Ys B bs p q r i A ps table).
      * intros Δ f. apply arrow_row_substitution.
    + eapply supported_local_term_row; [exact table| |exact transport|].
      * exact (residual_premises_local Σ Γ left B C Ws t i A ps table).
      * intros Δ f. apply residual_row_substitution.
  - eapply derive; [apply r_side, holds|constructor].
  - split; [exact valid|]. split; [exact premises|].
    now apply supported_natural_data_premises_ordinary.
Qed.
