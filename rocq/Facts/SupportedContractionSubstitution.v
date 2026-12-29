(* Support-restricted substitution of contraction bodies and terms. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ConeSubstitution ContractionNameSupport ContractionRank ContractionTelescopeSupport
  ContractionTypedSupport NamedTermSubstitution Presupposition RenamingContractions RenamingSyntax
  RuleWidths SubstitutionContractions SubstitutionInduction SubstitutionJudgment
  SupportedSubstitution SupportedSubstitutionRows TypingScope.

Local Lemma local_telescope_names_cover Γ E K :
  contracts_to Γ E = Some K ->
  (forall f, local_contraction_substitution Γ Γ f E) ->
  List.incl (ambient_context_names (length Γ) (telescope K)) (telescope_names (length Γ) E) /\
  List.incl (argument_names (length Γ) (point_ K)) (telescope_names (length Γ) E) /\
  (forall J, In J (premises K) -> List.incl (local_typing_names Γ J) (telescope_names (length Γ) E)).
Proof.
  intros row commute.
  assert (fixed : forall x, x < length Γ -> ~ In x (telescope_names (length Γ) E) ->
    map (substitute_local_judgment Γ (omit_name x)) (premises K) = map Some (premises K) /\
    sub_ctx (omit_name x) (telescope K) = telescope K /\
    sub_args (omit_name x) (point_ K) = point_ K).
  { intros x within outside.
    pose proof (Logic.proj1 (telescope_name_detection _ _ _ within) outside) as same.
    pose proof (commute (omit_name x)) as image.
    unfold local_contraction_substitution in image. rewrite same, row in image.
    cbn [option_map] in image. injection image as images telescope_image point_image.
    now repeat split. }
  split; [|split].
  - apply (ContractionTelescopeSupport.name_inclusion_from_fixed (length Γ));
      [apply ContractionTelescopeSupport.ambient_context_name_bound|].
    intros x within outside. apply (Logic.proj2 (ambient_context_name_detection _ _ _ within)).
    exact (Logic.proj1 (Logic.proj2 (fixed x within outside))).
  - apply (ContractionTelescopeSupport.name_inclusion_from_fixed (length Γ)); [apply argument_name_bound|].
    intros x within outside. apply (Logic.proj2 (argument_name_detection _ _ _ within)).
    exact (Logic.proj2 (Logic.proj2 (fixed x within outside))).
  - intros J member.
    apply (ContractionTelescopeSupport.name_inclusion_from_fixed (length Γ));
      [apply SupportedSubstitutionRows.local_typing_name_bound|].
    intros x within outside.
    pose proof (Logic.proj1 (fixed x within outside)) as images.
    rewrite map_ext_in_iff in images.
    exact (SupportedSubstitutionRows.fixed_local_premise_omits_name Γ J x within (images J member)).
Qed.

(* The input action includes the support of its computed display and point.
   The motive and the guard are checked separately below. *)
Definition supported_contraction_input Σ E : Prop :=
  forall Γ Δ W f K, supported_substitution Σ Γ Δ W f ->
    contracts_to Γ E = Some K ->
    List.incl (telescope_names (length Γ) E) W ->
    Forall (derivable Σ) (premises K) ->
    Forall (supported_substitution_preserves_at Σ) (premises K) ->
    Forall (supported_context_suffix_at Σ) (premises K) ->
    exists K', contracts_to Δ (sub_tel f E) = Some K' /\
      telescope K' = sub_ctx f (telescope K) /\
      point_ K' = sub_args f (point_ K) /\
      Forall (derivable Σ) (premises K') /\
      List.incl (ambient_context_names (length Γ) (telescope K)) W /\
      List.incl (argument_names (length Γ) (point_ K)) W.

Lemma supported_local_contraction_input Σ E :
  local_contraction_renaming Σ E -> supported_contraction_input Σ E.
Proof.
  intros [commute [local _]] Γ Δ W f K typed row input _ IH _.
  pose proof (local_telescope_names_cover Γ E K row (commute Γ Γ))
    as (display_support & point_support & core_support).
  pose proof (commute Γ Δ f) as images.
  unfold local_contraction_substitution in images. rewrite row in images.
  destruct (contracts_to Δ (sub_tel f E)) as [K'|] eqn:image; [|discriminate].
  cbn [option_map] in images. injection images as core_image telescope_image point_image.
  exists K'. split; [reflexivity|]. split; [now symmetry|]. split; [now symmetry|].
  split.
  - eapply supported_local_premises; [exact typed|exact (local Γ K row)|exact IH| |exact core_image].
    intros J member x used. exact (input x (core_support J member x used)).
  - split; intros x used.
    + now apply input, display_support.
    + now apply input, point_support.
Qed.

Definition supported_contraction_guard Σ M : Prop :=
  forall Γ Δ W f K K' C,
    supported_substitution Σ Γ Δ W f ->
    contracts_to Γ (motive_tel M) = Some K ->
    contracts_to Δ (motive_tel (sub_motive f M)) = Some K' ->
    telescope K' = sub_ctx f (telescope K) ->
    List.incl (motive_names (length Γ) M) W ->
    List.incl (ambient_context_names (length Γ) (telescope K)) W ->
    List.incl (ambient_type_names (length Γ) (tel_size (motive_tel M)) C) W ->
    derivable Σ (j_ty (telescope K ++ Γ) C) ->
    derivable Σ (j_ty (telescope K' ++ Δ) (sub_ty (up_sub (tel_size (motive_tel M)) f) C)) ->
    derivable Σ (motive_condition Γ K M C) ->
    supported_substitution_preserves_at Σ (motive_condition Γ K M C) ->
    derivable Σ (motive_condition Δ K' (sub_motive f M) (sub_ty (up_sub (tel_size (motive_tel M)) f) C)).

Lemma supported_nonmorphism_contraction_guard Σ E :
  (forall P s, E <> eMor P s) -> supported_contraction_guard Σ E.
Proof.
  intros ordinary Γ Δ W f K K' C _ row image _ _ _ _ _ _ guard _.
  exact (SubstitutionContractions.local_contraction_guard_substitution
    Σ Γ Δ E K K' f C ordinary row image guard).
Qed.

Local Lemma supported_contraction_body Σ Γ Δ W f M K C p :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_substitution Σ Γ Δ W f ->
  supported_contraction_input Σ (motive_tel M) ->
  supported_contraction_guard Σ M ->
  contracts_to Γ (motive_tel M) = Some K ->
  List.incl (contraction_head_names (length Γ) M C p) W ->
  contraction_body Σ Γ K M C p ->
  Forall (supported_substitution_preserves_at Σ)
    (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])]) ->
  Forall (supported_context_suffix_at Σ) (premises K) ->
  supported_context_suffix_at Σ (j_ty (telescope K ++ Γ) C) ->
  exists K', contracts_to Δ (sub_tel f (motive_tel M)) = Some K' /\
    telescope K' = sub_ctx f (telescope K) /\
    point_ K' = sub_args f (point_ K) /\
    contraction_body Σ Δ K' (sub_motive f M) (sub_ty (up_sub (tel_size (motive_tel M)) f) C) (sub f p) /\
    List.incl (ambient_context_names (length Γ) (telescope K)) W.
Proof.
  intros checked weaken typed transport guard row supported body IH input_suffixes motive_suffix.
  assert (input : List.incl (telescope_names (length Γ) (motive_tel M)) W).
  { intros x used. apply supported. now apply ContractionTelescopeSupport.head_support_contains_telescope. }
  assert (annotation : List.incl (ContractionTelescopeSupport.motive_names (length Γ) M) W).
  { intros x used. apply supported, in_or_app. left. apply in_or_app. now left. }
  assert (motive_names : List.incl (ambient_type_names (length Γ) (tel_size (motive_tel M)) C) W).
  { intros x used. apply supported. now apply ContractionTelescopeSupport.head_support_contains_motive. }
  unfold contraction_body in body. apply Forall_app in body as [core body].
  apply Forall_app in IH as [core_IH IH].
  destruct (transport Γ Δ W f K typed row input core core_IH input_suffixes)
    as (K' & image & telescope_image & point_image & core_image & frame & point_support).
  pose proof (contraction_telescope_length _ _ _ row) as tel_width.
  pose proof (contraction_point_length _ _ _ row) as point_width.
  assert (motive_image : derivable Σ
    (j_ty (telescope K' ++ Δ) (sub_ty (up_sub (tel_size (motive_tel M)) f) C))).
  { rewrite telescope_image, <- tel_width.
    eapply supported_type_under_frame; [exact checked|exact weaken|exact typed|exact frame|
      now rewrite tel_width| | |exact (Forall_inv IH)].
    - exact (type_context Σ _ _ (Forall_inv body)).
    - exact (motive_suffix [] Γ Δ (telescope K) W f (or_introl eq_refl) typed frame). }
  exists K'. split; [exact image|]. split; [exact telescope_image|].
  split; [exact point_image|]. split; [|exact frame].
  apply Forall_app. split; [exact core_image|].
  constructor; [exact motive_image|]. constructor.
  - exact (guard Γ Δ W f K K' C typed row
      ltac:(now rewrite motive_tel_substitution) telescope_image annotation frame motive_names
      (Forall_inv body) motive_image (Forall_inv (Forall_inv_tail body))
      (Forall_inv (Forall_inv_tail IH))).
  - constructor; [|constructor].
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail IH))) as point_IH.
    assert (point_names : List.incl (endpoint_support Γ (C[^ point_ K]) p) W).
    { intros x used. apply in_app_or in used as [base|term].
      - assert (scope : scoped_ty (length (point_ K) + length Γ) C).
        { rewrite point_width, <- tel_width, <- length_app.
          exact (Logic.proj2 (checked_type_scope Σ checked _ _ (Forall_inv body))). }
        apply instantiation_support in base; [|exact scope].
        apply in_app_or in base as [at_point|at_motive].
        + now apply point_support.
        + apply motive_names. now rewrite <- point_width.
      - apply supported. apply in_or_app. now right. }
    pose proof (point_IH Δ W f typed point_names) as derived.
    now rewrite subst_instantiated_type, point_width, <- point_image in derived.
Qed.

Lemma supported_con_at Σ Γ M C p s A ps :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_contraction_input Σ (motive_tel M) ->
  supported_contraction_guard Σ M ->
  rule_tm Σ Γ (con M C p s) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  Forall (supported_context_suffix_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (con M C p s) A).
Proof.
  intros checked weaken transport guard row premises IH suffixes Δ W f typed support.
  cbn [rule_tm] in row.
  destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate].
  injection row as <- <-.
  assert (used : List.incl (contraction_head_names (length Γ) M C p ++ argument_names (length Γ) s) W).
  { intros x used. apply support, in_or_app. right. now apply contraction_term_names. }
  assert (head : List.incl (contraction_head_names (length Γ) M C p) W).
  { intros x present. apply used, in_or_app. now left. }
  apply Forall_app in premises as [core premises].
  apply Forall_app in IH as [core_IH IH].
  apply Forall_app in suffixes as [core_suffixes suffixes].
  assert (body : contraction_body Σ Γ K M C p).
  { unfold contraction_body. apply Forall_app. split; [exact core|].
    constructor; [exact (Forall_inv premises)|].
    constructor; [exact (Forall_inv (Forall_inv_tail premises))|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises)))|constructor]. }
  assert (body_IH : Forall (supported_substitution_preserves_at Σ)
      (Rules.premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])])).
  { apply Forall_app. split; [exact core_IH|].
    constructor; [exact (Forall_inv IH)|].
    constructor; [exact (Forall_inv (Forall_inv_tail IH))|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)))|constructor]. }
  destruct (supported_contraction_body Σ Γ Δ W f M K C p checked weaken typed transport guard contracted head body
    body_IH core_suffixes (Forall_inv suffixes)) as (K' & image & telescope_image & _ & common & display).
  assert (width : length s = tel_size (motive_tel M)).
  { rewrite <- (contraction_telescope_length _ _ _ contracted).
    apply (arguments_length Σ Γ s).
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail premises)))). }
  rewrite SubstitutionContractions.substitute_con_syntax, subst_instantiated_type, width.
  unfold contraction_body in common. apply Forall_app in common as [renamed tail].
  eapply derive.
  - apply r_tm. cbn [rule_tm]. now rewrite motive_tel_substitution, image.
  - apply Forall_app. split; [exact renamed|].
    constructor; [exact (Forall_inv tail) |].
    constructor; [exact (Forall_inv (Forall_inv_tail tail)) |].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail tail))) |].
    constructor; [|constructor]. rewrite telescope_image.
    apply (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail IH))) Δ W f typed).
    intros x present. apply in_app_or in present as [in_display|in_args].
    + now apply display.
    + apply used, in_or_app. now right.
Qed.

Lemma supported_conb_at Σ Γ M C p A ps :
  definitions_ok Σ -> typed_term_weakening Σ -> supported_contraction_input Σ (motive_tel M) ->
  supported_contraction_guard Σ M ->
  rule_tm Σ Γ (conb M C p) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall (supported_substitution_preserves_at Σ) ps ->
  Forall (supported_context_suffix_at Σ) ps ->
  supported_substitution_preserves_at Σ (j_tm Γ (conb M C p) A).
Proof.
  intros checked weaken transport guard row premises IH suffixes Δ W f typed support.
  cbn [rule_tm] in row.
  destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate].
  injection row as <- <-.
  assert (head : List.incl (contraction_head_names (length Γ) M C p) W).
  { intros x present. apply support, in_or_app. right. now apply contraction_beta_names. }
  apply Forall_app in suffixes as [core_suffixes suffixes].
  destruct (supported_contraction_body Σ Γ Δ W f M K C p checked weaken typed transport guard contracted head premises
    IH core_suffixes (Forall_inv suffixes)) as (K' & image & _ & point_image & common & _).
  rewrite SubstitutionContractions.substitute_conb_syntax, subst_eqT, subst_instantiated_type,
    (contraction_point_length _ _ _ contracted).
  rewrite SubstitutionContractions.substitute_con_syntax, <- point_image.
  eapply derive; [apply r_tm; cbn [rule_tm]; now rewrite motive_tel_substitution, image | exact common].
Qed.

Definition signature_supported_substitution_steps Σ : Prop :=
  forall Γ t A ps,
    (match t with
     | gen _ _ | lft _ _ _ => True
     | con M _ _ _ | conb M _ _ =>
         match motive_tel M with eLift _ _ | eMor _ _ => True | _ => False end
     | _ => False
     end) ->
    rule_tm Σ Γ t = Some (ps, A) -> Forall (derivable Σ) ps ->
    Forall (supported_substitution_preserves_at Σ) ps ->
    Forall (supported_context_suffix_at Σ) ps ->
    supported_substitution_preserves_at Σ (j_tm Γ t A).

Theorem derivable_supported_substitution_from_signature_rows Σ :
  definitions_ok Σ -> typed_term_weakening Σ -> signature_supported_substitution_steps Σ ->
  forall J, derivable Σ J ->
  supported_substitution_preserves_at Σ J /\ supported_context_suffix_at Σ J.
Proof.
  intros checked weaken signatures. apply derivable_supported_substitution; [exact checked|exact weaken|].
  intros Γ t A ps unsupported row premises IH suffixes.
  destruct t as [i|T B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i
                |Xs Ys B bs p q r i|left B C Ws t i]; try contradiction.
  - destruct E as [E|P args sources d F G].
    2: exact (signatures Γ (con (family_motive P args sources d F G) C p s) A ps I row premises IH suffixes).
    destruct E as [left g B q|P args|P args|Xs Ys B bs x y z|left B Z Ws t].
    + eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, equality_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + exact (signatures Γ (con (eLift P args) C p s) A ps I row premises IH suffixes).
    + exact (signatures Γ (con (eMor P args) C p s) A ps I row premises IH suffixes).
    + eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, arrow_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + eapply supported_con_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, residual_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
  - destruct E as [E|P args sources d F G].
    2: exact (signatures Γ (conb (family_motive P args sources d F G) C p) A ps I row premises IH suffixes).
    destruct E as [left g B q|P args|P args|Xs Ys B bs x y z|left B Z Ws t].
    + eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, equality_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + exact (signatures Γ (conb (eLift P args) C p) A ps I row premises IH suffixes).
    + exact (signatures Γ (conb (eMor P args) C p) A ps I row premises IH suffixes).
    + eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, arrow_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
    + eapply supported_conb_at; [exact checked|exact weaken| | |exact row|exact premises|exact IH|exact suffixes].
      * apply supported_local_contraction_input, residual_local_contraction_renaming.
      * apply supported_nonmorphism_contraction_guard. discriminate.
  - exact (signatures Γ (gen P i) A ps I row premises IH suffixes).
  - exact (signatures Γ (lft P s i) A ps I row premises IH suffixes).
Qed.
