(* Dependency closure for a contraction motive, point and supplied arguments. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ConeSubstitution ContractionEndpointClosure
  ContractionNameSupport ContractionRank ContractionSignatureRecovery ContractionSignatureSupport
  ContractionTypedSupport NamedTermSubstitution NaturalityPremiseActions PlacesAmbientNaturality
  RenamingSyntax RuleWidths ScopeTraversal SubstitutionJudgment TypingScope.

Definition telescope_names n (E : tel) :=
  tm_names n (conb E star (coh [] star [])).

Lemma telescope_name_detection n E x :
  x < n -> (~ In x (telescope_names n E) <-> sub_tel (omit_name x) E = E).
Proof.
  intros within. unfold telescope_names. rewrite tm_name_detection by exact within.
  change (conb (sub_tel (omit_name x) E) star (coh [] star []) =
    conb E star (coh [] star []) <-> sub_tel (omit_name x) E = E).
  now split; intros [= ->].
Qed.

Local Lemma telescope_name_bound n E x : In x (telescope_names n E) -> x < n.
Proof. apply tm_name_bound. Qed.

Local Lemma ambient_type_name_bound n k C x : In x (ambient_type_names n k C) -> x < n.
Proof.
  intro used. apply ambient_type_name_membership in used.
  apply ty_name_bound in used. lia.
Qed.

Local Lemma ambient_context_name_bound n T x : In x (ambient_context_names n T) -> x < n.
Proof.
  induction T as [|C T IH]; [now intros []|].
  intros used. apply in_app_or in used as [head|tail].
  - exact (ambient_type_name_bound n (length T) C x head).
  - now apply IH.
Qed.

Definition motive_names n M :=
  tm_names n (conb M star (coh [] star [])).

Lemma motive_name_detection n M x :
  x < n -> (~ In x (motive_names n M) <-> sub_motive (omit_name x) M = M).
Proof.
  intro within. unfold motive_names. rewrite tm_name_detection by exact within.
  change (conb (sub_motive (omit_name x) M) star (coh [] star []) =
    conb M star (coh [] star []) <-> sub_motive (omit_name x) M = M).
  now split; intros [= ->].
Qed.

Definition contraction_head_names n M C p :=
  (motive_names n M ++ ambient_type_names n (tel_size (motive_tel M)) C) ++ tm_names n p.

Local Lemma contraction_head_name_bound n M C p x : In x (contraction_head_names n M C p) -> x < n.
Proof.
  intros used. unfold contraction_head_names in used. repeat rewrite in_app_iff in used.
  destruct used as [[in_motive|in_type]|in_point].
  - exact (tm_name_bound _ _ _ in_motive).
  - exact (ambient_type_name_bound _ _ _ _ in_type).
  - exact (tm_name_bound _ _ _ in_point).
Qed.

Local Lemma contraction_head_fixed n M C p x :
  x < n ->
  (~ In x (contraction_head_names n M C p) <->
   sub_motive (omit_name x) M = M /\
   sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C = C /\
   sub (omit_name x) p = p).
Proof.
  intros within. unfold contraction_head_names. repeat rewrite in_app_iff.
  pose proof (motive_name_detection n M x within) as motive.
  pose proof (ambient_type_name_detection n (tel_size (motive_tel M)) C x within) as type.
  pose proof (tm_name_detection n p x within) as point.
  tauto.
Qed.

Local Lemma name_inclusion_from_fixed n L R :
  (forall x, In x L -> x < n) ->
  (forall x, x < n -> ~ In x R -> ~ In x L) ->
  List.incl L R.
Proof.
  intros bounded transfer x used. destruct (in_dec Nat.eq_dec x R) as [here|outside]; [exact here|].
  exfalso. exact (transfer x (bounded x used) outside used).
Qed.

Lemma contraction_beta_names n M C p x :
  In x (tm_names n (conb M C p)) <-> In x (contraction_head_names n M C p).
Proof.
  split; revert x.
  - apply name_inclusion_from_fixed with (n := n); [apply tm_name_bound|].
    intros x within absent. apply (Logic.proj2 (tm_name_detection n (conb M C p) x within)).
    destruct (Logic.proj1 (contraction_head_fixed n M C p x within) absent) as (display & motive & point).
    change (conb (sub_motive (omit_name x) M) (sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C)
      (sub (omit_name x) p) = conb M C p).
    now rewrite display, motive, point.
  - apply name_inclusion_from_fixed with (n := n); [apply contraction_head_name_bound|].
    intros x within absent.
    pose proof (Logic.proj1 (tm_name_detection n (conb M C p) x within) absent) as fixed.
    change (conb (sub_motive (omit_name x) M) (sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C)
      (sub (omit_name x) p) = conb M C p) in fixed.
    injection fixed as display motive point.
    apply (Logic.proj2 (contraction_head_fixed n M C p x within)). now repeat split.
Qed.

Lemma contraction_term_names n M C p e x :
  In x (tm_names n (con M C p e)) <->
  In x (contraction_head_names n M C p ++ argument_names n e).
Proof.
  split; revert x.
  - apply name_inclusion_from_fixed with (n := n); [apply tm_name_bound|].
    intros x within absent. apply (Logic.proj2 (tm_name_detection n (con M C p e) x within)).
    rewrite in_app_iff in absent.
    destruct (Logic.proj1 (contraction_head_fixed n M C p x within) ltac:(tauto))
      as (display & motive & point).
    pose proof (Logic.proj1 (argument_name_detection n e x within) ltac:(tauto)) as args.
    change (con (sub_motive (omit_name x) M) (sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) e) = con M C p e).
    now rewrite display, motive, point, args.
  - apply name_inclusion_from_fixed with (n := n).
    { intros x used. apply in_app_or in used as [head|args].
      - exact (contraction_head_name_bound _ _ _ _ _ head).
      - exact (argument_name_bound _ _ _ args). }
    intros x within absent.
    pose proof (Logic.proj1 (tm_name_detection n (con M C p e) x within) absent) as fixed.
    change (con (sub_motive (omit_name x) M) (sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) e) = con M C p e) in fixed.
    injection fixed as display motive point args.
    rewrite in_app_iff. intros [head|ext].
    + apply (Logic.proj2 (contraction_head_fixed n M C p x within)); [|exact head].
      now repeat split.
    + exact (Logic.proj2 (argument_name_detection n e x within) args ext).
Qed.

Definition telescope_dependency_support Γ E K :=
  dependency_closed (original_dependencies Γ) (telescope_names (length Γ) E) /\
  List.incl (ambient_context_names (length Γ) (telescope K)) (telescope_names (length Γ) E) /\
  List.incl (argument_names (length Γ) (point_ K)) (telescope_names (length Γ) E).

Lemma telescope_dependency_support_from_fixed Γ E K :
  dependency_closed (original_dependencies Γ) (telescope_names (length Γ) E) ->
  (forall x, x < length Γ -> sub_tel (omit_name x) E = E ->
    sub_ctx (omit_name x) (telescope K) = telescope K /\
    sub_args (omit_name x) (point_ K) = point_ K) ->
  telescope_dependency_support Γ E K.
Proof.
  intros closed fixed. split; [exact closed|].
  assert (images : forall x, x < length Γ -> ~ In x (telescope_names (length Γ) E) ->
    sub_ctx (omit_name x) (telescope K) = telescope K /\
    sub_args (omit_name x) (point_ K) = point_ K).
  { intros x within absent. apply (fixed x within).
    exact (Logic.proj1 (telescope_name_detection _ _ _ within) absent). }
  split; apply name_inclusion_from_fixed with (n := length Γ).
  - apply ambient_context_name_bound.
  - intros x within outside. apply (Logic.proj2 (ambient_context_name_detection (length Γ) (telescope K) x within)).
    exact (Logic.proj1 (images x within outside)).
  - apply argument_name_bound.
  - intros x within outside. apply (Logic.proj2 (argument_name_detection (length Γ) (point_ K) x within)).
    exact (Logic.proj2 (images x within outside)).
Qed.

Lemma local_telescope_dependency_support Γ E K :
  contracts_to Γ E = Some K ->
  (forall f, local_contraction_substitution Γ Γ f E) ->
  dependency_closed (original_dependencies Γ) (telescope_names (length Γ) E) ->
  telescope_dependency_support Γ E K.
Proof.
  intros row action closed. apply telescope_dependency_support_from_fixed; [exact closed|].
  intros x within fixed.
  pose proof (action (omit_name x)) as commute. unfold local_contraction_substitution in commute.
  rewrite row, fixed, row in commute.
  cbn [option_map] in commute. injection commute as _ telescope_image point_image.
  exact (conj telescope_image point_image).
Qed.

Local Lemma motive_telescope_names n M :
  List.incl (telescope_names n (motive_tel M)) (motive_names n M).
Proof.
  apply name_inclusion_from_fixed with (n := n); [apply telescope_name_bound|].
  intros x within absent.
  apply (Logic.proj1 (motive_name_detection _ _ _ within)) in absent.
  apply (Logic.proj2 (telescope_name_detection _ _ _ within)).
  now rewrite <- motive_tel_substitution, absent.
Qed.

Local Lemma natural_data_premise_context Ω D J :
  In J (natural_data_ok Ω D) -> exists t A, J = j_tm Ω t A.
Proof.
  unfold natural_data_ok. rewrite in_app_iff. intros [family|boundary].
  - unfold families_ok in family. apply in_flat_map in family as (? & _ & family).
    apply in_map_iff in family as (? & <- & _). now eexists _, _.
  - destruct D as [|sources d F G]; try contradiction.
    apply in_app_or in boundary as [source|total].
    + apply in_map_iff in source as (? & <- & _). now eexists _, _.
    + cbn [In] in total. destruct total as [<-|[<-|[]]]; now eexists _, _.
Qed.

Local Definition motive_premise_names Γ T D :=
  flat_map (ContractionSignatureSupport.premise_names Γ) (natural_data_ok (T ++ Γ) D).

Local Lemma motive_premise_name_detection Γ T P C D x :
  displayed_natural P C D -> x < length Γ ->
  (~ In x (motive_premise_names Γ T D) <->
    sub_natural_data (up_sub (length T) (omit_name x)) D = D).
Proof.
  intros valid within. split.
  - intro omitted.
    apply (natural_data_fields_fixed (up_sub (length T) (omit_name x)) (T ++ Γ) P C D valid).
    apply Forall_forall. intros J member.
    destruct (natural_data_premise_context _ _ _ member) as (t & A & ->).
    assert (unused : ~ In x (ContractionSignatureSupport.premise_names Γ (j_tm (T ++ Γ) t A))).
    { intro used. apply omitted. unfold motive_premise_names. apply in_flat_map.
      exists (j_tm (T ++ Γ) t A). now split. }
    pose proof (Logic.proj1 (ContractionSignatureSupport.premise_name_detection Γ T t A x within) unused)
      as fixed.
    unfold fixed_ambient_fields in fixed. rewrite length_app, Nat.add_sub in fixed. exact fixed.
  - intros fixed used.
    unfold motive_premise_names in used. apply in_flat_map in used as (J & member & used).
    pose proof (natural_data_ok_substitution (T ++ Γ) (T ++ Γ)
      (up_sub (length T) (omit_name x)) P C D valid) as images.
    rewrite fixed in images.
    pose proof (ContractionSignatureRecovery.map_equality_at _ _ _ images J member) as image.
    destruct (natural_data_premise_context _ _ _ member) as (t & A & ->).
    apply (Logic.proj2 (ContractionSignatureSupport.premise_name_detection Γ T t A x within)); [|exact used].
    cbn [substitute_local_judgment] in image. injection image as fixed_term fixed_type.
    unfold fixed_ambient_fields, fixed_typing_fields.
    rewrite length_app, Nat.add_sub. now split.
Qed.

Local Lemma motive_names_split Γ T M P C x :
  length T = tel_size (motive_tel M) ->
  displayed_natural P C (motive_data M) ->
  x < length Γ ->
  (In x (motive_names (length Γ) M) <->
   In x (telescope_names (length Γ) (motive_tel M) ++ motive_premise_names Γ T (motive_data M))).
Proof.
  intros width valid within.
  assert (image :
    sub_motive (omit_name x) M = M <->
    sub_tel (omit_name x) (motive_tel M) = motive_tel M /\
    sub_natural_data (up_sub (length T) (omit_name x)) (motive_data M) = motive_data M).
  {
    rewrite width, <- motive_tel_substitution, <- motive_data_substitution.
    split; [now intros ->|].
    destruct M as [E|P' args sources d F G]; cbn [motive_tel motive_data sub_motive tr_motive].
    - now intros [-> _].
    - intros [telescope annotation]. injection telescope; injection annotation; congruence.
  }
  assert (omitted :
    ~ In x (motive_names (length Γ) M) <->
    ~ In x (telescope_names (length Γ) (motive_tel M) ++ motive_premise_names Γ T (motive_data M))).
  {
    rewrite (motive_name_detection _ _ _ within), image, in_app_iff.
    pose proof (telescope_name_detection (length Γ) (motive_tel M) x within).
    pose proof (motive_premise_name_detection Γ T P C _ x valid within).
    tauto.
  }
  destruct (in_dec Nat.eq_dec x (motive_names (length Γ) M)),
    (in_dec Nat.eq_dec x (telescope_names (length Γ) (motive_tel M) ++
      motive_premise_names Γ T (motive_data M))); tauto.
Qed.

Local Lemma motive_premise_names_closed Γ T D :
  scoped_ctx 0 Γ ->
  Forall natural_premise_support (natural_data_ok (T ++ Γ) D) ->
  dependency_closed (original_dependencies Γ) (motive_premise_names Γ T D).
Proof.
  intros scoped support. unfold motive_premise_names.
  apply ContractionSignatureSupport.premise_names_closed; [exact scoped| |].
  - intros J member. destruct (natural_data_premise_context _ _ _ member) as (t & A & ->).
    now exists T, t, A.
  - rewrite Forall_forall in support |- *. intros J member.
    pose proof (support J member) as known.
    destruct (natural_data_premise_context _ _ _ member) as (t & A & ->).
    exact known.
Qed.

Local Lemma typed_contraction_head_support Γ M K C p :
  scoped_ctx 0 Γ ->
  scoped_ty (tel_size (motive_tel M) + length Γ) C ->
  length (telescope K) = tel_size (motive_tel M) ->
  length (point_ K) = tel_size (motive_tel M) ->
  telescope_dependency_support Γ (motive_tel M) K ->
  typed_type_support (telescope K ++ Γ) C ->
  derivation_support (motive_condition Γ K M C) ->
  typed_term_support Γ p (C[^ point_ K]) ->
  dependency_closed (original_dependencies Γ) (contraction_head_names (length Γ) M C p).
Proof.
  intros scope motive_scope tel_width point_width [display_closed [_ point_names]] motive guard point.
  assert (annotation_closed : dependency_closed (original_dependencies Γ) (motive_names (length Γ) M)).
  {
    destruct M as [E|P args sources d F G]; [exact display_closed|].
    cbn [motive_condition derivation_support] in guard.
    destruct guard as [valid premises].
    pose proof (motive_premise_names_closed Γ (telescope K) _ scope premises) as data_closed.
    pose proof (dependency_closed_union _ _ _ display_closed data_closed) as closed.
    intros x used y dep.
    pose proof (tm_name_bound _ _ _ used) as x_bound.
    pose proof (ty_name_bound _ _ _ dep) as y_bound.
    apply (Logic.proj2 (motive_names_split Γ (telescope K) _ P C y tel_width valid y_bound)).
    apply (closed x); [|exact dep].
    now apply (Logic.proj1 (motive_names_split Γ (telescope K) _ P C x tel_width valid x_bound)).
  }
  unfold contraction_head_names.
  eapply dependency_closed_extend; [|exact point|].
  - apply dependency_closed_union; [exact annotation_closed|].
    rewrite <- tel_width. exact (ambient_type_support Γ (telescope K) C scope motive).
  - intros x has. apply instantiation_support in has; [|now rewrite point_width].
    apply in_app_or in has as [in_point|in_motive]; apply in_or_app.
    + left. apply motive_telescope_names. now apply point_names.
    + right. now rewrite <- point_width.
Qed.

Local Lemma head_support_contains_motive n M C p :
  List.incl (ambient_type_names n (tel_size (motive_tel M)) C) (contraction_head_names n M C p).
Proof. intros x used. apply in_or_app. left. apply in_or_app. now right. Qed.

Local Lemma head_support_contains_telescope n M C p :
  List.incl (telescope_names n (motive_tel M)) (contraction_head_names n M C p).
Proof. intros x used. apply in_or_app. left. apply in_or_app. left. now apply motive_telescope_names. Qed.

Local Lemma typed_contraction_term_support Γ M K C p e :
  scoped_ctx 0 Γ ->
  scoped_ctx (length Γ) (telescope K) ->
  scoped_ty (tel_size (motive_tel M) + length Γ) C ->
  length (telescope K) = tel_size (motive_tel M) ->
  length (point_ K) = tel_size (motive_tel M) ->
  length e = tel_size (motive_tel M) ->
  telescope_dependency_support Γ (motive_tel M) K ->
  typed_type_support (telescope K ++ Γ) C ->
  derivation_support (motive_condition Γ K M C) ->
  typed_term_support Γ p (C[^ point_ K]) ->
  typed_argument_support Γ e (telescope K) ->
  typed_term_support Γ (con M C p e) (C[^ e]).
Proof.
  intros scope tel_scope motive_scope tel_width point_width args_width tel motive guard point args.
  pose proof (typed_contraction_head_support Γ M K C p scope motive_scope tel_width point_width
    tel motive guard point) as head.
  set (names := contraction_head_names (length Γ) M C p) in head |- *.
  assert (closed : dependency_closed (original_dependencies Γ) (names ++ argument_names (length Γ) e)).
  { apply (args tel_scope names head).
    intros x used. apply head_support_contains_telescope. exact (Logic.proj1 (Logic.proj2 tel) _ used). }
  intros x used dep depends. apply in_or_app. right. apply contraction_term_names.
  apply (closed x); [|exact depends].
  apply in_app_or in used as [type_support|term_support]; [|now apply contraction_term_names in term_support].
  apply instantiation_support in type_support; [|now rewrite args_width].
  apply in_app_or in type_support as [in_args|in_motive]; apply in_or_app.
  - now right.
  - left. apply head_support_contains_motive. now rewrite <- args_width.
Qed.

Local Lemma contraction_beta_type_names (Γ : list ty) M K C p :
  length (point_ K) = tel_size (motive_tel M) ->
  List.incl (argument_names (length Γ) (point_ K)) (telescope_names (length Γ) (motive_tel M)) ->
  List.incl (ty_names (length Γ) (eqT (C[^ point_ K]) (con M C p (point_ K)) p))
    (contraction_head_names (length Γ) M C p).
Proof.
  intros point_width point_names.
  apply name_inclusion_from_fixed with (n := length Γ); [apply ty_name_bound|].
  intros x within absent.
  apply (Logic.proj2 (ty_name_detection (length Γ)
    (eqT (C[^ point_ K]) (con M C p (point_ K)) p) x within)).
  destruct (Logic.proj1 (contraction_head_fixed (length Γ) M C p x within) absent)
    as (display & motive & point).
  assert (fixed_args : sub_args (omit_name x) (point_ K) = point_ K).
  { apply (Logic.proj1 (argument_name_detection (length Γ) (point_ K) x within)).
    intros used. apply absent, head_support_contains_telescope, point_names. exact used. }
  rewrite subst_eqT, subst_instantiated_type, point_width, motive, fixed_args, point.
  change (eqT (C[^ point_ K])
    (con (sub_motive (omit_name x) M) (sub_ty (up_sub (tel_size (motive_tel M)) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) (point_ K))) p =
    eqT (C[^ point_ K]) (con M C p (point_ K)) p).
  now rewrite display, motive, point, fixed_args.
Qed.

Local Lemma typed_contraction_beta_support Γ M K C p :
  scoped_ctx 0 Γ ->
  scoped_ty (tel_size (motive_tel M) + length Γ) C ->
  length (telescope K) = tel_size (motive_tel M) ->
  length (point_ K) = tel_size (motive_tel M) ->
  telescope_dependency_support Γ (motive_tel M) K ->
  typed_type_support (telescope K ++ Γ) C ->
  derivation_support (motive_condition Γ K M C) ->
  typed_term_support Γ p (C[^ point_ K]) ->
  typed_term_support Γ (conb M C p) (eqT (C[^ point_ K]) (con M C p (point_ K)) p).
Proof.
  intros scope motive_scope tel_width point_width tel motive guard point.
  pose proof (typed_contraction_head_support Γ M K C p scope motive_scope tel_width point_width
    tel motive guard point) as head.
  intros x used dep depends.
  apply in_or_app. right. apply contraction_beta_names.
  apply (head x); [|exact depends].
  apply in_app_or in used as [type_support|term_support]; [|now apply contraction_beta_names in term_support].
  apply (contraction_beta_type_names Γ M K C p point_width (Logic.proj2 (Logic.proj2 tel))).
  exact type_support.
Qed.

Definition checked_telescope_support Σ :=
  forall Γ E K,
    contracts_to Γ E = Some K ->
    Forall (derivable Σ) (premises K) ->
    Forall derivation_support (premises K) ->
    telescope_dependency_support Γ E K.

Local Lemma checked_contraction_motive Σ Γ E K C :
  definitions_ok Σ ->
  contracts_to Γ E = Some K ->
  derivable Σ (j_ty (telescope K ++ Γ) C) ->
  scoped_ctx 0 Γ /\ scoped_ctx (length Γ) (telescope K) /\
  scoped_ty (tel_size E + length Γ) C.
Proof.
  intros checked decoded typed.
  destruct (checked_type_scope Σ checked (telescope K ++ Γ) C typed) as [scope motive].
  apply scoped_ctx_app in scope as [tel ctx]. rewrite Nat.add_0_r in tel.
  rewrite length_app, (contraction_telescope_length Γ E K decoded) in motive.
  now repeat split.
Qed.

Theorem contraction_row_support Σ Γ M C p e A ps :
  definitions_ok Σ -> checked_telescope_support Σ ->
  rule_tm Σ Γ (con M C p e) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (con M C p e) A.
Proof.
  intros checked tel_rows row premises IH.
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:decoded; [|discriminate].
  injection row as <- <-. apply Forall_app in premises as [telescope_premises tail].
  apply Forall_app in IH as [telescope_IH body].
  destruct (checked_contraction_motive Σ Γ (motive_tel M) K C checked decoded (Forall_inv tail))
    as [scope [tel_scope motive_scope]].
  pose proof (contraction_telescope_length Γ (motive_tel M) K decoded) as tel_width.
  assert (args_width : length e = tel_size (motive_tel M)).
  { rewrite <- tel_width. apply (arguments_length Σ Γ). exact (Forall_inv (Forall_inv_tail
      (Forall_inv_tail (Forall_inv_tail tail)))). }
  eapply typed_contraction_term_support; try eassumption.
  - exact (contraction_point_length Γ (motive_tel M) K decoded).
  - exact (tel_rows Γ (motive_tel M) K decoded telescope_premises telescope_IH).
  - exact (Forall_inv body).
  - exact (Forall_inv (Forall_inv_tail body)).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail body))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail body)))).
Qed.

Theorem contraction_beta_row_support Σ Γ M C p A ps :
  definitions_ok Σ -> checked_telescope_support Σ ->
  rule_tm Σ Γ (conb M C p) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (conb M C p) A.
Proof.
  intros checked tel_rows row premises IH.
  cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:decoded; [|discriminate].
  injection row as <- <-. apply Forall_app in premises as [telescope_premises tail].
  apply Forall_app in IH as [telescope_IH body].
  destruct (checked_contraction_motive Σ Γ (motive_tel M) K C checked decoded (Forall_inv tail))
    as [scope [_ motive_scope]].
  eapply typed_contraction_beta_support; try eassumption.
  - exact (contraction_telescope_length Γ (motive_tel M) K decoded).
  - exact (contraction_point_length Γ (motive_tel M) K decoded).
  - exact (tel_rows Γ (motive_tel M) K decoded telescope_premises telescope_IH).
  - exact (Forall_inv body).
  - exact (Forall_inv (Forall_inv_tail body)).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail body))).
Qed.
