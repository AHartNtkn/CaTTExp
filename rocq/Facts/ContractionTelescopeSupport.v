(* Dependency closure for a contraction motive, point and supplied arguments. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ConeSubstitution ContractionEndpointClosure
  ContractionNameSupport ContractionRank ContractionTypedSupport NamedTermSubstitution
  RuleWidths ScopeTraversal SubstitutionJudgment TypingScope.

Definition telescope_names n E :=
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

Definition contraction_head_names n E C p :=
  (telescope_names n E ++ ambient_type_names n (tel_size E) C) ++ tm_names n p.

Local Lemma contraction_head_name_bound n E C p x : In x (contraction_head_names n E C p) -> x < n.
Proof.
  intros used. unfold contraction_head_names in used. repeat rewrite in_app_iff in used.
  destruct used as [[in_tel|in_motive]|in_point].
  - exact (telescope_name_bound _ _ _ in_tel).
  - exact (ambient_type_name_bound _ _ _ _ in_motive).
  - exact (tm_name_bound _ _ _ in_point).
Qed.

Local Lemma contraction_head_fixed n E C p x :
  x < n ->
  (~ In x (contraction_head_names n E C p) <->
   sub_tel (omit_name x) E = E /\
   sub_ty (up_sub (tel_size E) (omit_name x)) C = C /\
   sub (omit_name x) p = p).
Proof.
  intros within. unfold contraction_head_names. repeat rewrite in_app_iff.
  pose proof (telescope_name_detection n E x within) as tel.
  pose proof (ambient_type_name_detection n (tel_size E) C x within) as motive.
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

Lemma contraction_beta_names n E C p x :
  In x (tm_names n (conb E C p)) <-> In x (contraction_head_names n E C p).
Proof.
  split; revert x.
  - apply name_inclusion_from_fixed with (n := n); [apply tm_name_bound|].
    intros x within absent. apply (Logic.proj2 (tm_name_detection n (conb E C p) x within)).
    destruct (Logic.proj1 (contraction_head_fixed n E C p x within) absent) as (display & motive & point).
    change (conb (sub_tel (omit_name x) E) (sub_ty (up_sub (tel_size E) (omit_name x)) C)
      (sub (omit_name x) p) = conb E C p).
    now rewrite display, motive, point.
  - apply name_inclusion_from_fixed with (n := n); [apply contraction_head_name_bound|].
    intros x within absent.
    pose proof (Logic.proj1 (tm_name_detection n (conb E C p) x within) absent) as fixed.
    change (conb (sub_tel (omit_name x) E) (sub_ty (up_sub (tel_size E) (omit_name x)) C)
      (sub (omit_name x) p) = conb E C p) in fixed.
    injection fixed as display motive point.
    apply (Logic.proj2 (contraction_head_fixed n E C p x within)). now repeat split.
Qed.

Lemma contraction_term_names n E C p e x :
  In x (tm_names n (con E C p e)) <->
  In x (contraction_head_names n E C p ++ argument_names n e).
Proof.
  split; revert x.
  - apply name_inclusion_from_fixed with (n := n); [apply tm_name_bound|].
    intros x within absent. apply (Logic.proj2 (tm_name_detection n (con E C p e) x within)).
    rewrite in_app_iff in absent.
    destruct (Logic.proj1 (contraction_head_fixed n E C p x within) ltac:(tauto))
      as (display & motive & point).
    pose proof (Logic.proj1 (argument_name_detection n e x within) ltac:(tauto)) as args.
    change (con (sub_tel (omit_name x) E) (sub_ty (up_sub (tel_size E) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) e) = con E C p e).
    now rewrite display, motive, point, args.
  - apply name_inclusion_from_fixed with (n := n).
    { intros x used. apply in_app_or in used as [head|args].
      - exact (contraction_head_name_bound _ _ _ _ _ head).
      - exact (argument_name_bound _ _ _ args). }
    intros x within absent.
    pose proof (Logic.proj1 (tm_name_detection n (con E C p e) x within) absent) as fixed.
    change (con (sub_tel (omit_name x) E) (sub_ty (up_sub (tel_size E) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) e) = con E C p e) in fixed.
    injection fixed as display motive point args.
    rewrite in_app_iff. intros [head|ext].
    + apply (Logic.proj2 (contraction_head_fixed n E C p x within)); [|exact head].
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

Local Lemma typed_contraction_head_support Γ E K C p :
  scoped_ctx 0 Γ ->
  scoped_ty (tel_size E + length Γ) C ->
  length (telescope K) = tel_size E ->
  length (point_ K) = tel_size E ->
  telescope_dependency_support Γ E K ->
  typed_type_support (telescope K ++ Γ) C ->
  typed_term_support Γ p (C[^ point_ K]) ->
  dependency_closed (original_dependencies Γ) (contraction_head_names (length Γ) E C p).
Proof.
  intros scope motive_scope tel_width point_width [display_closed [_ point_names]] motive point.
  unfold contraction_head_names.
  eapply dependency_closed_extend; [|exact point|].
  - apply dependency_closed_union; [exact display_closed|].
    rewrite <- tel_width. exact (ambient_type_support Γ (telescope K) C scope motive).
  - intros x has. apply instantiation_support in has; [|now rewrite point_width].
    apply in_app_or in has as [in_point|in_motive]; apply in_or_app.
    + left. now apply point_names.
    + right. now rewrite <- point_width.
Qed.

Local Lemma head_support_contains_motive n E C p :
  List.incl (ambient_type_names n (tel_size E) C) (contraction_head_names n E C p).
Proof. intros x used. apply in_or_app. left. apply in_or_app. now right. Qed.

Local Lemma head_support_contains_telescope n E C p :
  List.incl (telescope_names n E) (contraction_head_names n E C p).
Proof. intros x used. apply in_or_app. left. apply in_or_app. now left. Qed.

Local Lemma typed_contraction_term_support Γ E K C p e :
  scoped_ctx 0 Γ ->
  scoped_ctx (length Γ) (telescope K) ->
  scoped_ty (tel_size E + length Γ) C ->
  length (telescope K) = tel_size E ->
  length (point_ K) = tel_size E ->
  length e = tel_size E ->
  telescope_dependency_support Γ E K ->
  typed_type_support (telescope K ++ Γ) C ->
  typed_term_support Γ p (C[^ point_ K]) ->
  typed_argument_support Γ e (telescope K) ->
  typed_term_support Γ (con E C p e) (C[^ e]).
Proof.
  intros scope tel_scope motive_scope tel_width point_width args_width tel motive point args.
  pose proof (typed_contraction_head_support Γ E K C p scope motive_scope tel_width point_width
    tel motive point) as head.
  set (names := contraction_head_names (length Γ) E C p) in head |- *.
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

Local Lemma contraction_beta_type_names (Γ : list ty) E K C p :
  length (point_ K) = tel_size E ->
  List.incl (argument_names (length Γ) (point_ K)) (telescope_names (length Γ) E) ->
  List.incl (ty_names (length Γ) (eqT (C[^ point_ K]) (con E C p (point_ K)) p))
    (contraction_head_names (length Γ) E C p).
Proof.
  intros point_width point_names.
  apply name_inclusion_from_fixed with (n := length Γ); [apply ty_name_bound|].
  intros x within absent.
  apply (Logic.proj2 (ty_name_detection (length Γ)
    (eqT (C[^ point_ K]) (con E C p (point_ K)) p) x within)).
  destruct (Logic.proj1 (contraction_head_fixed (length Γ) E C p x within) absent)
    as (display & motive & point).
  assert (fixed_args : sub_args (omit_name x) (point_ K) = point_ K).
  { apply (Logic.proj1 (argument_name_detection (length Γ) (point_ K) x within)).
    intros used. apply absent, head_support_contains_telescope, point_names. exact used. }
  rewrite subst_eqT, subst_instantiated_type, point_width, motive, fixed_args, point.
  change (eqT (C[^ point_ K])
    (con (sub_tel (omit_name x) E) (sub_ty (up_sub (tel_size E) (omit_name x)) C)
      (sub (omit_name x) p) (sub_args (omit_name x) (point_ K))) p =
    eqT (C[^ point_ K]) (con E C p (point_ K)) p).
  now rewrite display, motive, point, fixed_args.
Qed.

Local Lemma typed_contraction_beta_support Γ E K C p :
  scoped_ctx 0 Γ ->
  scoped_ty (tel_size E + length Γ) C ->
  length (telescope K) = tel_size E ->
  length (point_ K) = tel_size E ->
  telescope_dependency_support Γ E K ->
  typed_type_support (telescope K ++ Γ) C ->
  typed_term_support Γ p (C[^ point_ K]) ->
  typed_term_support Γ (conb E C p) (eqT (C[^ point_ K]) (con E C p (point_ K)) p).
Proof.
  intros scope motive_scope tel_width point_width tel motive point.
  pose proof (typed_contraction_head_support Γ E K C p scope motive_scope tel_width point_width
    tel motive point) as head.
  intros x used dep depends.
  apply in_or_app. right. apply contraction_beta_names.
  apply (head x); [|exact depends].
  apply in_app_or in used as [type_support|term_support]; [|now apply contraction_beta_names in term_support].
  apply (contraction_beta_type_names Γ E K C p point_width (Logic.proj2 (Logic.proj2 tel))).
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

Theorem contraction_row_support Σ Γ E C p e A ps :
  definitions_ok Σ -> checked_telescope_support Σ ->
  rule_tm Σ Γ (con E C p e) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (con E C p e) A.
Proof.
  intros checked tel_rows row premises IH.
  cbn [rule_tm] in row. destruct (contracts_to Γ E) as [K|] eqn:decoded; [|discriminate].
  injection row as <- <-. apply Forall_app in premises as [telescope_premises tail].
  apply Forall_app in IH as [telescope_IH body].
  destruct (checked_contraction_motive Σ Γ E K C checked decoded (Forall_inv tail))
    as [scope [tel_scope motive_scope]].
  pose proof (contraction_telescope_length Γ E K decoded) as tel_width.
  assert (args_width : length e = tel_size E).
  { rewrite <- tel_width. apply (arguments_length Σ Γ). exact (Forall_inv (Forall_inv_tail
      (Forall_inv_tail (Forall_inv_tail tail)))). }
  eapply typed_contraction_term_support; try eassumption.
  - exact (contraction_point_length Γ E K decoded).
  - exact (tel_rows Γ E K decoded telescope_premises telescope_IH).
  - exact (Forall_inv body).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail body))).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail body)))).
Qed.

Theorem contraction_beta_row_support Σ Γ E C p A ps :
  definitions_ok Σ -> checked_telescope_support Σ ->
  rule_tm Σ Γ (conb E C p) = Some (ps, A) ->
  Forall (derivable Σ) ps ->
  Forall derivation_support ps ->
  typed_term_support Γ (conb E C p) A.
Proof.
  intros checked tel_rows row premises IH.
  cbn [rule_tm] in row. destruct (contracts_to Γ E) as [K|] eqn:decoded; [|discriminate].
  injection row as <- <-. apply Forall_app in premises as [telescope_premises tail].
  apply Forall_app in IH as [telescope_IH body].
  destruct (checked_contraction_motive Σ Γ E K C checked decoded (Forall_inv tail))
    as [scope [_ motive_scope]].
  eapply typed_contraction_beta_support; try eassumption.
  - exact (contraction_telescope_length Γ E K decoded).
  - exact (contraction_point_length Γ E K decoded).
  - exact (tel_rows Γ E K decoded telescope_premises telescope_IH).
  - exact (Forall_inv body).
  - exact (Forall_inv (Forall_inv_tail (Forall_inv_tail body))).
Qed.
