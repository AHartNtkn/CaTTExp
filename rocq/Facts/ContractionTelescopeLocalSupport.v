(* Typed support for the point, arrow, and residual contraction telescopes. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowRuleSubstitution ContractionEndpointClosure
  ContractionLocalRowSupport ContractionNameSupport ContractionRank ContractionTelescopeSupport
  ContractionTypedSupport InverseResidualSubstitution NamedTermSubstitution RenamingContractions.

Local Lemma telescope_closed_from_endpoint Γ E t A :
  (forall f, sub_tel f E = E <-> sub_ty f A = A /\ sub f t = t) ->
  typed_term_support Γ t A ->
  dependency_closed (original_dependencies Γ) (telescope_names (length Γ) E).
Proof.
  intros determines closed.
  assert (same : forall x, In x (telescope_names (length Γ) E) <-> In x (endpoint_support Γ A t)).
  { intros x. destruct (Nat.lt_ge_cases x (length Γ)) as [bound|outside].
    - assert (omission :
        ~ In x (telescope_names (length Γ) E) <-> ~ In x (endpoint_support Γ A t)).
      { unfold endpoint_support. rewrite telescope_name_detection, in_app_iff by exact bound.
        rewrite determines, <- ty_name_detection, <- tm_name_detection by exact bound. tauto. }
      destruct (in_dec Nat.eq_dec x (telescope_names (length Γ) E)),
        (in_dec Nat.eq_dec x (endpoint_support Γ A t)); tauto.
    - split; intros used; exfalso.
      + apply (Logic.proj2 (Nat.nlt_ge _ _) outside).
        exact (tm_name_bound _ _ _ used).
      + apply (Logic.proj2 (Nat.nlt_ge _ _) outside).
        apply in_app_or in used as [type|term].
        * exact (ty_name_bound _ _ _ type).
        * exact (tm_name_bound _ _ _ term). }
  intros x used y depends. apply (Logic.proj2 (same y)).
  exact (closed x (Logic.proj1 (same x) used) y depends).
Qed.

Local Lemma telescope_closed_from_local_row Σ Γ E t ps A :
  (forall f, sub_tel f E = E <-> sub f t = t) ->
  rule_tm Σ Γ t = Some (ps, A) ->
  (forall f, local_row_substitution Σ Γ Γ f t) ->
  typed_term_support Γ t A ->
  dependency_closed (original_dependencies Γ) (telescope_names (length Γ) E).
Proof.
  intros same row commute support.
  apply (telescope_closed_from_endpoint Γ E t A); [|exact support].
  intros f. rewrite same. split; [|tauto]. intros fixed.
  split; [|exact fixed].
  destruct (commute f _ _ row) as (qs & image & _).
  rewrite fixed, row in image. now injection image as _ <-.
Qed.

Theorem point_telescope_dependency_support Γ left g A u K :
  contracts_to Γ (ePt left g A u) = Some K ->
  Forall derivation_support (premises K) ->
  telescope_dependency_support Γ (ePt left g A u) K.
Proof.
  intros row supports.
  eapply local_telescope_dependency_support; [exact row| |].
  - intros f. exact (Logic.proj1 (equality_local_contraction_renaming [] left g A u) Γ Γ f).
  - apply (telescope_closed_from_endpoint Γ (ePt left g A u) u A).
    + intros f. change (ePt left g (sub_ty f A) (sub f u) = ePt left g A u <->
        sub_ty f A = A /\ sub f u = u).
      split; [now injection 1|now intros [-> ->]].
    + pose proof (f_equal (option_map premises) row) as listed.
      cbn [contracts_to option_map premises] in listed. injection listed as selected.
      rewrite <- selected in supports.
      exact (Forall_inv (Forall_inv_tail supports)).
Qed.

Theorem arrow_telescope_dependency_support Γ Xs Ys A bs p q r K :
  contracts_to Γ (eArr Xs Ys A bs p q r) = Some K ->
  Forall derivation_support (premises K) ->
  telescope_dependency_support Γ (eArr Xs Ys A bs p q r) K.
Proof.
  intros row supports.
  eapply local_telescope_dependency_support; [exact row| |].
  - intros f. apply arrow_contraction_substitution.
  - pose proof (f_equal (option_map premises) row) as listed.
    cbn [contracts_to option_map premises] in listed.
    assert (table : rule_tm [] Γ (arr Xs Ys A bs p q r 0) =
      Some (premises K, ty_of (arr_hom Xs Ys A bs))).
    { injection listed as <-. reflexivity. }
    eapply telescope_closed_from_local_row; [|exact table| |].
    + intros f. change (eArr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs)
        (sub f p) (sub f q) (sub f r) = eArr Xs Ys A bs p q r <->
        arr (sub_args f Xs) (sub_args f Ys) (sub f A) (sub_arrow_faces f bs)
          (sub f p) (sub f q) (sub f r) 0 = arr Xs Ys A bs p q r 0).
      split; intros [= -> -> -> -> -> -> ->]; reflexivity.
    + intros f. apply arrow_row_substitution.
    + eapply arrow_row_support; eassumption.
Qed.

Theorem residual_telescope_dependency_support Γ left A C Ws t K :
  contracts_to Γ (eRes left A C Ws t) = Some K ->
  Forall derivation_support (premises K) ->
  telescope_dependency_support Γ (eRes left A C Ws t) K.
Proof.
  intros row supports.
  eapply local_telescope_dependency_support; [exact row| |].
  - intros f. apply residual_contraction_substitution.
  - pose proof (f_equal (option_map premises) row) as listed.
    cbn [contracts_to option_map premises] in listed.
    assert (table : rule_tm [] Γ (res left A C Ws t 0) =
      Some (premises K, maps Ws (resid left A C))).
    { injection listed as <-. reflexivity. }
    eapply telescope_closed_from_local_row; [|exact table| |].
    + intros f. change (eRes left (sub f A) (sub f C) (sub_args f Ws) (sub f t) = eRes left A C Ws t <->
        res left (sub f A) (sub f C) (sub_args f Ws) (sub f t) 0 = res left A C Ws t 0).
      split; intros [= -> -> -> ->]; reflexivity.
    + intros f. apply residual_row_substitution.
    + eapply residual_row_support; eassumption.
Qed.
