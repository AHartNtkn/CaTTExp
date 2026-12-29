(* Equality declarations on a trace join terms of the original context. *)
From Stdlib Require Import Relations.Relation_Operators.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionTrace Presupposition RenamingSyntax.

Definition trace_equation D cells B t u : Prop :=
  exists c g, In c cells /\ tyat D c = cell Eq g B t u.

Definition joined_in_trace D cells B :=
  clos_refl_sym_trans tm (trace_equation D cells B).

Lemma trace_joins_solved_endpoints D cells B t u f :
  joined_in_trace D cells B t u ->
  (forall c g l r, In c cells -> tyat D c = cell Eq g B l r -> solves_equality D f c) ->
  sub f t = sub f u.
Proof.
  intros joined solved. induction joined as [t u edge | t | t u link IH | t m u left IHL right IHR].
  - destruct edge as (c & g & recorded & declaration).
    specialize (solved c g t u recorded declaration).
    unfold solves_equality in solved. rewrite declaration in solved.
    exact (Logic.proj1 solved).
  - reflexivity.
  - symmetry. exact IH.
  - now transitivity (sub f m).
Qed.

Local Lemma typed_declaration_suffix Σ D c A :
  derivable Σ (j_ctx D) ->
  nth_error D c = Some A ->
  derivable Σ (j_ty (skipn (S c) D) A).
Proof.
  revert D. induction c as [|c IH]; intros [|B D] formed found; try discriminate.
  - cbn [nth_error] in found. injection found as <-.
    inversion formed as [? ? rule premises]; subst.
    inversion rule; subst. inversion premises; assumption.
  - assert (tail : derivable Σ (j_ty D B)).
    { inversion formed as [? ? rule premises]; subst.
      inversion rule; subst. inversion premises; assumption. }
    exact (IH D (type_context Σ D B tail) found).
Qed.

Local Lemma typed_cell_boundaries Σ D k g A t u :
  derivable Σ (j_ty D (cell k g A t u)) ->
  derivable Σ (j_tm D t A) /\ derivable Σ (j_tm D u A).
Proof.
  intros formed. inversion formed as [? ? rule premises]; subst.
  inversion rule; subst.
  apply Forall_cons_iff in premises as [_ premises].
  apply Forall_cons_iff in premises as [left premises].
  apply Forall_cons_iff in premises as [right _].
  now split.
Qed.

Local Lemma typed_endpoint_lookup Σ D c t A x :
  derivable Σ (j_tm (skipn (S c) D) t A) ->
  wk (S c) t = var x ->
  x < length D /\ tyat D x = wk_ty (S c) A.
Proof.
  intros typed image. destruct t; cbn [wk ren tr_tm] in image; try discriminate.
  injection image as <-.
  set (G := skipn (S c) D) in typed.
  inversion typed as [? ? rule premises]; subst.
  inversion rule; subst.
  match goal with computed : rule_tm _ _ _ = _ |- _ => rename computed into read_rule end.
  cbn [rule_tm] in read_rule.
  destruct (nth_error G n) as [B|] eqn:read; [|discriminate read_rule].
  injection read_rule as _ <-.
  unfold G in read. rewrite nth_error_skipn in read. split.
  - apply nth_error_Some. change (nth_error D (S c + n) <> None). now rewrite read.
  - unfold tyat.
    change (match nth_error D (S c + n) with Some C => wk_ty (S (S c + n)) C | None => star end =
      wk_ty (S c) (wk_ty (S n) B)).
    rewrite read, wk_ty_plus. f_equal. lia.
Qed.

Lemma original_equality_variable_endpoints Σ D c g B t u :
  derivable Σ (j_ctx D) ->
  tyat D c = cell Eq g B t u ->
  (forall x, t = var x -> x < length D /\ tyat D x = B) /\
  (forall x, u = var x -> x < length D /\ tyat D x = B).
Proof.
  intros formed declaration. unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h A l r]|] eqn:found; try discriminate.
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  destruct (typed_cell_boundaries _ _ _ _ _ _ _ typed) as [left right].
  change (cell Eq h (wk_ty (S c) A) (wk (S c) l) (wk (S c) r) = cell Eq g B t u) in declaration.
  injection declaration as <- <- <- <-.
  split; intros x image.
  - exact (typed_endpoint_lookup Σ D c l A x left image).
  - exact (typed_endpoint_lookup Σ D c r A x right image).
Qed.

Local Definition preserves_declaration_types D st :=
  forall i j, i < length D -> kappa st i = var j ->
    j < length D /\ tyat D j = tyat D i.

Local Lemma current_equality_variable_endpoints Σ D st
    c g B l r y z :
  derivable Σ (j_ctx D) ->
  preserves_declaration_types D st ->
  now D st c = cell Eq g B l r ->
  (l = var y /\ r = var z) \/ (l = var z /\ r = var y) ->
  z < length D /\ tyat D y = tyat D z.
Proof.
  intros formed preserves declaration orientations.
  unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A t u] eqn:found; try discriminate.
  destruct (original_equality_variable_endpoints _ _ _ _ _ _ _ formed found)
    as [t_origin u_origin].
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) u) =
    cell Eq g B l r) in declaration.
  injection declaration as _ _ <- <-.
  destruct orientations as [[first second]|[first second]];
    apply variable_before_substitution in first as (i & term & its_image);
    apply variable_before_substitution in second as (j & term' & its_image');
    destruct (t_origin i term) as [i_bound i_type];
    destruct (u_origin j term') as [j_bound j_type].
  - destruct (preserves _ _ i_bound its_image) as [_ y_type].
    destruct (preserves _ _ j_bound its_image') as [z_bound z_type].
    split; [exact z_bound|congruence].
  - destruct (preserves _ _ i_bound its_image) as [z_bound z_type].
    destruct (preserves _ _ j_bound its_image') as [_ y_type].
    split; [exact z_bound|congruence].
Qed.

Local Lemma step_preserves_declaration_types Σ D st out :
  derivable Σ (j_ctx D) ->
  step D st out ->
  preserves_declaration_types D st ->
  preserves_declaration_types D out.
Proof.
  intros formed step_taken.
  destruct step_taken as [st c y u g B l r here there declaration ends absent highest earlier].
  intros preserves i j bound image.
  cbn [kappa] in image.
  apply variable_before_substitution in image as (n & previous & replaced).
  destruct (preserves _ _ bound previous) as [n_bound n_type].
  destruct (Nat.eqb_spec n y) as [->|different_y].
  - destruct (current_equality_variable_endpoints Σ D st c g B l r y j
      formed preserves declaration) as [j_bound y_type].
    + rewrite replaced in ends. tauto.
    + split; [exact j_bound|congruence].
  - destruct (Nat.eqb_spec n c) as [->|different_c].
    + unfold refl_at, refl, over_generic, gencoh in replaced. discriminate.
    + injection replaced as <-. now split.
Qed.

Theorem contraction_preserves_declaration_types Σ D st :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  forall i j, i < length D -> kappa st i = var j ->
    j < length D /\ tyat D j = tyat D i.
Proof.
  intros formed run.
  assert (inherited : forall s t, steps D s t ->
    preserves_declaration_types D s -> preserves_declaration_types D t).
  { intros s t chain. induction chain as [s|s middle t first later IH]; [trivial|].
    intros typed. apply IH. eapply step_preserves_declaration_types; eassumption. }
  apply (inherited _ _ run).
  intros i j bound [= <-]. now split.
Qed.

Corollary contraction_end_distinct Σ D st c y g B l r :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  now D st c = cell Eq g B l r ->
  l = var y \/ r = var y ->
  c <> y.
Proof.
  intros formed run declaration endpoint same. subst y.
  unfold now in declaration.
  destruct (tyat D c) as [|Xs Z|[|] h A t u] eqn:found; try discriminate.
  destruct (original_equality_variable_endpoints _ _ _ _ _ _ _ formed found)
    as [t_origin u_origin].
  change (cell Eq h (sub_ty (kappa st) A) (sub (kappa st) t) (sub (kappa st) u) =
    cell Eq g B l r) in declaration.
  injection declaration as _ _ <- <-.
  assert (original_type : tyat D c = A).
  { destruct endpoint as [image|image];
      apply variable_before_substitution in image as (i & term & at_c).
    - destruct (t_origin i term) as [inside declared].
      destruct (contraction_preserves_declaration_types Σ D st formed run _ _ inside at_c)
        as [_ has_type]. congruence.
    - destruct (u_origin i term) as [inside declared].
      destruct (contraction_preserves_declaration_types Σ D st formed run _ _ inside at_c)
        as [_ has_type]. congruence. }
  rewrite found in original_type.
  apply (f_equal contraction_dimension) in original_type. cbn [contraction_dimension] in original_type. lia.
Qed.
