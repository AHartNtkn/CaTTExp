(* Object and multimap boundaries of operation-free derivations. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import Presupposition.

Local Lemma typed_term_rule Σ Γ t A :
  derivable Σ (j_tm Γ t A) ->
  exists ps, rule_tm Σ Γ t = Some (ps, A) /\ Forall (derivable Σ) ps.
Proof.
  intros typed. inversion typed as [J ps instance premises]; subst.
  inversion instance; subst. eauto.
Qed.

Local Lemma derived_side_condition Σ condition :
  derivable Σ (j_side condition) -> side_holds condition.
Proof.
  intros typed. inversion typed as [J ps instance premises]; subst.
  inversion instance; subst. assumption.
Qed.

Lemma coherence_not_object Σ Γ Θ A s :
  ~ derivable Σ (j_tm Γ (coh Θ A s) star).
Proof.
  intros typed. apply typed_term_rule in typed as (ps & row & premises).
  cbn [rule_tm] in row. injection row as <- output.
  assert (is_star : A = star).
  { destruct A; cbn [sub_ty tr_ty] in output; congruence. }
  subst A.
  assert (side : side_holds (s_coherent Θ star)).
  { apply (derived_side_condition Σ).
    rewrite Forall_forall in premises. apply premises. now right; left. }
  cbn [side_holds coherent] in side. destruct side as [impossible _]. exact (impossible eq_refl).
Qed.

Theorem operation_free_object_variable Σ Γ t :
  derivable Σ (j_tm Γ t star) -> operation_free t ->
  exists x, t = var x.
Proof.
  intros typed free. inversion free as [x|Θ A s _ _ _]; subst t.
  - now exists x.
  - exfalso. exact (coherence_not_object Σ Γ Θ A s typed).
Qed.

Theorem typed_variable_lookup Σ Γ x A :
  derivable Σ (j_tm Γ (var x) A) -> x < length Γ /\ tyat Γ x = A.
Proof.
  intros typed. apply typed_term_rule in typed as (ps & row & _).
  cbn [rule_tm] in row. unfold tyat.
  destruct (nth_error Γ x) as [B|] eqn:declared; [|discriminate].
  injection row as _ <-. split; [|reflexivity].
  apply nth_error_Some. now rewrite declared.
Qed.

Local Lemma operation_free_object_names Σ Γ Ts :
  Forall operation_free Ts ->
  Forall (fun t => derivable Σ (j_tm Γ t star)) Ts ->
  exists names, Ts = map var names /\ Forall (fun x => x < length Γ /\ tyat Γ x = star) names.
Proof.
  induction 1 as [|t Ts free _ IH]; intros typed.
  - exists []. split; constructor.
  - destruct (operation_free_object_variable Σ Γ t (Forall_inv typed) free) as (x & ->).
    destruct (IH (Forall_inv_tail typed)) as (xs & -> & declared).
    exists (x :: xs). split; [reflexivity|].
    constructor; [exact (typed_variable_lookup Σ Γ x star (Forall_inv typed))|exact declared].
Qed.

Theorem operation_free_map_variables Σ Γ Xs Z :
  derivable Σ (j_ty Γ (maps Xs Z)) -> operation_free_ty (maps Xs Z) ->
  exists xs z, Xs = map var xs /\ Z = var z /\
    Forall (fun x => x < length Γ /\ tyat Γ x = star) (z :: xs).
Proof.
  intros typed free.
  inversion typed as [J ps instance typing]; subst.
  inversion instance; subst.
  inversion free as [|Xs' Z' free_sources free_target|]; subst.
  pose proof (Forall_inv_tail typing) as terms.
  rewrite Forall_map in terms.
  destruct (operation_free_object_names Σ Γ (Z :: Xs) (Forall_cons Z free_target free_sources) terms)
    as ([|z xs] & shape & declared); [discriminate|].
  cbn [map] in shape. injection shape as -> ->.
  now exists xs, z.
Qed.

Local Lemma cell_type_base_formed Σ Γ k g A t u :
  derivable Σ (j_ty Γ (cell k g A t u)) -> derivable Σ (j_ty Γ A).
Proof.
  intros typed. inversion typed as [J ps instance premises]; subst.
  inversion instance; subst. now apply Forall_inv in premises.
Qed.

Theorem operation_free_base_variables Σ Γ A Xs Z :
  derivable Σ (j_ty Γ A) -> operation_free_ty A -> base_of (view A) = Some (Xs, Z) ->
  exists xs z, Xs = map var xs /\ Z = var z /\
    Forall (fun x => x < length Γ /\ tyat Γ x = star) (z :: xs).
Proof.
  revert Xs Z. induction A as [|inputs target|k g A IH t u]; intros Xs Z typed free base.
  - discriminate.
  - cbn [view base_of] in base. injection base as <- <-. exact (operation_free_map_variables Σ Γ inputs target typed free).
  - apply (cell_type_base_formed Σ Γ k g A t u) in typed.
    inversion free; subst. now apply IH.
Qed.

Local Lemma context_declaration_type Σ Γ x A :
  derivable Σ (j_ctx Γ) -> nth_error Γ x = Some A ->
  derivable Σ (j_ty (skipn (S x) Γ) A).
Proof.
  revert x A. induction Γ as [|B Γ IH]; intros [|x] A context declared; try discriminate.
  all: inversion context as [J ps instance premises]; subst; inversion instance; subst.
  - cbn [nth_error] in declared. injection declared as <-.
    exact (Forall_inv premises).
  - apply IH; [apply (type_context Σ Γ B); exact (Forall_inv premises)|exact declared].
Qed.

Local Lemma operation_free_renaming_reflect f t : operation_free (ren f t) -> operation_free t.
Proof.
  revert t. fix traverse 1. intros t free.
  destruct t as [x|Θ A args| | | | | | | |]; cbn [ren tr_tm] in free; try solve [inversion free].
  - apply free_var.
  - inversion free as [|Θ' A' args' free_context free_type free_args]; subst.
    apply free_coh; try assumption.
    change (Forall operation_free (map (ren f) args)) in free_args.
    clear free. induction args as [|t args IH]; [constructor|].
    constructor.
    + apply traverse. exact (Forall_inv free_args).
    + apply IH. exact (Forall_inv_tail free_args).
Qed.

Local Lemma operation_free_type_renaming_reflect f A :
  operation_free_ty (ren_ty f A) -> operation_free_ty A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; intros free; cbn [ren_ty tr_ty] in free.
  - apply free_star.
  - inversion free as [|? ? sources target|]; subst.
    apply free_maps; [|now apply (operation_free_renaming_reflect f)].
    change (Forall operation_free (map (ren f) Xs)) in sources.
    rewrite Forall_map in sources.
    eapply Forall_impl; [|exact sources]. intros t checked. now apply (operation_free_renaming_reflect f).
  - inversion free as [| |? ? ? ? ? base left right]; subst.
    apply free_cell; [now apply IH|now apply (operation_free_renaming_reflect f)|now apply (operation_free_renaming_reflect f)].
Qed.

Local Lemma traverse_map_base V at_var up (f : V) A :
  base_of (view (tr_ty V at_var up f A)) =
  option_map (fun '(Xs, Z) => (map (tr_tm V at_var up f) Xs, tr_tm V at_var up f Z))
    (base_of (view A)).
Proof.
  induction A as [|Xs Z|k g A IH t u]; try reflexivity.
  exact IH.
Qed.

Theorem operation_free_lookup_base Σ Γ x Xs Z :
  derivable Σ (j_ctx Γ) -> operation_free_ty (tyat Γ x) ->
  base_of (view (tyat Γ x)) = Some (Xs, Z) ->
  exists xs z, Xs = map var xs /\ Z = var z.
Proof.
  intros context. unfold tyat.
  destruct (nth_error Γ x) as [A|] eqn:declared; [|discriminate 2].
  intros free base.
  unfold wk_ty in free, base. apply operation_free_type_renaming_reflect in free.
  unfold ren_ty in base. rewrite traverse_map_base in base.
  destruct (base_of (view A)) as [[sources target]|] eqn:underlying; [|discriminate].
  injection base as <- <-.
  destruct (operation_free_base_variables Σ _ A sources target
    (context_declaration_type Σ Γ x A context declared) free underlying)
    as (xs & z & -> & -> & _).
  exists (map (Nat.add (S x)) xs), (S x + z).
  split; [now rewrite !map_map|reflexivity].
Qed.

Local Lemma operation_free_object_argument Σ Γ s Δ x :
  derivable Σ (j_args Γ s Δ) -> Forall operation_free s ->
  x < length Δ -> tyat Δ x = star ->
  exists y, at_ s x = var y.
Proof.
  revert s x. induction Δ as [|A Δ IH]; intros s [|x] typed free bound object.
  all: inversion typed as [J ps instance premises]; subst; inversion instance; subst.
  - inversion bound.
  - inversion bound.
  - cbn [tyat nth_error] in object.
    assert (A = star) by (destruct A; cbn [wk_ty ren_ty tr_ty] in object; congruence).
    subst A. cbn [at_ nth].
    eapply operation_free_object_variable; [exact (Forall_inv (Forall_inv_tail premises))|exact (Forall_inv free)].
  - assert (tail_object : tyat Δ x = star).
    { unfold tyat in object |- *. cbn [nth_error] in object.
      destruct (nth_error Δ x) as [[| |]|]; cbn [wk_ty ren_ty tr_ty] in *; congruence. }
    apply Nat.succ_lt_mono in bound.
    change (exists y, at_ s0 x = var y).
    eapply IH; [exact (Forall_inv premises)|exact (Forall_inv_tail free)|exact bound|exact tail_object].
Qed.

Theorem operation_free_typed_term_base_variables Σ Γ t A Xs Z :
  derivable Σ (j_tm Γ t A) -> operation_free t -> operation_free_ty A ->
  base_of (view A) = Some (Xs, Z) ->
  exists xs z, Xs = map var xs /\ Z = var z.
Proof.
  intros typed free type_free base.
  inversion free as [x|Θ B s _ underlying_free free_args]; subst t.
  - pose proof (term_context Σ Γ (var x) A typed) as context.
    destruct (typed_variable_lookup Σ Γ x A typed) as (_ & <-).
    now apply (operation_free_lookup_base Σ Γ x).
  - apply typed_term_rule in typed as (ps & row & premises).
    cbn [rule_tm] in row. injection row as <- <-.
    assert (substitution : derivable Σ (j_sub Γ s Θ)).
    { exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises))). }
    inversion substitution as [J goals sub_rule sub_premises]; subst.
    inversion sub_rule; subst.
    pose proof (Forall_inv (Forall_inv_tail sub_premises)) as args.
    unfold sub_ty in base. rewrite traverse_map_base in base.
    destruct (base_of (view B)) as [[sources target]|] eqn:underlying; [|discriminate].
    injection base as <- <-.
    destruct (operation_free_base_variables Σ Θ B sources target
      (Forall_inv premises) underlying_free underlying) as (xs & z & -> & -> & declared).
    assert (objects : forall x, In x (z :: xs) -> exists y, at_ s x = var y).
    { intros x inside. rewrite Forall_forall in declared.
      destruct (declared x inside) as (bound & object).
      now apply (operation_free_object_argument Σ Γ s Θ x). }
    rewrite map_map. change (exists names y, map (at_ s) xs = map var names /\ at_ s z = var y).
    destruct (objects z (or_introl eq_refl)) as (y & target_variable).
    assert (sources_variables : exists names, map (at_ s) xs = map var names).
    { clear -objects. assert (each : forall x, In x xs -> exists y, at_ s x = var y).
      { intros x inside. apply objects. now right. }
      clear objects. induction xs as [|x xs IH].
      - now exists [].
      - destruct (each x (or_introl eq_refl)) as (y & variable).
        destruct IH as (ys & tail).
        { intros n inside. apply each. now right. }
        exists (y :: ys). cbn [map]. now rewrite variable, tail. }
    destruct sources_variables as (names & ->).
    exists names, y. now split.
Qed.
