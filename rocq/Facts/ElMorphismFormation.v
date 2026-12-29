(* Formation of the four morphism components at an El declaration. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityTelescopeFormation IdentityComponentScope LiftCarrierFormation
  ObjectArrowTyping Presupposition ProductProjectionTyping PullbackFormation ResidualFormation RuleWidths
  SelfPullFormation SubstitutionJudgment.
Import ListNotations.

Lemma el_structure_arguments_typed Σ Γ m v s es σ {bz} :
  all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  let '(X, E, p) := el_at es σ in
  derivable Σ (j_tm Γ X star) /\ derivable Σ (j_tm Γ E star) /\
  derivable Σ (j_tm Γ p (maps [E] X)).
Proof.
  intros placed arguments.
  destruct (top_el_carrier m v s es placed) as [[tail ->]|[B [tail ->]]].
  all: cbn [el_at fib_size Nat.add Nat.sub].
  all: split; [first [exact (typed_argument_at Σ Γ _ _ 8 star arguments eq_refl) |
                       exact (typed_argument_at Σ Γ _ _ 9 star arguments eq_refl)]|].
  all: split; [exact (typed_argument_at Σ Γ _ _ 7 star arguments eq_refl)|].
  all: first [pose proof (typed_argument_at Σ Γ _ _ 6 (maps [var 0] (var 1)) arguments eq_refl) as projection |
              pose proof (typed_argument_at Σ Γ _ _ 6 (maps [var 0] (var 2)) arguments eq_refl) as projection].
  all: cbn [sub_ty tr_ty map tr_tm] in projection.
  all: pose proof (arguments_length _ _ _ _ arguments) as width.
  all: rewrite RuleWidths.sg_ctx_length in width.
  all: cbn [total entry_size fib_size] in width.
  all: unfold at_ in projection; rewrite !nth_skipn in projection.
  all: rewrite length_skipn, width in projection.
  all: cbn [fib_size Nat.add Nat.sub] in projection.
  all: exact projection.
Qed.

Local Lemma unary_map_formed Σ Γ E X :
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_ty Γ (maps [E] X)).
Proof.
  intros E_typed X_typed. apply maps_formation_iff.
  split; [exact (term_context Σ Γ E star E_typed)|].
  split; [exact X_typed|now constructor].
Qed.

Theorem el_component_type_formed Σ Γ m d v s es σ τ h ones j {bz} :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  derivable Σ (j_args Γ τ (sg_ctx (el v s :: es))) ->
  j < mor_size (el v s) ->
  (let '(X, _, _) := el_at es σ in let '(X', _, _) := el_at es τ in
   0 < j -> derivable Σ (j_tm Γ (nth ((match es with proj _ :: _ => 1 | _ => 0 end) + j) h (var 0))
     (maps [X] X'))) ->
  (forall i, i < j ->
   derivable Σ (j_tm Γ (nth (j - S i) h (var 0))
     (comp_ty d es (el v s) i σ τ (skipn (j - i) h) ones))) ->
  derivable Σ (j_ty Γ (comp_ty d es (el v s) j σ τ h ones)).
Proof.
  intros registry placed source target bound base prior.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed source) as source_data.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed target) as target_data.
  destruct (el_at es σ) as [[X E] p] eqn:source_at.
  destruct (el_at es τ) as [[X' E'] p'] eqn:target_at.
  destruct source_data as (X_typed & E_typed & p_typed).
  destruct target_data as (X'_typed & E'_typed & p'_typed).
  cbn [mor_size] in bound.
  destruct j as [|[|[|[|j]]]]; try lia.
  - cbn [comp_ty]. rewrite source_at, target_at. now apply unary_map_formed.
  - cbn [comp_ty]. rewrite source_at, target_at.
    specialize (base (Nat.lt_0_succ 0)).
    specialize (prior 0 (Nat.lt_0_succ 0)).
    cbn [Nat.sub comp_ty] in prior. rewrite source_at, target_at in prior.
    apply equality_type_formation_at_last_gap;
      [now apply unary_map_formed|eapply thenm_typed|eapply thenm_typed]; eassumption.
  - cbn [comp_ty]. rewrite source_at, target_at.
    specialize (base (Nat.lt_0_succ 1)).
    apply equality_type_formation_at_last_gap; [|exact E_typed|].
    + eapply derive; [apply r_star|]. constructor; [exact (arguments_source _ _ _ _ source)|constructor].
    + now apply pull_typed.
  - cbn [comp_ty]. rewrite source_at, target_at.
    specialize (base (Nat.lt_0_succ 2)).
    pose proof (prior 0 ltac:(lia)) as total_map.
    pose proof (prior 1 ltac:(lia)) as comparison.
    pose proof (prior 2 ltac:(lia)) as equality.
    clear prior.
    cbn [Nat.sub comp_ty] in total_map, comparison, equality.
    rewrite source_at, target_at in total_map, comparison, equality.
    repeat rewrite nth_skipn in comparison.
    rewrite nth_skipn in equality.
    replace (2 + ((match es with proj _ :: _ => 1 | _ => 0 end) + 1)) with
      ((match es with proj _ :: _ => 1 | _ => 0 end) + 3) in comparison by lia.
    replace (1 + ((match es with proj _ :: _ => 1 | _ => 0 end) + 2)) with
      ((match es with proj _ :: _ => 1 | _ => 0 end) + 3) in equality by lia.
    pose proof (pull_typed _ _ _ _ _ _ _ registry E'_typed X_typed X'_typed p'_typed base) as pullback.
    apply equality_type_formation_at_last_gap.
    + now apply unary_map_formed.
    + now apply object_arrow_typed.
    + eapply into_pull_typed; eassumption.
Qed.

Theorem el_identity_first_components_typed Σ Γ m d v s es σ h ones {bz} :
  all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  let '(X, E, _) := el_at es σ in
  nth (match es with proj _ :: _ => 1 | _ => 0 end) h (var 0) = id_ob X ->
  derivable Σ (j_tm Γ (one_comp d es (el v s) 0 σ ones)
    (comp_ty d es (el v s) 0 σ σ h ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 1 σ ones)
    (comp_ty d es (el v s) 1 σ σ (id_ob E :: h) ones)).
Proof.
  intros placed structure.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed structure) as typed.
  destruct (el_at es σ) as [[X E] p] eqn:parameters.
  intros base_identity. destruct typed as (base & total & projection).
  cbn [one_comp comp_ty]. rewrite parameters.
  split; [now apply object_identity_typed|].
  replace ((match es with proj _ :: _ => 1 | _ => 0 end) + 1) with
    (S (match es with proj _ :: _ => 1 | _ => 0 end)) by lia.
  cbn [Nat.sub nth]. rewrite base_identity. now apply swap_one_typed.
Qed.

Theorem el_identity_comparisons_from_self_pull_right_unit Σ Γ m d v s es σ h ones {bz} :
  definitions_ok Σ -> all_entries m [] [] bz (el v s :: es) ->
  derivable Σ (j_args Γ σ (sg_ctx (el v s :: es))) ->
  let '(X, E, p) := el_at es σ in
  let P := pull_sg E X X p (id_ob X) in
  let B := gen P 0 in
  let l := self_pull_right_unit E X p in
  let prefix := swap_one E X p :: id_ob E :: h in
  nth (match es with proj _ :: _ => 1 | _ => 0 end) h (var 0) = id_ob X ->
  derivable Σ (j_tm Γ l (eqm B B (thenm B E B (gen P 1) (self_m E X p)) (id_ob B))) ->
  derivable Σ (j_tm Γ (one_comp d es (el v s) 2 σ ones)
    (comp_ty d es (el v s) 2 σ σ prefix ones)) /\
  derivable Σ (j_tm Γ (one_comp d es (el v s) 3 σ ones)
    (comp_ty d es (el v s) 3 σ σ (fst (self_pull E X p) :: prefix) ones)).
Proof.
  intros registry placed structure.
  pose proof (el_structure_arguments_typed _ _ _ _ _ _ _ placed structure) as typed.
  destruct (el_at es σ) as [[X E] p] eqn:parameters.
  destruct typed as (base & total & projection).
  cbn zeta. intros base_identity right.
  cbn [one_comp comp_ty]. rewrite parameters.
  set (offset := match es with proj _ :: _ => 1 | _ => 0 end) in *.
  replace (offset + 2) with (S (S offset)) by lia.
  replace (offset + 3) with (S (S (S offset))) by lia.
  cbn [nth]. rewrite base_identity.
  exact (self_pull_typed_from_right_unit _ _ _ _ _ registry total base projection right).
Qed.
