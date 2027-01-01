From Stdlib Require Import List Lia.
From CaTTExp.Facts Require Import Def19FamilyBoundaryActions Def19FamilyBoundaryShape.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19RestrictedFullnessClassifier Def19FillerClassifier Def19FillerParameters Def19FillerRegistry Def19FullnessValueWeakening.
From CaTTExp.Facts Require Import TransportFamilyRestriction FullStarFillers.
From CaTTExp.Facts Require Import SourceSubstitution ConeSubstitution Substitution
  StructurePairSubstitution GeneratorRenaming UnaryArrowTransport PasteSubstitution.
Import ListNotations.

Local Opaque thenm eqT pull_sg restricted_family_map family_map_into_pull transport d_value_at.

Local Definition filler_left F W H X h a b g c :=
  restricted_family_map F W H X h a b (Pair star star g c).
Local Definition filler_right F W H X h a b r :=
  transport 1 F (view (unary_arrow 0 W X (thenm W H X h a) (thenm W H X h b))) r.

Local Definition kappa_left F W H X h a b g c :=
  filler_lift_pair F W X (thenm W H X h a) (thenm W H X h b)
    (filler_left F W H X h a b g c).
Local Definition kappa_right F W H X h a b r :=
  filler_lift_pair F W X (thenm W H X h a) (thenm W H X h b)
    (filler_right F W H X h a b r).

Local Lemma kappa_left_substitution f v s G W H X h a b g c :
  length G = fib_size ->
  let F := Fam v s G in
  sub_pair f (kappa_left F W H X h a b g c) =
  kappa_left (sub_fam f F) (sub f W) (sub f H) (sub f X) (sub f h)
    (sub f a) (sub f b) (sub f g) (sub f c).
Proof.
  intro width. cbn zeta. unfold kappa_left, filler_left.
  rewrite filler_lift_pair_substitution, filler_restriction_substitution by exact width.
  rewrite !subst_thenm. reflexivity.
Qed.

Local Lemma kappa_right_substitution f v s G W H X h a b r :
  length G = fib_size ->
  let F := Fam v s G in
  sub_pair f (kappa_right F W H X h a b r) =
  kappa_right (sub_fam f F) (sub f W) (sub f H) (sub f X) (sub f h)
    (sub f a) (sub f b) (sub f r).
Proof.
  intro width. cbn zeta. unfold kappa_right, filler_right.
  rewrite filler_lift_pair_substitution, filler_unary_transport_substitution by exact width.
  now rewrite !subst_thenm.
Qed.

Local Transparent restricted_family_map.
Local Lemma filler_pair_annotations_irrelevant F W H X h a b T S g c :
  restricted_family_map F W H X h a b (Pair T S g c) =
  filler_left F W H X h a b g c.
Proof. unfold filler_left. unfold restricted_family_map. reflexivity. Qed.
Local Opaque restricted_family_map.

Local Definition outer_shift k i := var (k + i).

Local Lemma filler_sub_shifted_arguments s k t :
  sub (at_ s) (sub (up_sub (length s) (outer_shift k)) (wk (length s) t)) = wk k t.
Proof.
  rewrite sub_wk_ambient, SourceSubstitution.subst_args_cancel_wk. symmetry. apply wk_as_sub.
Qed.

Local Lemma filler_cons_weakened_pair z args p :
  sub_pair (at_ (z :: args)) (wk_pair 1 p) = sub_pair (at_ args) p.
Proof.
  unfold sub_pair, wk_pair. cbn [pT pS fst_ snd_]. f_equal.
  - unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp.
    intro i. reflexivity.
  - rewrite ren_ty_as_sub. apply sub_ty_comp.
    intros [|i]; [reflexivity|].
    unfold wk_in, up_ren. cbn [Nat.ltb Nat.leb Nat.add Nat.sub]. rewrite Nat.sub_0_r.
    change (up_sub 1 (at_ (z :: args)) (1 + S i) = up_sub 1 (at_ args) (1 + i)).
    rewrite !up_sub_shift.
    reflexivity.
  - rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
  - rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
Qed.

Local Lemma filler_cons_eq_snd z args left right :
  sub_ty (at_ (z :: args)) (eq_snd_over left right) =
  eq_snd (sub_pair (at_ args) left) (sub_pair (at_ args) right) z.
Proof.
  unfold eq_snd_over. rewrite eq_snd_substitution, !filler_cons_weakened_pair. reflexivity.
Qed.

Local Definition base_left :=
  let H := gen (wk_sg 3 fullness_arrows) in
  let d := d_value_at 3 in
  kappa_left (fam Cart Before 3) (var 2) (H 0) (var (fib_size + 3))
    (var 1) (H 1) (H 2) (fst d) (snd d).
Local Definition base_right :=
  let H := gen (wk_sg 3 fullness_arrows) in
  kappa_right (fam Cart Before 3) (var 2) (H 0) (var (fib_size + 3))
    (var 1) (H 1) (H 2) (var 0).
Local Definition base_entry :=
  let F := fam Cart Before 3 in
  let X := var (fib_size + 3) in
  let H := gen (wk_sg 3 fullness_arrows) in
  let a := thenm (var 2) (H 0) X (var 1) (H 1) in
  let b := thenm (var 2) (H 0) X (var 1) (H 2) in
  let d := d_value_at 3 in
  filler_boundary_entry Before (vs 3 8) (var 2) X a b
    (filler_left F (var 2) (H 0) X (var 1) (H 1) (H 2) (fst d) (snd d))
    (filler_right F (var 2) (H 0) X (var 1) (H 1) (H 2) (var 0)).

Local Transparent d_value_at.
Local Lemma base_entry_exact :
  fullness_fillers = Sg Last (base_entry :: filler_initial).
Proof.
  unfold filler_initial, fullness_fillers, full_star_fillers, base_entry, d_value_at.
  reflexivity.
Qed.

Local Opaque d_value_at.

Local Lemma base_entry_types f es :
  (part_ty es (sub_entry f base_entry) 0, part_ty es (sub_entry f base_entry) 1) =
  (eq_fst (sub_pair f base_left) (sub_pair f base_right),
   eq_snd_over (sub_pair f base_left) (sub_pair f base_right)).
Proof.
  unfold base_entry, base_left, base_right.
  cbn zeta.
  rewrite (filler_boundary_parts_substitution f es es) by reflexivity.
  unfold kappa_left, kappa_right.
  (* Use the projections of the common pair before the ambient action. *)
  match goal with
  | |- (sub_ty f (part_ty ?es ?e 0), sub_ty (up_sub 1 f) (part_ty ?es ?e 1)) = _ =>
    lazymatch e with
    | filler_boundary_entry ?s ?G ?W ?X ?a ?b ?L ?R =>
      let types := fresh in
      pose proof (filler_boundary_parts es s G W X a b L R eq_refl) as types;
      cbn zeta in types; pose proof (f_equal fst types) as first;
      pose proof (f_equal snd types) as second; cbn [fst snd] in first, second; rewrite first, second
    end
  end.
  now rewrite eq_fst_substitution, eq_snd_over_substitution.
Qed.

Local Definition fixture_depth := S Def19FillerClassifier.d_components.
Local Definition fixture_Q := gen (wk_sg fixture_depth fullness_fillers).
Local Definition fixture_H := gen (wk_sg fixture_depth fullness_arrows).
Local Definition fixture_prefix := [fixture_Q 2; fixture_Q 1; fixture_Q 0].
Local Definition base_shift := up_sub 3 (outer_shift fixture_depth).
Local Definition base_action := compose_sub base_shift (at_ fixture_prefix).
Local Definition fixture_F := fam Cart Before fixture_depth.
Local Definition fixture_X := var (fib_size + fixture_depth).

Local Definition concrete_left :=
  let d := d_value_at fixture_depth in
  kappa_left fixture_F (fixture_Q 0) (fixture_H 0) fixture_X
    (fixture_Q 1) (fixture_H 1) (fixture_H 2) (fst d) (snd d).
Local Definition concrete_right :=
  kappa_right fixture_F (fixture_Q 0) (fixture_H 0) fixture_X
    (fixture_Q 1) (fixture_H 1) (fixture_H 2) (fixture_Q 2).

Local Lemma base_action_on_ambient t : sub base_action (wk 3 t) = wk fixture_depth t.
Proof.
  transitivity (sub (at_ fixture_prefix) (sub base_shift (wk 3 t))).
  - symmetry. apply sub_tm_comp. reflexivity.
  - exact (filler_sub_shifted_arguments fixture_prefix fixture_depth t).
Qed.

Local Lemma base_action_on_H i :
  sub base_action (gen (wk_sg 3 fullness_arrows) i) = fixture_H i.
Proof. exact (base_action_on_ambient (gen fullness_arrows i)). Qed.

Local Lemma base_action_on_family :
  sub_fam base_action (fam Cart Before 3) = fixture_F.
Proof. reflexivity. Qed.

Local Lemma base_action_on_fst_d :
  sub base_action (fst (d_value_at 3)) = fst (d_value_at fixture_depth).
Proof.
  rewrite (filler_d_value_weakening 3), (filler_d_value_weakening fixture_depth).
  destruct (d_value_at 0) as [g c]. exact (base_action_on_ambient g).
Qed.

Local Lemma base_action_on_snd_d :
  sub base_action (snd (d_value_at 3)) = snd (d_value_at fixture_depth).
Proof.
  rewrite (filler_d_value_weakening 3), (filler_d_value_weakening fixture_depth).
  destruct (d_value_at 0) as [g c]. exact (base_action_on_ambient c).
Qed.

Local Lemma base_action_on_left : sub_pair base_action base_left = concrete_left.
Proof.
  unfold base_left, concrete_left. unfold fam at 1.
  rewrite kappa_left_substitution by reflexivity.
  fold (fam Cart Before 3). rewrite base_action_on_family, !base_action_on_H, base_action_on_fst_d, base_action_on_snd_d.
  reflexivity.
Qed.

Local Lemma base_action_on_right : sub_pair base_action base_right = concrete_right.
Proof.
  unfold base_right, concrete_right. unfold fam at 1.
  rewrite kappa_right_substitution by reflexivity.
  fold (fam Cart Before 3). now rewrite base_action_on_family, !base_action_on_H.
Qed.

Local Lemma filler_sub_pair_comp f g p :
  sub_pair g (sub_pair f p) = sub_pair (compose_sub f g) p.
Proof.
  unfold sub_pair. cbn [pT pS fst_ snd_]. f_equal.
  - apply sub_ty_comp. reflexivity.
  - apply sub_ty_comp, up_sub_comp. reflexivity.
  - apply sub_tm_comp. reflexivity.
  - apply sub_tm_comp. reflexivity.
Qed.

Local Lemma fixture_Q_head :
  exists tail,
    entries (wk_sg fixture_depth fullness_fillers) = sub_entry base_shift base_entry :: tail.
Proof.
  rewrite filler_wk_signature_as_sub, base_entry_exact.
  eexists. reflexivity.
Qed.

Local Lemma fixture_Q_size : sg_size (wk_sg fixture_depth fullness_fillers) = 5.
Proof.
  rewrite filler_wk_signature_as_sub, substituted_signature_entry_size, base_entry_exact. reflexivity.
Qed.

Local Lemma fixture_generator_types :
  generator_result_type (wk_sg fixture_depth fullness_fillers) 3 =
    eq_fst concrete_left concrete_right /\
  generator_result_type (wk_sg fixture_depth fullness_fillers) 4 =
    eq_snd concrete_left concrete_right (fixture_Q 3).
Proof.
  destruct fixture_Q_head as [tail head_].
  unfold generator_result_type.
  rewrite fixture_Q_size.
  change ((nth 1 (sg_ctx (entries (wk_sg fixture_depth fullness_fillers))) star)[^ fixture_prefix] = eq_fst concrete_left concrete_right /\
    (nth 0 (sg_ctx (entries (wk_sg fixture_depth fullness_fillers))) star)[^ (fixture_Q 3 :: fixture_prefix)] = eq_snd concrete_left concrete_right (fixture_Q 3)).
  rewrite head_.
  change ((part_ty (sub_entry base_shift base_entry :: tail) (sub_entry base_shift base_entry) 0)[^ fixture_prefix] = eq_fst concrete_left concrete_right /\
    (part_ty (sub_entry base_shift base_entry :: tail) (sub_entry base_shift base_entry) 1)[^ (fixture_Q 3 :: fixture_prefix)] = eq_snd concrete_left concrete_right (fixture_Q 3)).
  pose proof (base_entry_types base_shift (sub_entry base_shift base_entry :: tail)) as exact_shape.
  pose proof (f_equal fst exact_shape) as first.
  pose proof (f_equal snd exact_shape) as second. cbn [fst snd] in first, second.
  rewrite first, second, eq_fst_substitution, filler_cons_eq_snd, !filler_sub_pair_comp.
  fold base_action. split.
  - exact (f_equal2 eq_fst base_action_on_left base_action_on_right).
  - exact (f_equal2 (fun l r => eq_snd l r (fixture_Q 3)) base_action_on_left base_action_on_right).
Qed.

Local Definition concrete_sub11 :=
  let d := d_value_at fixture_depth in
  [var 1; var 2; snd d; fst d; fixture_Q 2; var 3; fixture_H 2; fixture_H 1;
    fixture_Q 1; fixture_Q 0; fixture_H 0] ++ vs fixture_depth 9.
Local Definition concrete_sub12 := fixture_Q 3 :: concrete_sub11.

Local Lemma concrete_sub_arguments :
  opaque_filler_arguments = fixture_Q 4 :: concrete_sub12.
Proof.
  unfold opaque_filler_arguments, concrete_sub12, concrete_sub11.
  change (S Def19FillerClassifier.d_components) with fixture_depth.
  destruct (d_value_at fixture_depth). reflexivity.
Qed.

Local Lemma generic_kappa_forms n :
  (n = 11 \/ n = 12) ->
  let F := Def19FillerParameters.f n in
  let X := Def19FillerParameters.x n in
  let W := var (n - 2) in let H := var (n - 1) in let h := var (n - 3) in
  let a := var (n - 4) in let b := var (n - 5) in
  Def19FillerParameters.κ n =
    kappa_left F W H X h a b (var (n-8)) (var (n-9)) /\
  Def19FillerParameters.κ' n =
    kappa_right F W H X h a b (var (n-7)).
Proof.
  intros [shape | shape]; subst n; cbn zeta; split.
  all: unfold Def19FillerParameters.κ, Def19FillerParameters.κ',
    Def19FillerParameters.lift_family, Def19FillerParameters.restricted,
    Def19FillerParameters.supplied_pair, kappa_left, kappa_right, filler_lift_pair.
  all: try rewrite filler_pair_annotations_irrelevant.
  all: reflexivity.
Qed.

Local Lemma concrete_sub11_lifts :
  sub_pair (at_ concrete_sub11) (Def19FillerParameters.κ 11) = concrete_left /\
  sub_pair (at_ concrete_sub11) (Def19FillerParameters.κ' 11) = concrete_right.
Proof.
  destruct (generic_kappa_forms 11 (or_introl eq_refl)) as [left right].
  rewrite left, right. unfold Def19FillerParameters.f, fam.
  rewrite kappa_left_substitution, kappa_right_substitution by reflexivity.
  split; reflexivity.
Qed.

Local Lemma concrete_sub12_lifts :
  sub_pair (at_ concrete_sub12) (Def19FillerParameters.κ 12) = concrete_left /\
  sub_pair (at_ concrete_sub12) (Def19FillerParameters.κ' 12) = concrete_right.
Proof.
  destruct (generic_kappa_forms 12 (or_intror eq_refl)) as [left right].
  rewrite left, right. unfold Def19FillerParameters.f, fam.
  rewrite kappa_left_substitution, kappa_right_substitution by reflexivity.
  split; reflexivity.
Qed.

From CaTTExp.Facts Require Import PreparedArgumentSelection.
From CaTTExp.Facts Require Import SharedArgumentSubstitution.

Theorem fixture_kappa4_exact Γ :
  prepared_argument_judgment Γ opaque_filler_arguments filler_context 0 =
    Some (j_tm Γ (fixture_Q 4) (generator_result_type (wk_sg fixture_depth fullness_fillers) 4)).
Proof.
  rewrite concrete_sub_arguments.
  cbn [prepared_argument_judgment filler_context]. rewrite shared_sub_ty_eq.
  rewrite eq_snd_substitution.
  apply (f_equal (fun T => Some (j_tm Γ (fixture_Q 4) T))).
  etransitivity.
  - exact (f_equal2 (fun l r => eq_snd l r (fixture_Q 3))
      (Logic.proj1 concrete_sub12_lifts) (Logic.proj2 concrete_sub12_lifts)).
  - symmetry. exact (Logic.proj2 fixture_generator_types).
Qed.

Theorem fixture_kappa3_exact Γ :
  prepared_argument_judgment Γ opaque_filler_arguments filler_context 1 =
    Some (j_tm Γ (fixture_Q 3) (generator_result_type (wk_sg fixture_depth fullness_fillers) 3)).
Proof.
  rewrite concrete_sub_arguments. unfold concrete_sub12.
  cbn [prepared_argument_judgment filler_context Def19FillerParameters.g12]. rewrite shared_sub_ty_eq.
  rewrite eq_fst_substitution.
  apply (f_equal (fun T => Some (j_tm Γ (fixture_Q 3) T))).
  etransitivity.
  - exact (f_equal2 eq_fst (Logic.proj1 concrete_sub11_lifts) (Logic.proj2 concrete_sub11_lifts)).
  - symmetry. exact (Logic.proj1 fixture_generator_types).
Qed.

From CaTTExp.Tests Require Import Def19TransportParameters Def19FillerTargetTyping Def19RecordedTensor Def19FillerContextStages.
From CaTTExp.Facts Require Import SubstitutionJudgment Presupposition KernelDecidable.

Local Lemma generator_reuse Σ Γ P i A j :
  derivable Σ (j_tm Γ (gen P i) A) -> j < sg_size P ->
  derivable Σ (j_tm Γ (gen P j) (generator_result_type P j)).
Proof.
  intros typed bound. apply term_derivation_iff in typed as (ps & row & premises).
  cbn [rule_tm] in row. destruct (i <? sg_size P); [|discriminate].
  injection row as <- <-.
  apply term_derivation_iff. eexists. split; [|exact premises].
  unfold generator_result_type. cbn [rule_tm].
  now rewrite (Logic.proj2 (Nat.ltb_lt j (sg_size P)) bound).
Qed.

Local Definition fixture_context :=
  sg_ctx Def19FillerClassifier.fullness_e ++ Def19TensorShape.terminal_family_context.

Local Lemma fixture_generator_zero Σ :
  derivable Σ (j_sub fixture_context concrete_e_source_arguments generic_e_source_context) ->
  exists A, derivable Σ (j_tm fixture_context (fixture_Q 0) A).
Proof.
  intro source.
  apply substitution_iff in source as [_ args].
  unfold concrete_e_source_arguments, generic_e_source_context in args.
  cbn zeta in args.
  do 6 (apply arguments_ext_iff in args as [args _]).
  apply arguments_ext_iff in args as [_ typed].
  eexists. exact typed.
Qed.

Definition non_kappa_argument_acceptance (_ : unit) :=
  check_kernel (compact_filler_registry tt)
    (j_args fixture_context concrete_sub11 Def19FillerParameters.g11).

Theorem fixture_filler_substitution_from_parts Σ :
  derivable Σ (j_ctx filler_context) ->
  derivable Σ (j_args fixture_context concrete_sub11 Def19FillerParameters.g11) ->
  derivable Σ (j_sub fixture_context concrete_e_source_arguments generic_e_source_context) ->
  derivable Σ (j_sub fixture_context opaque_filler_arguments filler_context).
Proof.
  intros formed args accepted.
  destruct (fixture_generator_zero Σ accepted) as [A typed].
  pose proof (generator_reuse _ _ _ _ _ 3 typed ltac:(rewrite fixture_Q_size; lia)) as typed3.
  pose proof (generator_reuse _ _ _ _ _ 4 typed ltac:(rewrite fixture_Q_size; lia)) as typed4.
  apply substitution_iff. split; [exact formed|].
  rewrite concrete_sub_arguments. unfold filler_context, concrete_sub12, Def19FillerParameters.g12.
  apply arguments_ext_iff. split.
  - apply arguments_ext_iff. split; [exact args|].
    pose proof (f_equal (fun r => match r with Some (j_tm _ _ T) => T | _ => star end)
      (fixture_kappa3_exact fixture_context)) as exact_type.
    rewrite concrete_sub_arguments in exact_type.
    cbn [prepared_argument_judgment filler_context Def19FillerParameters.g12 concrete_sub12] in exact_type.
    rewrite shared_sub_ty_eq in exact_type.
    exact (eq_ind_r (fun T => derivable Σ (j_tm fixture_context (fixture_Q 3) T)) typed3 exact_type).
  - change (derivable Σ (j_tm fixture_context (fixture_Q 4)
      (sub_ty (at_ concrete_sub12) (eq_snd (Def19FillerParameters.κ 12)
        (Def19FillerParameters.κ' 12) (var 0))))).
    pose proof (f_equal (fun r => match r with Some (j_tm _ _ T) => T | _ => star end)
      (fixture_kappa4_exact fixture_context)) as exact_type.
    rewrite concrete_sub_arguments in exact_type.
    cbn [prepared_argument_judgment filler_context] in exact_type.
    rewrite shared_sub_ty_eq in exact_type.
    exact (eq_ind_r (fun T => derivable Σ (j_tm fixture_context (fixture_Q 4) T)) typed4 exact_type).
Qed.
