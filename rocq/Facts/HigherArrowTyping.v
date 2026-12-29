(* The arrow of an equality in a directed multimap ladder. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CellChecks ContractionReflexivity ContractionReflexivityTyping
  ContractionTrace NamedScope ReflexivityDirected ReflexivityEquality ReflexivityTemplate
  RenamingInduction RenamingSyntax SubstitutionJudgment TypedRenaming.

Local Definition higher_arrow_result H :=
  cell To (gap_of H) (wk_ty 3 (reflexivity_shape_type H)) (var 2) (var 1).

Local Lemma higher_arrow_template H x y c :
  base_of H <> None ->
  arrow_of H x y c =
  coh (reflexivity_context (with_face H Eq x y)) (higher_arrow_result H)
    (c :: y :: x :: rev (shape_args H)).
Proof.
  intros has_base. unfold arrow_of, arrow_in, gencoh, higher_arrow_result.
  assert (result : arrow_ty (set_gap (gap_of H) (generic 0 H)) (var (shape_size H))
     (var (S (shape_size H))) = to_ (generic 0 H) (var (shape_size H)) (var (S (shape_size H)))).
  { destruct H as [[[Xs Z]|] g fs]; [reflexivity|contradiction]. }
  rewrite result, tel_ctx_app, length_app, generic_ctx_length, rev_app_distr.
  rewrite reflexivity_context_add_face.
  unfold reflexivity_shape_context, reflexivity_shape_type.
  set (D := tel_ctx (generic_ctx 0 H)).
  set (n := shape_size H).
  set (A := ty_of (generic 0 H)).
  set (g := gap_of H).
  change (coh (cell Eq g (lower_ty (S (S n)) A)
    (var (S (S n) - 1 - n)) (var (S (S n) - 1 - S n)) ::
    lower_ty (S n) A :: lower_ty n A :: D)
    (cell To g (lower_ty (n + 3) A) (var (n + 3 - 1 - n)) (var (n + 3 - 1 - S n)))
    (c :: y :: x :: rev (shape_args H)) =
    coh (cell Eq g (wk_ty 2 (lower_ty n A)) (var 1) (var 0) ::
      wk_ty 1 (lower_ty n A) :: lower_ty n A :: D)
    (cell To g (wk_ty 3 (lower_ty n A)) (var 2) (var 1))
    (c :: y :: x :: rev (shape_args H))).
  replace (S (S n)) with (n + 2) by lia.
  replace (S n) with (n + 1) by lia.
  rewrite (reflexivity_lower_ambient n 2 A), (reflexivity_lower_ambient n 1 A),
    (reflexivity_lower_ambient n 3 A) by (unfold A, n; apply ty_of_scope, generic_hom_scope).
  repeat f_equal; lia.
Qed.

(* In a pasting the only positive chain with zero boundary is the empty chain. *)
Local Lemma directed_identity_cell D names g A p z :
  NoDup names -> pasting D names -> D p = A -> A <> star ->
  value_of D names (var p) z ->
  the_cell D names (cell To g A (var p) (var p)) [].
Proof.
  intros distinct pasted <- nonstar valued.
  inversion valued as [D' ns X inside object | D' ns c Xs Z inside inputs output base directed |]; subst.
  - contradiction.
  - eapply one_cell; [exact base|exact valued|exact valued|].
    split.
    + split; [exact inputs|]. split; [exact output|]. split; [constructor|].
      apply Permutation_refl.
    + intros z' (_ & _ & allowed & balanced).
      apply Permutation_app_inv_r in balanced.
      rewrite (positive_chain_zero_boundary _ _ _ _ _ _ _ distinct pasted allowed balanced).
      constructor.
Qed.

Local Lemma higher_arrow_coherent H x y :
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  side_holds (s_gap To (gap_of H) (ty_of H)) ->
  coherent (reflexivity_context (with_face H Eq x y)) (higher_arrow_result H).
Proof.
  intros directed bound gap.
  set (K := with_face H Eq x y).
  set (B := reflexivity_shape_type H).
  set (P := [reflexivity_shape_type K; wk_ty 1 B]).
  set (C := reflexivity_context K).
  split; [discriminate|]. split; [exact (Logic.proj1 (reflexivity_template_operation_free K))|].
  split.
  - constructor; try constructor. exact (Logic.proj2 (reflexivity_shape_free H) 3).
  - destruct (reflexivity_remove_top_eq [] H x y var (fun _ _ => eq_refl))
      as (next & first & shape & names & fixed & solved).
    change (step C (State var (seq 0 (length C))) next) in first.
    change (C = P ++ reflexivity_context H) in shape.
    change (rest next = seq (length P) (length (reflexivity_context H))) in names.
    change (forall i, length P <= i -> kappa next i = var i) in fixed.
    change (solves_equality C (kappa next) 0) in solved.
    destruct (reflexivity_directed_tail H P (kappa next) directed bound fixed)
      as (no_eq & pasted & z & value).
    rewrite <- shape, <- names in no_eq, pasted, value.
    exists next. split.
    + split; [split|exact pasted].
      * eapply steps_one; [exact first|constructor].
      * exact no_eq.
    + exists [].
      assert (top : tyat C 2 = wk_ty 3 B).
      { rewrite shape. exact (reflexivity_tyat_top P B (reflexivity_shape_context H)). }
      assert (current : now C next 2 = wk_ty 3 B).
      { pose proof (reflexivity_now_fixed P (reflexivity_context H)
          (kappa next) (rest next) 0 fixed) as unchanged.
        rewrite Nat.add_0_r, <- shape in unchanged.
        change (now C next 2 = tyat C 2) in unchanged.
        now rewrite unchanged, top. }
      assert (carrier : sub_ty (kappa next) (wk_ty 3 B) = wk_ty 3 B).
      { unfold now in current. now rewrite top in current. }
      assert (identified : kappa next 2 = kappa next 1).
      { pose proof (reflexivity_eq_tyat_top [] H x y) as equality_type.
        change (tyat C 0 = cell Eq (gap_of H) (wk_ty 3 B) (var 2) (var 1)) in equality_type.
        unfold solves_equality in solved. rewrite equality_type in solved.
        exact (Logic.proj1 solved). }
      unfold higher_arrow_result. cbn [sub_ty tr_ty tr_tm]. fold B.
      rewrite carrier, <- identified, (fixed 2 (le_n 2)).
      apply (directed_identity_cell _ _ _ _ _ z); [|exact pasted|exact current| |exact value].
      * rewrite names. apply seq_NoDup.
      * assert (valid_gap : side_holds (s_gap To (gap_of H) (wk_ty 3 B))).
        { apply rename_gap, reflexivity_shape_gap. exact gap. }
        intro object. rewrite object in valid_gap. cbn [side_holds] in valid_gap.
        destruct valid_gap as [_ [impossible _]]. discriminate.
Qed.

Local Lemma higher_arrow_typed_from_template Σ Γ H x y c :
  base_of H <> None ->
  all_to (ty_of H) -> gap_of H <= length (inputs H) ->
  side_holds (s_gap To (gap_of H) (ty_of H)) ->
  derivable Σ (j_ty Γ (eq_ H x y)) ->
  derivable Σ (j_tm Γ c (eq_ H x y)) ->
  derivable Σ (j_tm Γ (arrow_of H x y c) (to_ H x y)).
Proof.
  intros has_base directed bound gap formed typed. rewrite higher_arrow_template by exact has_base.
  set (K := with_face H Eq x y).
  set (B := reflexivity_shape_type H).
  set (C := reflexivity_context K).
  set (args := rev (shape_args K)).
  assert (type_K : ty_of K = eq_ H x y) by apply reflexivity_type_add_face.
  assert (formed_K : derivable Σ (j_ty Γ (ty_of K))) by now rewrite type_K.
  destruct (reflexivity_shape_formed Σ Γ K formed_K) as (shape & weakened).
  pose proof (weakened [] shape) as top. cbn [app length] in top.
  change (derivable Σ (j_ty (reflexivity_shape_context K)
    (ren_ty (fun i => i) (reflexivity_shape_type K)))) in top.
  rewrite ren_ty_id in top.
  pose proof (reflexivity_context_extend _ _ _ top) as formed_context.
  change (derivable Σ (j_ctx C)) in formed_context.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & _ & _ & _).
  destruct (reflexivity_shape_formed Σ Γ H base) as (_ & weakened_base).
  destruct (reflexivity_shape_arguments Σ Γ K formed_K) as (arguments & instantiated).
  fold args in arguments, instantiated.
  assert (canonical_args : args = y :: x :: rev (shape_args H)).
  { unfold args, K. now rewrite reflexivity_shape_args_add_face, rev_app_distr. }
  assert (instantiation : (higher_arrow_result H)[^ c :: args] = to_ H x y).
  { unfold higher_arrow_result, to_. rewrite canonical_args.
    change (cell To (gap_of H) ((wk_ty (length [c; y; x]) B)
      [^ [c; y; x] ++ rev (shape_args H)]) x y = cell To (gap_of H) (ty_of H) x y).
    rewrite reflexivity_substitute_outer. unfold B.
    now rewrite (Logic.proj2 (reflexivity_shape_arguments Σ Γ H base)). }
  assert (context_entries : C =
    reflexivity_shape_type K :: wk_ty 1 B :: B :: reflexivity_shape_context H).
  { unfold C, K, B. now rewrite reflexivity_context_add_face, reflexivity_shape_type_add_face. }
  rewrite <- canonical_args, <- instantiation.
  apply reflexivity_apply_coherence; [|now apply higher_arrow_coherent|].
  - unfold higher_arrow_result. apply reflexivity_cell_formation.
    + change (derivable Σ (j_ty C (wk_ty 3 B))).
      rewrite context_entries in formed_context |- *.
      exact (weakened_base [reflexivity_shape_type K; wk_ty 1 B; B] formed_context).
    + change (derivable Σ (j_tm C (var 2) (wk_ty 3 B))).
      apply variable_derivable; [exact formed_context|now rewrite context_entries].
    + change (derivable Σ (j_tm C (var 1) (wk_ty 3 B))).
      replace (wk_ty 3 B) with (wk_ty 2 (wk_ty 1 B)) by (rewrite wk_ty_plus; reflexivity).
      apply variable_derivable; [exact formed_context|now rewrite context_entries].
    + apply rename_gap, reflexivity_shape_gap. exact gap.
  - apply substitution_iff. split; [exact formed_context|].
    apply arguments_ext_iff. split; [exact arguments|].
    now rewrite instantiated, type_K.
Qed.

Local Lemma directed_view_base A : all_to A -> base_of (view A) <> None.
Proof. induction A; cbn [all_to view base_of]; intuition discriminate. Qed.

Lemma higher_arrow_typed Σ Γ g A x y c :
  A <> star ->
  derivable Σ (j_ty Γ (cell To g A x y)) ->
  derivable Σ (j_tm Γ c (cell Eq g A x y)) ->
  derivable Σ (j_tm Γ (arrow_of (inverse_hom g A) x y c) (cell To g A x y)).
Proof.
  intros nonstar formed typed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (base & source & target & gap).
  destruct (formed_directed_type _ _ _ base (Logic.proj1 gap eq_refl)) as [object|directed]; [contradiction|].
  assert (same : inverse_hom g A = set_gap g (view A)).
  { destruct A as [|Xs Z|k h B u v]; try reflexivity.
    destruct gap as [_ equality]. cbn [side_holds] in equality. subst h.
    unfold inverse_hom. cbn [view].
    destruct (view B) as [b gap fs]. now destruct fs. }
  rewrite same. set (H := set_gap g (view A)).
  assert (Htype : ty_of H = A) by exact (reflexivity_view_at_formed _ _ _ _ _ _ _ formed).
  assert (Hgap : gap_of H = g) by reflexivity.
  assert (Hbound : gap_of H <= length (inputs H)) by
    exact (reflexivity_view_gap_bound _ _ _ _ _ _ _ formed).
  assert (Heq : derivable Σ (j_ty Γ (eq_ H x y))).
  { unfold eq_. rewrite Htype, Hgap. apply reflexivity_cell_formation; try assumption.
    destruct A; [contradiction| |]; cbn [side_holds] in *; intuition discriminate. }
  change (derivable Σ (j_tm Γ (arrow_of H x y c) (cell To (gap_of H) A x y))).
  rewrite <- Htype at 1. apply higher_arrow_typed_from_template.
  - exact (directed_view_base _ directed).
  - now rewrite Htype.
  - exact Hbound.
  - now rewrite Htype, Hgap.
  - exact Heq.
  - unfold eq_. now rewrite Htype, Hgap.
Qed.
