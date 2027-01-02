(* Compare the repeated lift to the lift using the transported terminal identities. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  AbsolutePositiveDiagonalComparison AbsoluteTerminalIdentity AbsoluteTerminalModelEquality
  ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityCongruenceTyping EqualityPathTransport EqualityPointElimination
  EqualityTelescopeFormation MorphismTelescopeFormation RecordedSignatureSyntax RenamingSyntax RenamingSound
  ResidualFormation ResultTypeFormation RuleWidths SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Definition paired_terminal_lift g k C s x y z :=
  terminal_pair_lift true g (S k) C (y::x::s) z z.

Local Definition normalized_terminal_lift g k C s x y p :=
  paired_terminal_lift g k C s x y (terminal_moved_identity g k C s x y p).

Local Lemma paired_terminal_lift_substitution rho g k C s x y z :
  sub rho (paired_terminal_lift g k C s x y z) =
  paired_terminal_lift g k (sub rho C) (sub_args rho s) (sub rho x) (sub rho y) (sub rho z).
Proof.
  unfold paired_terminal_lift.
  now rewrite terminal_pair_lift_substitution.
Qed.

Local Definition terminal_lift_path_type g k C s :=
  maps [last s (var 0)] (absolute_parallel_apex g (S (S k)) C).

Local Definition terminal_normalization_base g k C s x :=
  paired_terminal_lift g k C s x x (terminal_native_identity g k C s x).

Local Definition terminal_normalization_motive g k C s x :=
  let D := terminal_lift_path_type g k C s in
  eqT (wk_ty 2 D) (wk 2 (terminal_normalization_base g k C s x))
    (normalized_terminal_lift g k (wk 2 C) (map (wk 2) s) (wk 2 x) (var 1) (var 0)).

Local Lemma terminal_normalization_instance g k C s x y p :
  length s = 1+2*k ->
  (terminal_normalization_motive g k C s x)[^ [p;y]] =
    eqT (terminal_lift_path_type g k C s)
      (terminal_normalization_base g k C s x) (normalized_terminal_lift g k C s x y p).
Proof.
  intro width. unfold terminal_normalization_motive,normalized_terminal_lift.
  rewrite subst_eqT, paired_terminal_lift_substitution, terminal_moved_identity_substitution by now rewrite length_map.
  rewrite (EqualityCongruenceTyping.cancel_type_weakening _ [p;y]).
  change (eqT (terminal_lift_path_type g k C s)
    (sub (at_ [p;y]) (wk 2 (terminal_normalization_base g k C s x)))
    (paired_terminal_lift g k (sub (at_ [p;y]) (wk 2 C))
      (sub_args (at_ [p;y]) (map (wk 2) s)) (sub (at_ [p;y]) (wk 2 x)) y
      (terminal_moved_identity g k (sub (at_ [p;y]) (wk 2 C))
        (sub_args (at_ [p;y]) (map (wk 2) s)) (sub (at_ [p;y]) (wk 2 x)) y p)) =
    eqT (terminal_lift_path_type g k C s) (terminal_normalization_base g k C s x)
      (paired_terminal_lift g k C s x y (terminal_moved_identity g k C s x y p))).
  assert (fixed : forall t, sub (at_ [p;y]) (wk 2 t) = t) by
    exact (SourceSubstitution.subst_args_cancel_wk [p;y]).
  rewrite !fixed. unfold sub_args. rewrite map_map.
  assert (terms : forall t, sub (at_ [p;y]) (wk 2 t) = (fun v => v) t) by exact fixed.
  now rewrite (map_ext _ _ terms),map_id.
Qed.

Local Lemma paired_terminal_lift_typed Sigma Gamma g k C s x y z :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma z (cell To g A x y)) ->
  derivable Sigma (j_tm Gamma (paired_terminal_lift g k C s x y z) (terminal_lift_path_type g k C s)).
Proof.
  intros checked gap Ct model A xt yt zt.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  assert (extended : derivable Sigma (j_args Gamma (y::x::s) (sg_ctx (entries (parallel_sg g (S k) C)))))
    by now apply AbsolutePositiveDelta.pair_arguments.
  pose proof (terminal_pair_lift_typed Sigma Gamma true g (S k) C (y::x::s) z z checked gap Ct extended) as lift_t.
  rewrite terminal_pair_type in lift_t by lia. fold A in lift_t.
  specialize (lift_t zt zt).
  unfold terminal_lift_path_type,paired_terminal_lift.
  destruct s; [discriminate|exact lift_t].
Qed.

Local Lemma terminal_normalization_motive_formed Sigma Gamma g k C s x :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_ctx (eq_point_type true g A x :: A :: Gamma)) ->
  derivable Sigma (j_ty (eq_point_type true g A x :: A :: Gamma) (terminal_normalization_motive g k C s x)).
Proof.
  intros checked gap positive Ct model A xt ctx.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  set (E := [eq_point_type true g A x;A]).
  set (F := E ++ Gamma).
  fold F in ctx.
  pose proof (terminal_native_identity_typed Sigma Gamma g k C s x checked gap positive ltac:(lia) xt) as ident.
  pose proof (paired_terminal_lift_typed Sigma Gamma g k C s x x _ checked gap Ct model xt xt ident) as lt.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked ctx Ct) as wC.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked ctx xt) as wx.
  pose proof (weaken_typed_term_aligned Sigma Gamma E _ _ checked ctx lt) as wl.
  pose proof (weaken_relative_arguments Sigma Gamma E _ _ checked ctx model) as wm.
  change (length E) with 2 in wC,wx,wl,wm.
  pose proof (weakened_operation_signature_context Last 2 (entries (parallel_sg g k C))
    (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g k C)) as display.
  change (Sg Last (entries (parallel_sg g k C))) with (parallel_sg g k C) in display.
  rewrite ConeSubstitution.wk_sg_as_sub,absolute_parallel_substitution, <- wk_as_sub in display.
  rewrite <- display in wm.
  assert (weak_shape : (absolute_parallel_first_ty g k (wk 2 C))[^map (wk 2) s] = wk_ty 2 A).
  { unfold wk_ty,A. rewrite ren_ty_as_sub.
    pose proof (terminal_type_substitution (fun i => var (2+i)) g k C s ltac:(lia)) as shape.
    rewrite <- (wk_as_sub 2 C) in shape.
    assert (maps_shape : sub_args (fun i => var (2+i)) s = map (wk 2) s).
    { unfold sub_args. apply map_ext. intro t. symmetry. apply wk_as_sub. }
    now rewrite maps_shape in shape. }
  assert (wy : derivable Sigma (j_tm F (var 1) (wk_ty 2 A))) by
    exact (variable_derivable Sigma F 1 A ctx eq_refl).
  pose proof (variable_derivable Sigma F 0 (eq_point_type true g A x) ctx eq_refl) as wp.
  change (derivable Sigma (j_tm F (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 x)) (var 1)))) in wp.
  rewrite RenamingSyntax.wk_ty_plus, wk_add in wp.
  assert (weakened_width : length (map (wk 2) s) = 1+2*k) by now rewrite length_map.
  pose proof (terminal_moved_identity_typed Sigma F g k (wk 2 C) (map (wk 2) s) (wk 2 x) (var 1) (var 0)
    checked gap positive weakened_width) as moved.
  cbv zeta in moved. rewrite weak_shape in moved.
  specialize (moved wx wy wp).
  pose proof (paired_terminal_lift_typed Sigma F g k (wk 2 C) (map (wk 2) s) (wk 2 x) (var 1)
    (terminal_moved_identity g k (wk 2 C) (map (wk 2) s) (wk 2 x) (var 1) (var 0))
    checked gap wC wm) as wr.
  cbv zeta in wr. rewrite weak_shape in wr.
  specialize (wr wx wy moved).
  assert (apex : absolute_parallel_apex g (S (S k)) (wk 2 C) =
    wk 2 (absolute_parallel_apex g (S (S k)) C)).
  { unfold absolute_parallel_apex. rewrite (wk_as_sub 2 (gen (parallel_sg g (S (S k)) C) 0)).
    change (gen (parallel_sg g (S (S k)) (wk 2 C)) 0 =
      gen (sub_sg (fun i => var (2+i)) (parallel_sg g (S (S k)) C)) 0).
    now rewrite absolute_parallel_substitution, <- wk_as_sub. }
  unfold terminal_lift_path_type in wr.
  rewrite apex in wr.
  assert (last_shift : last (map (wk 2) s) (var 0) = wk 2 (last s (var 0))).
  { assert (nonempty : s <> []) by (intro nil; rewrite nil in width; discriminate).
    clear -nonempty. induction s as [|t s IH]; [contradiction|].
    destruct s; [reflexivity|]. apply IH. discriminate. }
  rewrite last_shift in wr.
  unfold terminal_normalization_motive,normalized_terminal_lift. cbv zeta.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked wr)).
  - exact wl.
  - exact wr.
Qed.

Definition terminal_replace_pair g k C s i z t u v :=
  let D := maps [last s (var 0)] (absolute_parallel_apex g (S k) C) in
  let L := terminal_pair_lift true g k C s i i in
  let M := terminal_pair_lift true g k C s z i in
  let R := terminal_pair_lift true g k C s z t in
  equality_path_rebase true 1 D L M R
    (terminal_pair_congruence true g k C s i i z u)
    (terminal_pair_congruence false g k C s i z t v).

Theorem terminal_replace_pair_typed Sigma Gamma g k C s i z t u v :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma i A) -> derivable Sigma (j_tm Gamma z A) -> derivable Sigma (j_tm Gamma t A) ->
  derivable Sigma (j_tm Gamma u (cell Eq g A i z)) -> derivable Sigma (j_tm Gamma v (cell Eq g A i t)) ->
  derivable Sigma (j_tm Gamma (terminal_replace_pair g k C s i z t u v)
    (eqT (maps [last s (var 0)] (absolute_parallel_apex g (S k) C))
      (terminal_pair_lift true g k C s i i) (terminal_pair_lift true g k C s z t))).
Proof.
  intros checked gap Ct model A it zt tt ut vt.
  pose proof (terminal_pair_congruence_typed Sigma Gamma true g k C s i i z u checked gap Ct model it it zt ut) as left.
  pose proof (terminal_pair_congruence_typed Sigma Gamma false g k C s i z t v checked gap Ct model it zt tt vt) as right.
  set (D := maps [last s (var 0)] (absolute_parallel_apex g (S k) C)).
  set (L := terminal_pair_lift true g k C s i i).
  set (M := terminal_pair_lift true g k C s z i).
  set (R := terminal_pair_lift true g k C s z t).
  pose proof (terminal_pair_lift_typed Sigma Gamma true g k C s i i checked gap Ct model it it) as lt.
  pose proof (terminal_pair_lift_typed Sigma Gamma true g k C s z i checked gap Ct model zt it) as mt.
  pose proof (terminal_pair_lift_typed Sigma Gamma true g k C s z t checked gap Ct model zt tt) as rt.
  fold D L in lt. fold D M in mt. fold D R in rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as Dt.
  assert (valid : derivable Sigma (j_side (s_gap Eq 1 D))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  assert (mshape : M = terminal_pair_lift false g k C s i z) by reflexivity.
  assert (rshape : R = terminal_pair_lift false g k C s t z) by reflexivity.
  rewrite <- mshape, <- rshape in right.
  fold D L M R in left,right.
  change (eqT D L M) with (cell Eq 1 D L M) in left.
  change (eqT D M R) with (cell Eq 1 D M R) in right.
  unfold terminal_replace_pair. fold D L M R.
  change (eqT D L R) with (cell Eq 1 D L R).
  eapply equality_path_rebase_typed; eassumption.
Qed.

Local Definition terminal_normalization_seed g k C s x :=
  let A := (absolute_parallel_first_ty g k C)[^s] in
  let D := terminal_lift_path_type g k C s in
  let i := terminal_native_identity g k C s x in
  let j := terminal_moved_identity g k C s x x (refl (inverse_hom g A) x) in
  let beta := equality_point_transport_beta true g A x (terminal_identity_family g A x) i in
  let L := terminal_normalization_base g k C s x in
  let R := paired_terminal_lift g k C s x x j in
  let r := terminal_replace_pair g (S k) C (x::x::s) j i i beta beta in
  equality_path_rebase false 1 D L L R (reflT D L) r.

Definition terminal_normalization g k C s x y p :=
  let A := (absolute_parallel_first_ty g k C)[^s] in
  con (ordinary_motive (ePt true g A x)) (terminal_normalization_motive g k C s x)
    (terminal_normalization_seed g k C s x) [p;y].

Theorem terminal_normalization_typed Sigma Gamma g k C s x y p :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma (terminal_normalization g k C s x y p)
    (eqT (terminal_lift_path_type g k C s) (terminal_normalization_base g k C s x)
      (normalized_terminal_lift g k C s x y p))).
Proof.
  intros checked gap positive Ct model A xt yt pt.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pt)) as path_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ path_type) as [_ [_ [_ gap_t]]].
  assert (eqgap : derivable Sigma (j_side (s_gap Eq g A))) by
    (eapply derive; [apply r_side|constructor]; exact gap_t).
  assert (contracted : telescope_contracts Sigma Gamma (ePt true g A x)
    [eq_point_type true g A x;A] (eq_point_data g A x)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma x A;j_side (s_gap Eq g A)]
        [eq_point_type true g A x;A] (eq_point_data g A x) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  pose proof (terminal_normalization_motive_formed Sigma Gamma g k C s x checked gap positive Ct model xt frame) as motive.
  unfold terminal_normalization. fold A.
  rewrite <- terminal_normalization_instance by lia.
  eapply equality_point_elimination_typed; try eassumption.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - unfold eq_point_data. rewrite terminal_normalization_instance by lia.
    set (e := refl (inverse_hom g A) x).
    assert (et : derivable Sigma (j_tm Gamma e (cell Eq g A x x))).
    { unfold e. apply (refl_at_typed Sigma Gamma g A x x).
      now apply reflexivity_cell_formation. }
    set (i := terminal_native_identity g k C s x).
    set (j := terminal_moved_identity g k C s x x e).
    pose proof (terminal_native_identity_typed Sigma Gamma g k C s x checked gap positive ltac:(lia) xt) as it.
    pose proof (terminal_moved_identity_typed Sigma Gamma g k C s x x e checked gap positive ltac:(lia) xt xt et) as jt.
    fold i j in it,jt.
    pose proof (terminal_moved_identity_beta_typed Sigma Gamma g k C s x checked gap positive ltac:(lia) xt) as beta.
    cbv zeta in beta. fold A i e j in beta.
    assert (extended : derivable Sigma (j_args Gamma (x::x::s) (sg_ctx (entries (parallel_sg g (S k) C)))))
      by now apply AbsolutePositiveDelta.pair_arguments.
    pose proof (terminal_replace_pair_typed Sigma Gamma g (S k) C (x::x::s) j i i
      (equality_point_transport_beta true g A x (terminal_identity_family g A x) i)
      (equality_point_transport_beta true g A x (terminal_identity_family g A x) i)
      checked gap Ct extended) as pair.
    cbv zeta in pair. rewrite terminal_pair_type in pair by lia.
    specialize (pair jt it it beta beta).
    set (D := terminal_lift_path_type g k C s).
    set (L := terminal_normalization_base g k C s x).
    set (R := paired_terminal_lift g k C s x x j).
    assert (path_t :
      derivable Sigma (j_tm Gamma (terminal_replace_pair g (S k) C (x::x::s) j i i
        (equality_point_transport_beta true g A x (terminal_identity_family g A x) i)
        (equality_point_transport_beta true g A x (terminal_identity_family g A x) i))
        (cell Eq 1 D R L))).
    { unfold D,L,R,terminal_lift_path_type,terminal_normalization_base,paired_terminal_lift.
      destruct s; [discriminate|exact pair]. }
    pose proof (paired_terminal_lift_typed Sigma Gamma g k C s x x i checked gap Ct model xt xt it) as lt.
    pose proof (paired_terminal_lift_typed Sigma Gamma g k C s x x j checked gap Ct model xt xt jt) as rt.
    fold L D in lt. fold R D in rt.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as Dt.
    assert (valid : derivable Sigma (j_side (s_gap Eq 1 D))).
    { eapply derive; [apply r_side|constructor]. cbn. lia. }
    assert (refl_l : derivable Sigma (j_tm Gamma (reflT D L) (cell Eq 1 D L L))).
    { apply (refl_at_typed Sigma Gamma 1 D L L).
      exact (equality_type_formation_at_last_gap _ _ _ _ _ Dt lt lt). }
    unfold terminal_normalization_seed. fold D A i e j L R.
    change (normalized_terminal_lift g k C s x x e) with R.
    change (eqT D L R) with (cell Eq 1 D L R).
    eapply equality_path_rebase_typed; eassumption.
Qed.

Definition terminal_model_comparison g k C s x y z t p u v :=
  let I := terminal_moved_identity g k C s x y p in
  let D := terminal_lift_path_type g k C s in
  let L := terminal_normalization_base g k C s x in
  let M := normalized_terminal_lift g k C s x y p in
  let R := terminal_pair_lift true g (S k) C (y::x::s) z t in
  equality_path_rebase true 1 D L M R (terminal_normalization g k C s x y p)
    (terminal_replace_pair g (S k) C (y::x::s) I z t u v).

Theorem terminal_model_comparison_typed Sigma Gamma g k C s x y z t p u v :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  let B := cell To g A x y in
  let I := terminal_moved_identity g k C s x y p in
  derivable Sigma (j_tm Gamma z B) -> derivable Sigma (j_tm Gamma t B) ->
  derivable Sigma (j_tm Gamma u (cell Eq g B I z)) -> derivable Sigma (j_tm Gamma v (cell Eq g B I t)) ->
  derivable Sigma (j_tm Gamma (terminal_model_comparison g k C s x y z t p u v)
    (eqT (terminal_lift_path_type g k C s) (terminal_normalization_base g k C s x)
      (terminal_pair_lift true g (S k) C (y::x::s) z t))).
Proof.
  intros checked gap positive Ct model A xt yt pt B I zt tt ut vt.
  pose proof (arguments_length _ _ _ _ model) as width.
  rewrite sg_ctx_length in width. change (length s = sg_size (parallel_sg g k C)) in width.
  rewrite AbsoluteParallelTyping.parallel_size in width.
  pose proof (terminal_native_identity_typed Sigma Gamma g k C s x checked gap positive ltac:(lia) xt) as ident.
  pose proof (terminal_moved_identity_typed Sigma Gamma g k C s x y p checked gap positive ltac:(lia) xt yt pt) as It.
  assert (extended : derivable Sigma (j_args Gamma (y::x::s) (sg_ctx (entries (parallel_sg g (S k) C)))))
    by now apply AbsolutePositiveDelta.pair_arguments.
  pose proof (terminal_normalization_typed Sigma Gamma g k C s x y p checked gap positive Ct model xt yt pt) as left.
  pose proof (terminal_replace_pair_typed Sigma Gamma g (S k) C (y::x::s) I z t u v
    checked gap Ct extended) as right.
  pose proof (terminal_pair_lift_typed Sigma Gamma true g (S k) C (y::x::s) z t
    checked gap Ct extended) as rt.
  rewrite terminal_pair_type in right,rt by lia.
  specialize (right It zt tt ut vt). specialize (rt zt tt).
  set (D := terminal_lift_path_type g k C s).
  set (L := terminal_normalization_base g k C s x).
  set (M := normalized_terminal_lift g k C s x y p).
  set (R := terminal_pair_lift true g (S k) C (y::x::s) z t).
  pose proof (paired_terminal_lift_typed Sigma Gamma g k C s x x _ checked gap Ct model xt xt ident) as lt.
  pose proof (paired_terminal_lift_typed Sigma Gamma g k C s x y I checked gap Ct model xt yt It) as mt.
  fold L M D in lt,mt,left.
  assert (source : last (y::x::s) (var 0) = last s (var 0)) by (destruct s; [discriminate|reflexivity]).
  rewrite source in right,rt. fold D R in right,rt.
  change (terminal_pair_lift true g (S k) C (y::x::s) I I) with M in right.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as Dt.
  assert (valid : derivable Sigma (j_side (s_gap Eq 1 D))).
  { eapply derive; [apply r_side|constructor]. cbn. lia. }
  change (eqT D L M) with (cell Eq 1 D L M) in left.
  change (eqT D M R) with (cell Eq 1 D M R) in right.
  unfold terminal_model_comparison. fold D L M R I.
  change (eqT D L R) with (cell Eq 1 D L R).
  eapply equality_path_rebase_typed; eassumption.
Qed.
