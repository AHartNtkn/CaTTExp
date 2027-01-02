(* The repeated terminal identity transported along the lower comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelTyping AbsolutePositiveDelta
  ConeSubstitution DependentCellPairContext ContractionReflexivityTyping DirectedIdentityTyping EqualityCongruenceTyping EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation ReflexivityEquality RenamingInduction RenamingSound ResidualFormation
  ResultTypeFormation RuleWidths SimultaneousWhiskDiskTyping SimultaneousWhiskTyping SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Definition terminal_identity_family g A x :=
  cell To g (wk_ty 1 A) (wk 1 x) (var 0).

Definition terminal_native_identity g k C s x :=
  term (idc (Cel (view ((absolute_parallel_first_ty g k C)[^s])) x)).

Definition terminal_moved_identity g k C s x y p :=
  let A := (absolute_parallel_first_ty g k C)[^s] in
  equality_point_transport true g A x y p (terminal_identity_family g A x)
    (terminal_native_identity g k C s x).

Local Lemma terminal_identity_family_instance g A x y :
  (terminal_identity_family g A x)[^ [y]] = cell To g A x y.
Proof.
  unfold terminal_identity_family.
  change (cell To g ((wk_ty 1 A)[^[y]]) ((wk 1 x)[![y]]) y = cell To g A x y).
  now rewrite EqualityCongruenceTyping.cancel_type_weakening,SourceSubstitution.subst_args_cancel_wk.
Qed.

Lemma terminal_pair_type g k C s x y :
  length s = 1+2*k ->
  (absolute_parallel_first_ty g (S k) C)[^y::x::s] =
    cell To g ((absolute_parallel_first_ty g k C)[^s]) x y.
Proof.
  intros width.
  rewrite !AbsolutePositiveDelta.parallel_first_instance by (cbn [length]; lia).
  replace (2*S k) with (S (S (2*k))) by lia.
  cbn [level_ty].
  assert (left : S (S (2*k))-1-2*k = 1) by lia.
  assert (right : S (S (2*k))-2-2*k = 0) by lia.
  rewrite left,right. cbn [fst snd].
  change (cell To g
    (level_ty g k (at_ s (2*k)) C
      (fun j => (at_ (y::x::s) (S (S (2*k))-1-2*j),
                 at_ (y::x::s) (S (S (2*k))-2-2*j)))) x y =
    cell To g
    (level_ty g k (at_ s (2*k)) C
      (fun j => (at_ s (2*k-1-2*j),at_ s (2*k-2-2*j)))) x y).
  f_equal. apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
  intros j inside.
  replace (S (S (2*k))-1-2*j) with (S (S (2*k-1-2*j))) by lia.
  replace (S (S (2*k))-2-2*j) with (S (S (2*k-2-2*j))) by lia.
  reflexivity.
Qed.

Local Lemma terminal_identity_family_formed Sigma Gamma g k C s x :
  definitions_ok Sigma -> g <= 1 -> length s = 1+2*k ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_ty (A::Gamma) (terminal_identity_family g A x)).
Proof.
  intros checked gap width A xt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  assert (ctx : derivable Sigma (j_ctx (A::Gamma))) by now apply reflexivity_context_extend.
  unfold terminal_identity_family. apply reflexivity_cell_formation.
  - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [A] A checked ctx At).
  - exact (weaken_typed_term_aligned Sigma Gamma [A] x A checked ctx xt).
  - exact (variable_derivable Sigma _ 0 A ctx eq_refl).
  - unfold wk_ty. apply rename_gap.
    unfold A. rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
    split.
    + intros _. generalize (at_ s (2*k)) C
        (fun j => (at_ s (2*k-1-2*j),at_ s (2*k-2-2*j))).
      clear -g. induction k; intros; cbn [level_ty directed]; auto.
    + destruct k; [exact gap|reflexivity].
Qed.

Lemma terminal_native_identity_typed Sigma Gamma g k C s x :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> length s = 1+2*k ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma (terminal_native_identity g k C s x) (cell To g A x x)).
Proof.
  intros checked gap positive width A xt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  set (W := at_ s (2*k)).
  set (ep := fun i => (at_ s (2*k-1-2*i),at_ s (2*k-2-2*i))).
  set (fs := map (fun i => (To,fst (ep i),snd (ep i))) (seq 0 k)).
  assert (shape : A = ty_of (Hom (Some ([W],C)) g fs)).
  { unfold A. rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
    apply AbsolutePositiveDelta.directed_level_hom. }
  assert (directed : all_to (ty_of (Hom (Some ([W],C)) g fs))).
  { rewrite <- shape. unfold A. rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
    apply AbsolutePositiveDelta.directed_level_all_to. }
  unfold terminal_native_identity. fold A.
  rewrite shape in At,xt |- *.
  rewrite ReflexivityEquality.positive_view_ty_of by
    (unfold dim,fs; cbn [faces]; rewrite length_map,length_seq; lia).
  exact (unary_directed_identity_typed Sigma Gamma W C g fs x directed gap At xt).
Qed.

Theorem terminal_moved_identity_typed Sigma Gamma g k C s x y p :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> length s = 1+2*k ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_tm Gamma (terminal_moved_identity g k C s x y p)
    (cell To g A x y)).
Proof.
  intros checked gap positive width A xt yt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pt)) as path_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ path_type) as [_ [_ [_ gap_t]]].
  unfold terminal_moved_identity. fold A.
  rewrite <- terminal_identity_family_instance.
  eapply (equality_point_transport_typed _ _ true); try eassumption.
  - eapply derive; [apply r_side|constructor]. exact gap_t.
  - now apply terminal_identity_family_formed.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - rewrite terminal_identity_family_instance. now apply terminal_native_identity_typed.
Qed.

Theorem terminal_moved_identity_beta_typed Sigma Gamma g k C s x :
  definitions_ok Sigma -> g <= 1 -> 0 < k -> length s = 1+2*k ->
  let A := (absolute_parallel_first_ty g k C)[^s] in
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma
    (equality_point_transport_beta true g A x (terminal_identity_family g A x)
      (terminal_native_identity g k C s x))
    (cell Eq g (cell To g A x x)
      (terminal_moved_identity g k C s x x (refl (inverse_hom g A) x))
      (terminal_native_identity g k C s x))).
Proof.
  intros checked gap positive width A xt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  assert (eqgap : derivable Sigma (j_side (s_gap Eq g A))).
  { eapply derive; [apply r_side|constructor].
    unfold A. rewrite AbsolutePositiveDelta.parallel_first_instance by exact width.
    destruct k; [lia|]. simpl. intuition discriminate. }
  pose proof (terminal_identity_family_formed Sigma Gamma g k C s x checked gap width xt) as family.
  cbv zeta in family. fold A in family.
  assert (cells : derivable Sigma (j_side (s_cells (wk_ty 1 (terminal_identity_family g A x))))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (base : derivable Sigma (j_tm Gamma (terminal_native_identity g k C s x)
    ((terminal_identity_family g A x)[^[x]]))).
  { rewrite terminal_identity_family_instance. now apply terminal_native_identity_typed. }
  pose proof (equality_point_transport_beta_typed Sigma Gamma true g A x _ _ checked At xt eqgap family cells base)
    as beta.
  rewrite terminal_identity_family_instance in beta.
  pose proof (terminal_native_identity_typed Sigma Gamma g k C s x checked gap positive width xt) as native.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native)) as formed.
  fold A in formed.
  assert (shape : last_gap (view (cell To g A x x)) = view (cell To g A x x)).
  { unfold last_gap. destruct (faces (view (cell To g A x x))) eqn:faces_shape; [|reflexivity].
    cbn [view faces] in faces_shape. apply app_eq_nil in faces_shape as [_ impossible]. discriminate. }
  unfold eqT,eq_ in beta. rewrite shape, (SimultaneousWhiskTyping.formed_type_view _ _ _ formed) in beta.
  cbn [view gap_of] in beta.
  exact beta.
Qed.

Lemma terminal_type_substitution rho g k C s :
  length s = 1+2*k ->
  sub_ty rho ((absolute_parallel_first_ty g k C)[^s]) =
    (absolute_parallel_first_ty g k (sub rho C))[^sub_args rho s].
Proof.
  intro width.
  assert (mapped : length (sub_args rho s) = 1+2*k) by (unfold sub_args; now rewrite length_map).
  rewrite !AbsolutePositiveDelta.parallel_first_instance by assumption.
  rewrite AbsoluteParallelSyntax.level_type_substitution, SourceSubstitution.at_sub_args by lia.
  apply AbsoluteParallelSyntax.absolute_parallel_level_ext.
  intros i inside. cbn [fst snd]. now rewrite !SourceSubstitution.at_sub_args by lia.
Qed.

Lemma terminal_moved_identity_substitution rho g k C s x y p :
  length s = 1+2*k ->
  sub rho (terminal_moved_identity g k C s x y p) =
    terminal_moved_identity g k (sub rho C) (sub_args rho s) (sub rho x) (sub rho y) (sub rho p).
Proof.
  intro width. unfold terminal_moved_identity.
  rewrite equality_point_transport_substitution.
  assert (fam : sub_ty (up_sub 1 rho) (terminal_identity_family g ((absolute_parallel_first_ty g k C)[^s]) x) =
    terminal_identity_family g (sub_ty rho ((absolute_parallel_first_ty g k C)[^s])) (sub rho x)).
  { unfold terminal_identity_family.
    change (cell To g (sub_ty (up_sub 1 rho) (wk_ty 1 ((absolute_parallel_first_ty g k C)[^s])))
      (sub (up_sub 1 rho) (wk 1 x)) (var 0) =
      cell To g (wk_ty 1 (sub_ty rho ((absolute_parallel_first_ty g k C)[^s]))) (wk 1 (sub rho x)) (var 0)).
    now rewrite ConeSubstitution.subst_wk_ty, SourceSubstitution.sub_wk_ambient. }
  rewrite fam, terminal_type_substitution by exact width.
  assert (native : sub rho (terminal_native_identity g k C s x) =
    terminal_native_identity g k (sub rho C) (sub_args rho s) (sub rho x)).
  { unfold terminal_native_identity.
    change (term (ConeSubstitution.sub_cel rho (idc (Cel (view ((absolute_parallel_first_ty g k C)[^s])) x))) =
      term (idc (Cel (view ((absolute_parallel_first_ty g k (sub rho C))[^sub_args rho s])) (sub rho x)))).
    rewrite AbsolutePositiveDelta.absolute_idc_substitution.
    unfold ConeSubstitution.sub_cel. cbn [hom_of term].
    now rewrite <- ConeSubstitution.view_substitution, terminal_type_substitution by exact width. }
  now rewrite native.
Qed.
