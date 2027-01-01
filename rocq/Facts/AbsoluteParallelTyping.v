(* Type the arbitrary-depth directed parallel telescope. *)
From Stdlib Require Import List Lia PeanoNat.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax ContractionReflexivityTyping
  NullaryProductFormation PlacesAmbientSyntax Presupposition RecordedSourceActions RenamingInduction RenamingSound RenamingSyntax SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Lemma absolute_level_gap g k W C variables :
  g <= 1 -> side_holds (s_gap To g (level_ty g k W C variables)).
Proof.
  intro valid. induction k.
  - cbn [level_ty side_holds directed length]. auto.
  - cbn [level_ty side_holds directed] in *. tauto.
Qed.

Local Lemma absolute_level_formed Sigma Gamma g k W C variables :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma C star) ->
  (forall i, i < k ->
    let T := level_ty g i W C variables in
    derivable Sigma (j_tm Gamma (fst (variables i)) T) /\
    derivable Sigma (j_tm Gamma (snd (variables i)) T)) ->
  derivable Sigma (j_ty Gamma (level_ty g k W C variables)).
Proof.
  intros gap Wt Ct bounds.
  induction k as [|k IH].
  - apply NullaryProductFormation.form_maps.
    + exact (term_context _ _ _ _ Wt).
    + exact Ct.
    + now constructor.
  - cbn [level_ty]. destruct (bounds k ltac:(lia)) as [left right].
    apply reflexivity_cell_formation; try assumption.
    + apply IH. intros i inside. apply bounds. lia.
    + now apply absolute_level_gap.
Qed.

Local Lemma weaken_absolute_parallel_level g m k C :
  k <= m ->
  wk_ty 2 (level_ty g k (var (2*m)) (wk (1+2*m) C) (absolute_parallel_variables m)) =
  level_ty g k (var (2*(S m))) (wk (1+2*(S m)) C) (absolute_parallel_variables (S m)).
Proof.
  intro within.
  unfold wk_ty. rewrite ren_ty_as_sub, AbsoluteParallelSyntax.level_type_substitution.
  rewrite <- (wk_as_sub 2 (wk (1+2*m) C)), wk_add.
  replace (2 + (1+2*m)) with (1+2*(S m)) by lia.
  cbn [sub tr_tm]. replace (2+2*m) with (2*(S m)) by lia.
  apply absolute_parallel_level_ext. intros i smaller.
  unfold absolute_parallel_variables. cbn [fst snd sub tr_tm].
  replace (2+(2*m-1-2*i)) with (2*(S m)-1-2*i) by lia.
  now replace (2+(2*m-2-2*i)) with (2*(S m)-2-2*i) by lia.
Qed.

Local Lemma shifted_parallel_binder Sigma Gamma A :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ctx (A :: Gamma)) ->
  derivable Sigma (j_ty (A :: Gamma) (wk_ty 1 A)).
Proof.
  intros checked At context.
  pose proof (derivable_renaming_aligned Sigma checked _ At Gamma (A::Gamma) []
    (Nat.add 1) eq_refl (typed_renaming_weaken Sigma Gamma [A] context)) as moved.
  change (derivable Sigma (j_ty (A::Gamma) (ren_ty (up_ren 0 (Nat.add 1)) A))) in moved.
  assert (agree : forall i, up_ren 0 (Nat.add 1) i = 1+i).
  { intro i. exact (shift_lookup 0 (Nat.add 1) i). }
  now rewrite (ren_ty_ext _ _ agree) in moved.
Qed.

Theorem absolute_parallel_telescope_typed Sigma Gamma g m C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let F := sg_ctx (entries (parallel_sg g m C)) ++ Gamma in
  derivable Sigma (j_ctx F) /\
  derivable Sigma (j_tm F (var (2*m)) star) /\
  derivable Sigma (j_tm F (wk (1+2*m) C) star) /\
  (forall k, k < m ->
    let T := level_ty g k (var (2*m)) (wk (1+2*m) C) (absolute_parallel_variables m) in
    derivable Sigma (j_tm F (fst (absolute_parallel_variables m k)) T) /\
    derivable Sigma (j_tm F (snd (absolute_parallel_variables m k)) T)).
Proof.
  intros checked gap Ct.
  induction m as [|m IH].
  - change (sg_ctx (entries (parallel_sg g 0 C)) ++ Gamma) with (star :: Gamma).
    intro F.
    assert (context : derivable Sigma (j_ctx F)).
    { eapply derive; [apply r_ext|constructor; [|constructor]].
      eapply derive; [apply r_star|constructor; [exact (term_context _ _ _ _ Ct)|constructor]]. }
    split; [exact context|]. split.
    + exact (variable_derivable Sigma F 0 star context eq_refl).
    + split.
      * exact (weaken_typed_term_aligned Sigma Gamma [star] C star checked context Ct).
      * intros k impossible. lia.
  - cbv zeta in IH. destruct IH as [context [at_apex [target bounds]]].
    set (F := sg_ctx (entries (parallel_sg g m C)) ++ Gamma) in *.
    set (A := absolute_parallel_first_ty g m C).
    set (B := absolute_parallel_second_ty g m C).
    assert (At : derivable Sigma (j_ty F A)).
    { unfold A. rewrite absolute_parallel_first_level. now apply absolute_level_formed. }
    assert (AF : derivable Sigma (j_ctx (A :: F))).
    { eapply derive; [apply r_ext|now repeat constructor]. }
    assert (Bt : derivable Sigma (j_ty (A :: F) B)).
    { unfold B. rewrite absolute_parallel_second_level. now apply shifted_parallel_binder. }
    assert (BF : derivable Sigma (j_ctx (B :: A :: F))).
    { eapply derive; [apply r_ext|now repeat constructor]. }
    cbv zeta. rewrite absolute_parallel_entries_step.
    change (sg_ctx (field B [Some 1] :: field A [Some 1] ::
      entries (parallel_sg g m C)) ++ Gamma) with (B :: A :: F).
    split; [exact BF|]. split.
    + pose proof (weaken_typed_term_aligned Sigma F [B;A] _ _ checked BF at_apex) as moved.
      cbn [length] in moved. replace (2*(S m)) with (2+(2*m)) by lia. exact moved.
    + split.
      * pose proof (weaken_typed_term_aligned Sigma F [B;A] _ _ checked BF target) as moved.
        cbn [length] in moved. rewrite wk_add in moved.
        replace (1+2*(S m)) with (2+(1+2*m)) by lia. exact moved.
      * intros k inside.
        set (T := level_ty g k (var (2*(S m))) (wk (1+2*(S m)) C) (absolute_parallel_variables (S m))).
        destruct (Nat.eq_dec k m) as [->|earlier].
        -- assert (shape : wk_ty 2 A = T).
           { unfold A,T. rewrite absolute_parallel_first_level. now apply weaken_absolute_parallel_level. }
           unfold absolute_parallel_variables. cbn [fst snd].
           replace (2*(S m)-1-2*m) with 1 by lia.
           replace (2*(S m)-2-2*m) with 0 by lia.
           split.
           ++ rewrite <- shape. exact (variable_derivable Sigma (B::A::F) 1 A BF eq_refl).
           ++ rewrite <- shape.
              assert (shift : wk_ty 1 B = wk_ty 2 A).
              { unfold B. now rewrite absolute_parallel_second_level, wk_ty_plus. }
              rewrite <- shift. exact (variable_derivable Sigma (B::A::F) 0 B BF eq_refl).
        -- assert (previous : k < m) by lia.
           destruct (bounds k previous) as [lt rt].
           pose proof (weaken_typed_term_aligned Sigma F [B;A] _ _ checked BF lt) as moved_left.
           pose proof (weaken_typed_term_aligned Sigma F [B;A] _ _ checked BF rt) as moved_right.
           cbn [length] in moved_left,moved_right.
           rewrite weaken_absolute_parallel_level in moved_left,moved_right by lia.
           unfold T. unfold absolute_parallel_variables in *.
           cbn [fst snd] in moved_left,moved_right |- *.
           change (wk 2 (var (2*m-1-2*k))) with (var (2+(2*m-1-2*k))) in moved_left.
           change (wk 2 (var (2*m-2-2*k))) with (var (2+(2*m-2-2*k))) in moved_right.
           replace (2*(S m)-1-2*k) with (2+(2*m-1-2*k)) by lia.
           replace (2*(S m)-2-2*k) with (2+(2*m-2-2*k)) by lia.
           exact (conj moved_left moved_right).
Qed.

Theorem absolute_parallel_signature_formed Sigma Gamma g m C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  last_signature_over Sigma Gamma (entries (parallel_sg g m C)).
Proof.
  intros checked gap Ct. apply signature_formation.
  - apply ordinary_signature.
    assert (base : cov [] [] None C).
    { apply cov_fixed, fixed_over. exists C. apply wk_zero. }
    pose proof (absolute_parallel_placed [] g m C base) as placed.
    rewrite absolute_parallel_template_shape in placed |- *. exact placed.
  - constructor.
    + exact (Logic.proj1 (absolute_parallel_telescope_typed Sigma Gamma g m C checked gap Ct)).
    + induction m as [|m IH]; [constructor|].
      rewrite absolute_parallel_entries_step.
      exact IH.
Qed.

Local Lemma parallel_size g m C : sg_size (parallel_sg g m C) = 1+2*m.
Proof.
  unfold sg_size.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g m C) as [later [shape [width _]]].
  rewrite shape,total_entry_size_app,width. cbn [total entry_size]. lia.
Qed.

Local Lemma nth_gens P i :
  i < sg_size P -> at_ (gens P) i = gen P (sg_size P - 1 - i).
Proof.
  intro inside. unfold gens, at_.
  rewrite (nth_indep _ _ (gen P 0)) by (now rewrite length_map,length_rev,length_seq).
  rewrite map_nth, rev_nth by (now rewrite length_seq).
  rewrite length_seq. rewrite seq_nth by lia. f_equal; lia.
Qed.

Theorem absolute_parallel_generators_typed Sigma Gamma g m C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (absolute_parallel_apex g m C) star) /\
  (forall k, k < m ->
    let T := level_ty g k (absolute_parallel_apex g m C) C
      (fun j => (absolute_parallel_left g m C j,absolute_parallel_right g m C j)) in
    derivable Sigma (j_tm Gamma (absolute_parallel_left g m C k) T) /\
    derivable Sigma (j_tm Gamma (absolute_parallel_right g m C k) T)).
Proof.
  intros checked gap Ct.
  set (P := parallel_sg g m C).
  set (args := gens P).
  assert (width : sg_size P = 1+2*m) by apply parallel_size.
  assert (arg_width : length args = 1+2*m) by
    (unfold args,gens; now rewrite length_map,length_rev,length_seq,width).
  pose proof (absolute_parallel_telescope_typed Sigma Gamma g m C checked gap Ct)
    as [_ [at_apex [_ bounds]]].
  pose proof (absolute_parallel_signature_formed Sigma Gamma g m C checked gap Ct) as formed.
  pose proof (generated_structure_typed Sigma Gamma Last (entries P) formed) as generated.
  change (derivable Sigma (j_args Gamma args (sg_ctx (entries P)))) in generated.
  fold P in at_apex,bounds.
  assert (apex_image : at_ args (2*m) = absolute_parallel_apex g m C).
  { unfold args. rewrite nth_gens by lia. rewrite width.
    replace (1+2*m-1-2*m) with 0 by lia. reflexivity. }
  assert (left_image : forall k, k < m -> at_ args (2*m-1-2*k) = absolute_parallel_left g m C k).
  { intros k inside. unfold args. rewrite nth_gens by lia. rewrite width.
    replace (1+2*m-1-(2*m-1-2*k)) with (2*k+1) by lia. reflexivity. }
  assert (right_image : forall k, k < m -> at_ args (2*m-2-2*k) = absolute_parallel_right g m C k).
  { intros k inside. unfold args. rewrite nth_gens by lia. rewrite width.
    replace (1+2*m-1-(2*m-2-2*k)) with (2*k+2) by lia. reflexivity. }
  split.
  - pose proof (substitute_relative_term _ _ _ _ _ _ checked generated at_apex) as actual.
    change (derivable Sigma (j_tm Gamma (at_ args (2*m)) star)) in actual.
    now rewrite apex_image in actual.
  - intros k inside T.
    destruct (bounds k inside) as [lt rt].
    assert (image_type :
      (level_ty g k (var (2*m)) (wk (1+2*m) C) (absolute_parallel_variables m))[^args] = T).
    { change (sub_ty (at_ args) (level_ty g k (var (2*m)) (wk (1+2*m) C)
        (absolute_parallel_variables m)) = T).
      rewrite AbsoluteParallelSyntax.level_type_substitution.
      change (sub (at_ args) (var (2*m))) with (at_ args (2*m)).
      rewrite apex_image, <- arg_width, SourceSubstitution.subst_args_cancel_wk.
      unfold T. apply absolute_parallel_level_ext. intros i smaller.
      unfold absolute_parallel_variables. cbn [fst snd sub tr_tm].
      now rewrite left_image,right_image by lia. }
    pose proof (substitute_relative_term _ _ _ _ _ _ checked generated lt) as left.
    pose proof (substitute_relative_term _ _ _ _ _ _ checked generated rt) as right.
    rewrite image_type in left,right.
    change (derivable Sigma (j_tm Gamma (at_ args (2*m-1-2*k)) T)) in left.
    change (derivable Sigma (j_tm Gamma (at_ args (2*m-2-2*k)) T)) in right.
    now rewrite left_image in left by assumption; rewrite right_image in right by assumption.
Qed.

Lemma absolute_cell_signature_formed Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  last_signature_over Sigma Gamma (entries (cell_sg g k C)).
Proof.
  intros checked gap Ct.
  pose proof (absolute_parallel_signature_formed Sigma Gamma g (S k) C checked gap Ct) as compiled.
  inversion compiled as [es placement premises]; subst es.
  rewrite absolute_parallel_entries_step in premises.
  assert (base : cov [] [] None C).
  { apply cov_fixed,fixed_over. exists C. apply wk_zero. }
  apply signature_formation.
  - apply ordinary_signature.
    pose proof (absolute_cell_placed [] g k C base) as place.
    unfold cell_sg,sig,sig_with,sub_sg in place |- *. exact place.
  - rewrite absolute_cell_entries.
    constructor.
    + pose proof (Forall_inv premises) as context.
      change (derivable Sigma (j_ctx ([absolute_parallel_second_ty g k C] ++
        (sg_ctx (field (absolute_parallel_first_ty g k C) [Some 1] ::
          entries (parallel_sg g k C)) ++ Gamma)))) in context.
      exact (context_suffix _ _ _ context).
    + exact (Forall_inv_tail premises).
Qed.

Definition absolute_cell_prefix g k C :=
  map (gen (cell_sg g k C)) (rev (seq 0 (1+2*k))).

Lemma absolute_cell_prefix_and_top Sigma Gamma g k C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let s := absolute_cell_prefix g k C in
  derivable Sigma (j_args Gamma s (sg_ctx (entries (parallel_sg g k C)))) /\
  derivable Sigma (j_tm Gamma (gen (cell_sg g k C) (S (2*k)))
    ((absolute_parallel_first_ty g k C)[^s])).
Proof.
  intros checked gap Ct s.
  pose proof (absolute_cell_signature_formed Sigma Gamma g k C checked gap Ct) as formed.
  pose proof (generated_structure_typed Sigma Gamma Last _ formed) as generated.
  assert (size : sg_size (cell_sg g k C) = S (1+2*k)).
  { unfold sg_size. rewrite absolute_cell_entries. cbn [total entry_size].
    change (S (sg_size (parallel_sg g k C)) = S (1+2*k)). now rewrite parallel_size. }
  change (derivable Sigma (j_args Gamma (gens (cell_sg g k C))
    (sg_ctx (entries (cell_sg g k C))))) in generated.
  unfold gens in generated. rewrite size,seq_S,rev_app_distr in generated.
  cbn [rev app map Nat.add] in generated.
  rewrite absolute_cell_entries in generated.
  change (derivable Sigma (j_args Gamma (gen (cell_sg g k C) (S (2*k)) :: s)
    (absolute_parallel_first_ty g k C :: sg_ctx (entries (parallel_sg g k C))))) in generated.
  now apply arguments_ext_iff in generated.
Qed.
