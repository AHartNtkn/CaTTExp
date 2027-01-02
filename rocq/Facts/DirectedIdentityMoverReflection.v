(* Reflecting a native identity-whisked equality into the original directed type. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedIdentityMover
  DirectedIdentityMoverRoundtrip DirectedMoverCoherence DirectedMoverSyntax EqualityCongruenceTyping EqualityPointElimination
  EqualityTelescopeFormation FiniteSubstitution ReflexivityTemplate SimultaneousWhiskDiskTyping RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution Substitution SubstitutionJudgment TypedRenaming TypingScope.
Import ListNotations.

Local Definition moved_output g F s B x :=
  cell Eq g (wk_ty 1 B)
    (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F))
      (var 0 :: wks 1 s)) (wk 1 x).

Local Definition moved_comparison_at g F s A B x u v p q :=
  equality_point_transport true g A u v p (moved_output g F s B x) q.

Local Lemma moved_output_instance g F s B x v :
  (moved_output g F s B x)[^ [v]] =
  cell Eq g B (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (v::s)) x.
Proof.
  unfold moved_output.
  change (cell Eq g ((wk_ty 1 B)[^ [v]])
    (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F))
      (v :: sub_args (at_ [v]) (wks 1 s))) ((wk 1 x)[! [v]]) =
    cell Eq g B (coh (mover_source F :: mover_context F) (wk_ty 1 (mover_target F)) (v::s)) x).
  now rewrite EqualityCongruenceTyping.cancel_type_weakening,
    EqualityTelescopeFormation.point_substitution_cancel_wks, SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma moved_argument_weakening A s :
  scoped_ty (length s) A ->
  A[^ wks 1 s] = wk_ty 1 (A[^ s]).
Proof.
  intro scope. unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ (fun i => wk 1 (at_ s i)))
    by (intros i; symmetry; apply wk_as_sub).
  apply sub_ty_agree with (n:=length s); [exact scope|].
  intros i bound. unfold at_,wks. rewrite length_map.
  rewrite (nth_indep _ _ (wk 1 (var (i-length s)))) by now rewrite length_map.
  now rewrite map_nth.
Qed.

Local Lemma mover_gap_derivable Sigma A g :
  side_holds (s_gap Eq g A) -> derivable Sigma (j_side (s_gap Eq g A)).
Proof. intro valid. eapply derive; [now apply r_side|constructor]. Qed.

Local Lemma directed_mover_comparison_family_formed Sigma Gamma g depth s x :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g depth in
  let A := (mover_source F)[^s] in
  let B := (mover_target F)[^s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_ty Gamma A) -> derivable Sigma (j_ty Gamma B) ->
  side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma x B) ->
  derivable Sigma (j_ty (A::Gamma) (moved_output g F s B x)).
Proof.
  intros checked gap F A B args At Bt bgap xt.
  destruct (directed_mover_formed Sigma g depth checked gap) as [source target].
  fold F in source,target.
  assert (ctx : derivable Sigma (j_ctx (A::Gamma))) by now apply reflexivity_context_extend.
  assert (moved : derivable Sigma (j_sub (A::Gamma) (wks 1 s) (mover_context F))).
  { pose proof (derivable_renaming_aligned Sigma checked _ args Gamma (A::Gamma) [] (Nat.add 1)
      eq_refl (typed_renaming_weaken Sigma Gamma [A] ctx)) as raised.
    cbn [ren_prefix length app] in raised. change (derivable Sigma
      (j_sub (A::Gamma) (map (ren (up_ren 0 (Nat.add 1))) s) (mover_context F))) in raised.
    assert (assign : map (ren (up_ren 0 (Nat.add 1))) s = wks 1 s).
    { unfold wks. apply map_ext. intro t. unfold wk. now rewrite (ren_tm_ext _ _ (shift_lookup 0 (Nat.add 1))). }
    now rewrite assign in raised. }
  pose proof (Logic.proj2 (checked_type_scope Sigma checked _ _ source)) as source_scope.
  pose proof (Logic.proj2 (checked_type_scope Sigma checked _ _ target)) as target_scope.
  pose proof (Logic.proj2 (Logic.proj1 (substitution_iff _ _ _ _) args)) as actual.
  pose proof (arguments_length _ _ _ _ actual) as width.
  rewrite <- width in source_scope,target_scope.
  pose proof (variable_derivable Sigma (A::Gamma) 0 A ctx eq_refl) as variable.
  assert (input : derivable Sigma (j_tm (A::Gamma) (var 0) ((mover_source F)[^ wks 1 s]))).
  { now rewrite moved_argument_weakening. }
  pose proof (directed_move_instance_typed Sigma (A::Gamma) F (var 0) (wks 1 s)
    checked source target (directed_mover_coherent g depth gap) moved input) as open_image.
  rewrite moved_argument_weakening in open_image by exact target_scope.
  fold B in open_image.
  assert (family : derivable Sigma (j_ty (A::Gamma) (moved_output g F s B x))).
  { unfold moved_output. apply reflexivity_cell_formation; [|exact open_image| |].
    - exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [A] B checked ctx Bt).
    - exact (weaken_typed_term_aligned Sigma Gamma [A] x B checked ctx xt).
    - unfold wk_ty. now apply rename_gap. }
  exact family.
Qed.

Theorem moved_comparison_at_typed Sigma Gamma g depth s x u v p q :
  definitions_ok Sigma -> g <= 1 ->
  let F := directed_mover g depth in
  let A := (mover_source F)[^ s] in let B := (mover_target F)[^ s] in
  derivable Sigma (j_sub Gamma s (mover_context F)) ->
  derivable Sigma (j_ty Gamma A) -> derivable Sigma (j_ty Gamma B) ->
  side_holds (s_gap Eq g A) -> side_holds (s_gap Eq g B) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma x B) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g B (DirectedIdentityMover.mover_apply g depth s u) x)) ->
  derivable Sigma (j_tm Gamma (moved_comparison_at g F s A B x u v p q)
    (cell Eq g B (DirectedIdentityMover.mover_apply g depth s v) x)).
Proof.
  intros checked gap F A B args At Bt agap bgap ut vt xt pt qt.
  pose proof (directed_mover_comparison_family_formed Sigma Gamma g depth s x
    checked gap args At Bt bgap xt) as family.
  unfold moved_comparison_at.
  unfold DirectedIdentityMover.mover_apply in qt |- *. fold F in qt |- *.
  rewrite <- moved_output_instance.
  eapply (equality_point_transport_typed _ _ true); try eassumption.
  - now apply mover_gap_derivable.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - now rewrite moved_output_instance.
Qed.

Local Definition backward_endpoint_family g B y := cell Eq g (wk_ty 1 B) (var 0) (wk 1 y).
Local Definition replace_equality_start g B z x y p q :=
  equality_point_transport true g B z x p (backward_endpoint_family g B y) q.

Local Lemma backward_endpoint_family_instance g B y z :
  (backward_endpoint_family g B y)[^ [z]] = cell Eq g B z y.
Proof.
  unfold backward_endpoint_family.
  change (cell Eq g ((wk_ty 1 B)[^ [z]]) z ((wk 1 y)[! [z]]) = cell Eq g B z y).
  now rewrite EqualityCongruenceTyping.cancel_type_weakening,SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem replace_equality_start_typed Sigma Gamma g B z x y p q :
  definitions_ok Sigma -> side_holds (s_gap Eq g B) -> derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm Gamma z B) -> derivable Sigma (j_tm Gamma x B) -> derivable Sigma (j_tm Gamma y B) ->
  derivable Sigma (j_tm Gamma p (cell Eq g B z x)) ->
  derivable Sigma (j_tm Gamma q (cell Eq g B z y)) ->
  derivable Sigma (j_tm Gamma (replace_equality_start g B z x y p q) (cell Eq g B x y)).
Proof.
  intros checked gap Bt zt xt yt pt qt.
  assert (ctx : derivable Sigma (j_ctx (B::Gamma))) by now apply reflexivity_context_extend.
  unfold replace_equality_start. rewrite <- backward_endpoint_family_instance.
  eapply (equality_point_transport_typed _ _ true); try eassumption.
  - now apply mover_gap_derivable.
  - unfold backward_endpoint_family. apply reflexivity_cell_formation.
    + exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [B] B checked ctx Bt).
    + exact (variable_derivable Sigma _ 0 B ctx eq_refl).
    + exact (weaken_typed_term_aligned Sigma Gamma [B] y B checked ctx yt).
    + unfold wk_ty. now apply rename_gap.
  - eapply derive; [apply r_side|constructor]. discriminate.
  - now rewrite backward_endpoint_family_instance.
Qed.

Local Abbreviation image := DirectedIdentityMover.unit_mover_image.
Local Abbreviation native_type := DirectedIdentityMover.unit_mover_image_type.

Definition reflect_native_identity g depth H x y path :=
  let F := directed_mover g depth in
  let args := identity_mover_arguments g depth H in
  let u := image H x in let v := image H y in
  let moved_y := identity_mover g depth H v in
  let q := moved_comparison_at g F args (native_type H) (ty_of H) x u v path
    (identity_mover_roundtrip g depth H x) in
  replace_equality_start g (ty_of H) moved_y x y q (identity_mover_roundtrip g depth H y).

Local Lemma identity_reflection_side W X g fs :
  g <= 1 -> Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let H := Hom (Some ([W],X)) g fs in
  side_holds (s_gap Eq g (ty_of H)) /\
    side_holds (s_gap Eq g (native_type H)).
Proof.
  intros gap all. destruct fs as [|[[k a] b] fs _] using rev_ind.
  - cbv zeta. change (side_holds (s_gap Eq g (maps [W] X)) /\
    side_holds (s_gap Eq g (maps [W] X))).
    cbn [side_holds length]. intuition discriminate.
  - apply Forall_app in all as [_ top].
    pose proof (Forall_inv top) as kind. cbn in kind. subst k.
    cbv zeta. set (H := Hom (Some ([W],X)) g fs).
    change (side_holds (s_gap Eq g (ty_of (with_face H To a b))) /\
    side_holds (s_gap Eq g (native_type (with_face H To a b)))).
    pose proof (DirectedIdentityMover.unit_mover_image_type_snoc W X g fs a b gap) as shape.
    cbv zeta in shape. fold H in shape.
    rewrite ReflexivityTemplate.reflexivity_type_add_face,shape.
    cbn [side_holds]. intuition discriminate.
Qed.

Theorem reflect_native_identity_typed Sigma Gamma W X g fs x y path :
  definitions_ok Sigma -> g <= 1 ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  let d := length fs in let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma x (ty_of H)) -> derivable Sigma (j_tm Gamma y (ty_of H)) ->
  derivable Sigma (j_tm Gamma path (cell Eq g (native_type H) (image H x) (image H y))) ->
  derivable Sigma (j_tm Gamma (reflect_native_identity g d H x y path) (cell Eq g (ty_of H) x y)).
Proof.
  intros checked gap kinds d H raw xt yt path_t.
  set (F := directed_mover g d).
  set (s := identity_mover_arguments g d H).
  set (u := image H x).
  set (v := image H y).
  pose proof (identity_mover_arguments_typed g d gap Sigma Gamma W X fs checked eq_refl kinds raw) as args.
  cbv zeta in args. fold H F s in args.
  destruct (identity_mover_argument_types W X g fs gap kinds) as [source target].
  cbv zeta in source,target. fold H d F s in source,target.
  destruct (identity_reflection_side W X g fs gap kinds) as [bgap agap].
  cbv zeta in agap,bgap. fold H in agap,bgap.
  pose proof (identity_mover_native_image_typed Sigma Gamma W X g fs x checked gap raw xt) as ut.
  pose proof (identity_mover_native_image_typed Sigma Gamma W X g fs y checked gap raw yt) as vt.
  pose proof (identity_mover_roundtrip_typed Sigma Gamma W X g fs x checked gap kinds raw xt) as qx.
  pose proof (identity_mover_roundtrip_typed Sigma Gamma W X g fs y checked gap kinds raw yt) as qy.
  cbv zeta in ut,vt,qx,qy. fold H d u v in ut,vt,qx,qy.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ut)) as image_formed.
  pose proof (identity_mover_apply_typed Sigma Gamma W X g fs v checked gap kinds args vt) as moved_y.
  cbv zeta in moved_y. fold H d in moved_y.
  assert (endpoint_path : derivable Sigma (j_tm Gamma
    (moved_comparison_at g F s (native_type H) (ty_of H) x u v path (identity_mover_roundtrip g d H x))
    (cell Eq g (ty_of H) (identity_mover g d H v) x))).
  { pose proof (moved_comparison_at_typed Sigma Gamma g d s x u v path
      (identity_mover_roundtrip g d H x) checked gap) as lifted.
    cbv zeta in lifted. fold F in lifted. rewrite source,target in lifted.
    exact (lifted args image_formed raw agap bgap ut vt xt path_t qx). }
  unfold reflect_native_identity. fold F s u v.
  eapply replace_equality_start_typed; eassumption.
Qed.
