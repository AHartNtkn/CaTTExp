(* Candidate original-base declaration at relative level zero. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalRetractionPasting
  EqualityTelescopeFormation LastCommaCovariance PasteSubstitution PostUnaryEqComparison
  PostcompositionSubstitution Presupposition ProductProjectionTyping PullbackFormation
  RelativePlacementTransport ResultTypeFormation RenamingSound RenamingSubstitution TypedRenaming
  RelativeZeroBaseComparison ResidualFormation SourceSubstitution.
Import ListNotations.
Local Opaque thenm wh postc glue pull_sg cone_beta.

Section Fields.
Context (X B p : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition P := pull_sg X X D d d.
Local Definition W := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition z := gen P 3.
Definition relative_zero_path_type :=
  eqq W X a b (relative_zero_first_path W X B p a b z) (relative_zero_second_path W X B p a b z).
Definition relative_zero_path_base := relative_zero_base_comparison W X B p a b z.
End Fields.

Local Definition relative_zero_prefix B := [proj (wk 1 B);carrier].
Definition relative_zero_signature B :=
  let X := var 1 in let B' := wk 2 B in let p := var 0 in
  Sg First (over (wk 1 (relative_zero_path_base X B' p)) ::
    field (relative_zero_path_type X B' p) [Some 2] :: relative_zero_prefix B).

Theorem relative_zero_signature_placed B : first_or_last (relative_zero_signature B).
Proof.
  set (prefix := relative_zero_prefix B).
  set (X := var 1). set (B' := wk 2 B). set (p := var 0).
  set (D := pull X X B' p p). set (d := diagonal X B' p).
  set (W := pull X X D d d).
  assert (X_cov : cov prefix [] None X).
  { apply cov_carrier. unfold prefix, relative_zero_prefix, X, is_place. discriminate. }
  assert (B_cov : cov prefix [] None B').
  { apply cov_fixed, fixed_over. exists B. reflexivity. }
  assert (D_cov : cov prefix [] None D).
  { unfold D. apply covariance_of_pull.
    - exact (covariance_after_prefix [carrier] prefix X X_cov).
    - exact (covariance_after_prefix [canonical_first X;carrier] prefix X X_cov).
    - exact (covariance_after_prefix [canonical_second X;canonical_first X;carrier] prefix B' B_cov). }
  assert (W_cov : cov prefix [] None W).
  { unfold W. apply covariance_of_pull.
    - exact (covariance_after_prefix [carrier] prefix X X_cov).
    - exact (covariance_after_prefix [canonical_first X;carrier] prefix X X_cov).
    - exact (covariance_after_prefix [canonical_second X;canonical_first X;carrier] prefix D D_cov). }
  apply ordinary_signature.
  apply placed_sg.
  - apply more_entries.
    + apply more_entries.
      * apply more_entries.
        -- apply more_entries; [constructor|]. apply ok_carrier. exact I.
        -- apply ok_proj; [discriminate|]. apply fixed_over. exists B. reflexivity.
      * apply ok_field.
        -- exact I.
        -- exact I.
        -- change (Forall2 (recorded prefix) [W] [Some 2]).
           constructor; [|constructor].
           split; [exact (Nat.le_refl 2)|]. exists W. apply wk_zero.
        -- change (between FirstOnly [] [] None prefix [W] X).
           apply between_first; [reflexivity|now constructor|]. exact (carrier_at_prefix [proj (wk 1 B)] []).
        -- intro impossible. exfalso. apply impossible. reflexivity.
    + apply ok_over; [discriminate|discriminate|]. eexists. reflexivity.
  - repeat constructor.
  - reflexivity.
Qed.

Local Lemma relative_zero_boundaries_typed Sigma Gamma X B p :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma (relative_zero_path_type X B p)) /\
  derivable Sigma (j_tm Gamma (relative_zero_path_base X B p)
    (eqq (W X B p) B (thenm (W X B p) X B (a X B p) p) (thenm (W X B p) X B (b X B p) p)
      (DiagonalRetractionPasting.post (W X B p) X B (a X B p) (b X B p) p
        (relative_zero_first_path (W X B p) X B p (a X B p) (b X B p) (z X B p)))
      (DiagonalRetractionPasting.post (W X B p) X B (a X B p) (b X B p) p
        (relative_zero_second_path (W X B p) X B p (a X B p) (b X B p) (z X B p))))).
Proof.
  intros checked X_type B_type p_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type z_type].
  destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type a_type b_type z_type) as [left [right base]].
  split; [|exact base].
  unfold relative_zero_path_type.
  eapply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (ResultTypeFormation.term_presupposition _ _ _ _ checked left)).
  - exact left.
  - exact right.
Qed.

Local Ltac synth_ctx := eapply derive; [apply r_ext|repeat constructor; assumption].
Local Lemma typed_projected_carrier Sigma Gamma B :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma B star) ->
  let F := [mapT (var 0) (wk 1 B);star] ++ Gamma in
  derivable Sigma (j_ctx F) /\
  derivable Sigma (j_tm F (var 1) star) /\
  derivable Sigma (j_tm F (wk 2 B) star) /\
  derivable Sigma (j_tm F (var 0) (mapT (var 1) (wk 2 B))).
Proof.
  intros checked B_type F.
  pose proof (term_context _ _ _ _ B_type) as ctx.
  assert (star_type : derivable Sigma (j_ty Gamma star)).
  { eapply derive; [apply r_star|repeat constructor; assumption]. }
  assert (carrier_ctx : derivable Sigma (j_ctx (star :: Gamma))) by synth_ctx.
  pose proof (weaken_typed_term_aligned _ _ [star] _ _ checked carrier_ctx B_type) as B_once.
  pose proof (variable_derivable Sigma (star :: Gamma) 0 star carrier_ctx eq_refl) as X_once.
  assert (p_type : derivable Sigma (j_ty (star :: Gamma) (mapT (var 0) (wk 1 B)))).
  { apply maps_formation_iff. split; [exact carrier_ctx|]. split; [exact B_once|now constructor]. }
  assert (F_type : derivable Sigma (j_ctx F)) by (unfold F; synth_ctx).
  split; [exact F_type|].
  split.
  { exact (variable_derivable Sigma F 1 star F_type eq_refl). }
  split.
  { exact (weaken_typed_term_aligned Sigma Gamma [mapT (var 0) (wk 1 B);star] _ _ checked F_type B_type). }
  pose proof (variable_derivable Sigma F 0 (mapT (var 0) (wk 1 B)) F_type eq_refl) as p.
  change (derivable Sigma (j_tm F (var 0) (mapT (var 1) (wk 1 (wk 1 B))))) in p.
  now rewrite wk_add in p.
Qed.

Local Lemma wk_post_path W X B a b p h :
  wk 1 (DiagonalRetractionPasting.post W X B a b p h) =
  DiagonalRetractionPasting.post (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 p) (wk 1 h).
Proof.
  unfold DiagonalRetractionPasting.post.
  rewrite !wk_as_sub.
  pose proof (f_equal term (postc_substitution (fun i => var (1 + i)) (Hm W X a b) h B p
    ltac:(discriminate))) as H.
  change (sub (fun i => var (1 + i)) (term (postc (Cel (Hm W X a b) h) B p)) =
    term (postc (Cel (sub_hom (fun i => var (1 + i)) (Hm W X a b)) (sub (fun i => var (1 + i)) h))
      (sub (fun i => var (1 + i)) B) (sub (fun i => var (1 + i)) p))) in H.
  now rewrite subst_hm in H.
Qed.

Local Lemma wk_thenm W X B a p :
  wk 1 (thenm W X B a p) = thenm (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 p).
Proof. rewrite !wk_as_sub. apply subst_thenm. Qed.

Local Lemma wk_eqm W X a b :
  wk_ty 1 (eqm W X a b) = eqm (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b).
Proof. unfold wk_ty. rewrite ren_ty_as_sub, subst_eqm, <- !wk_as_sub. reflexivity. Qed.

Local Lemma wk_eqq W X a b h k :
  wk_ty 1 (eqq W X a b h k) = eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k).
Proof. unfold wk_ty. rewrite ren_ty_as_sub, subst_eqq, <- !wk_as_sub. reflexivity. Qed.

Local Lemma relative_path_over_formed Sigma Gamma W X B a b p h k lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_ty Gamma (eqq W X a b h k)) ->
  let P := DiagonalRetractionPasting.post in
  derivable Sigma (j_tm Gamma lambda
    (eqq W B (thenm W X B a p) (thenm W X B b p) (P W X B a b p h) (P W X B a b p k))) ->
  let e := post_unary_eq_comparison (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)
      (var 0) (wk 1 p) in
  derivable Sigma (j_ty (eqq W X a b h k :: Gamma)
    (eqT (ty_of (hom_of e)) (term e) (wk 1 lambda))).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type eq_type P lambda_type e.
  set (E := eqq W X a b h k) in *.
  assert (frame : derivable Sigma (j_ctx (E :: Gamma))) by synth_ctx.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame b_type) as b'.
  pose proof (variable_derivable Sigma (E :: Gamma) 0 E frame eq_refl) as comparison'.
  assert (shown : derivable Sigma (j_tm (E :: Gamma) (var 0)
    (eqq (wk 1 W) (wk 1 X) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k)))).
  { unfold E in comparison'. now rewrite wk_eqq in comparison'. }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (ResultTypeFormation.term_presupposition _ _ _ _ checked shown))) as [h' k'].
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    checked W' X' B' p' a' b' h' k' shown) as projected.
  change (derivable Sigma (j_tm (E :: Gamma) (term e) (ty_of (hom_of e)))) in projected.
  apply equality_type_formation_at_last_gap; try exact projected.
  - exact (Logic.proj2 (ResultTypeFormation.term_presupposition _ _ _ _ checked projected)).
  - pose proof (weaken_typed_term_aligned _ _ [E] _ _ checked frame lambda_type) as lambda'.
    unfold e. rewrite post_unary_eq_comparison_type.
    change (derivable Sigma (j_tm (E :: Gamma) (wk 1 lambda)
      (wk_ty 1 (eqq W B (thenm W X B a p) (thenm W X B b p) (P W X B a b p h) (P W X B a b p k))))) in lambda'.
    unfold P in lambda'. now rewrite wk_eqq, !wk_thenm, !wk_post_path in lambda'.
Qed.

Theorem relative_zero_signature_formed Sigma Gamma B :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma B star) ->
  first_signature_over Sigma Gamma (entries (relative_zero_signature B)).
Proof.
  intros checked B_type.
  destruct (typed_projected_carrier Sigma Gamma B checked B_type) as [frame [X_type [B'_type p_type]]].
  set (F := [mapT (var 0) (wk 1 B);star] ++ Gamma) in *.
  set (X := var 1) in *. set (B' := wk 2 B) in *. set (p := var 0) in *.
  destruct (relative_zero_boundaries_typed _ _ _ _ _ checked X_type B'_type p_type) as [eq_type base_type].
  set (E := relative_zero_path_type X B' p) in *.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B'_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B'_type p_type) as d_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type _].
  pose proof (relative_path_over_formed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B'_type p_type a_type b_type eq_type base_type) as over_type.
  constructor.
  - exact (relative_zero_signature_placed B).
  - change (Forall (derivable Sigma) [j_ctx (sg_ctx (entries (relative_zero_signature B)) ++ Gamma)]).
    constructor; [|constructor].
    eapply derive; [apply r_ext|].
    unfold relative_zero_signature, relative_zero_prefix.
    (* The base in the projection declaration shifts from depth one to depth three. *)
    cbn [entries sg_ctx part_ty declared target_of proj_of locate locate_ entry_size Nat.ltb Nat.sub fst snd].
    change (Forall (derivable Sigma)
      [j_ty (E :: F)
        (let image := postc (Cel (view (wk_ty 1 E)) (var 0)) (wk 2 (wk 1 B)) (var 1) in
         eqT (ty_of (hom_of image)) (term image) (wk 1 (relative_zero_path_base X B' p)))]).
    replace (wk 2 (wk 1 B)) with (wk 1 B') by (unfold B'; rewrite !wk_add; reflexivity).
    constructor; [|constructor].
    unfold E at 2. change (derivable Sigma (j_ty (E :: F)
      (let image := postc (Cel (view (wk_ty 1 (relative_zero_path_type X B' p))) (var 0)) (wk 1 B') (wk 1 p) in
         eqT (ty_of (hom_of image)) (term image) (wk 1 (relative_zero_path_base X B' p))))).
    unfold relative_zero_path_type. rewrite wk_eqq.
    exact over_type.
Qed.
