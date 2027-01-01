(* Append the two level-zero evidence entries at an existing carrier and projection. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import FirstSignatureFieldAppend PullbackFormation ProductProjectionTyping
  RelativeTruncationSourceCovariance RelativeTruncationIterated RelativeZeroSignature SourceSubstitution
  ConeSubstitution RelativeZeroSignatureArguments RelativeZeroSignatureReverse RelativeZeroFieldTransport RelativeZeroOverTransport
  SubstitutionJudgment BasedOverFormation ProjectionSubstitution RelativePlaceLookup PlacesAmbientSyntax SignatureScope.
Import ListNotations.

Definition append_relative_zero es i B p :=
  let X := var i in
  over (wk 1 (relative_zero_path_base X B p)) ::
  field (relative_zero_path_type X B p) [Some (length es)] :: es.

Local Lemma projection_under_field es A R i B p :
  proj_of es i = Some (p, B) ->
  proj_of (field A R :: es) (S i) = Some (wk 1 p, wk 1 B).
Proof.
  intros found.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ found)
    as (before & target & earlier & -> & -> & -> & ->).
  change (field A R :: before ++ proj target :: carrier :: earlier)
    with ((field A R :: before) ++ proj target :: carrier :: earlier).
  rewrite ProjectionSubstitution.projection_at_carrier.
  cbn [total entry_size]. rewrite wk_add.
  replace (1 + total entry_size before + 1 - 1) with (1 + (total entry_size before + 1 - 1)) by lia.
  reflexivity.
Qed.

Local Lemma projection_targets_carrier es i p B :
  proj_of es i = Some (p,B) -> carrier_at es i.
Proof.
  intros projection.
  destruct (ProjectionSubstitution.projection_decomposition _ _ _ _ projection)
    as (before & target & earlier & -> & -> & _ & _).
  replace (before ++ proj target :: carrier :: earlier) with ((before ++ [proj target]) ++ carrier :: earlier)
    by now rewrite <- app_assoc.
  replace (total entry_size before + 1) with (total entry_size (before ++ [proj target]))
    by (rewrite total_entry_size_app; reflexivity).
  apply carrier_at_prefix.
Qed.

Theorem append_relative_zero_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  el_of es i = None ->
  proj_of es i = Some (p, B) ->
  let X := var i in
  let E := relative_zero_path_type X B p in
  let F := sg_ctx es ++ Gamma in
  derivable Sigma (j_tm F X star) ->
  derivable Sigma (j_tm F B star) ->
  derivable Sigma (j_tm F p (mapT X B)) ->
  first_signature_over Sigma Gamma (append_relative_zero es i B p).
Proof.
  intros checked formed placed_prefix no_el projection
    X E F X_type B_type p_type.
  pose proof (projection_under_field es E [Some (length es)] i B p projection) as shifted_projection.
  pose proof (projection_targets_carrier es i p B projection) as carrier_position.
  assert (closed_prefix : closed es) by (inversion placed_prefix; subst; assumption).
  assert (X_cov : cov es [] None X).
  { apply cov_carrier, RelativePlaceLookup.carrier_is_place. exact carrier_position. }
  assert (B_cov : cov es [] None B).
  { apply cov_fixed, fixed_over. rewrite app_nil_r.
    inversion placed_prefix; subst.
    eapply (BasedOverFormation.declared_projection_target_ambient FirstOnly None es i p B); [assumption|exact projection]. }
  pose proof (iterated_diagonal_source_covariant 2 es X B p X_cov B_cov) as W_cov.
  cbn [diagonals fst] in W_cov.
  destruct (RelativeZeroSignature.relative_zero_boundaries_typed _ _ _ _ _ checked X_type B_type p_type)
    as [eq_type base_type].
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type square_type].
  pose proof (RelativeZeroSignature.relative_path_over_formed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type eq_type base_type) as over_type.
  unfold append_relative_zero. fold X E.
  apply first_signature_append_field_over; try assumption.
  - apply ok_field; try exact closed_prefix.
    + exact I.
    + apply Forall2_cons; [|constructor]. split; [apply Nat.le_refl|].
      rewrite Nat.sub_diag. eexists. apply wk_zero.
    + apply between_first; [reflexivity| |exact carrier_position].
      rewrite app_nil_r. now constructor.
    + intro impossible. exfalso. exact (impossible no_el).
  - apply ok_over; [discriminate| |eexists; reflexivity].
    change (proj_of es i <> None). now rewrite projection.
  - change (derivable Sigma (j_ctx
      (part_ty (field E [Some (length es)] :: es) (over (wk 1 (relative_zero_path_base X B p))) 0
       :: E :: F))).
    eapply derive; [apply r_ext|constructor; [|constructor]].
    cbn [part_ty declared].
    change (derivable Sigma (j_ty (E :: F)
      (match proj_of (field E [Some (length es)] :: es) (S i) with
       | Some (q,C) => eqT (ty_of (hom_of (postc (Cel (view (wk_ty 1 E)) (var 0)) C q)))
           (term (postc (Cel (view (wk_ty 1 E)) (var 0)) C q)) (wk 1 (relative_zero_path_base X B p))
       | None => star
       end))).
    rewrite shifted_projection. unfold E, relative_zero_path_type.
    rewrite RelativeZeroSignature.wk_eqq.
    exact over_type.
Qed.

Local Definition frame := RelativeZeroSignatureArguments.frame.
Local Definition comparison_type X B p :=
  let P := frame X B p in
  relative_zero_over_type (wk 1 (gen P 0)) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 (gen P 1)) (wk 1 (gen P 2)) (wk 1 (gen P 3)) (var 0).
Local Lemma append_relative_zero_context es i B p :
  proj_of es i = Some (p,B) ->
  sg_ctx (append_relative_zero es i B p) =
    comparison_type (var i) B p :: relative_zero_path_type (var i) B p :: sg_ctx es.
Proof.
  intro projection.
  pose proof (projection_under_field es (relative_zero_path_type (var i) B p)
    [Some (length es)] i B p projection) as shifted.
  unfold append_relative_zero, comparison_type.
  cbn [sg_ctx part_ty declared entry_size map rev seq app].
  change
    ((match proj_of (field (relative_zero_path_type (var i) B p) [Some (length es)] :: es) (S i) with
      | Some (q,C) => let e := postc (Cel (view (wk_ty 1 (relative_zero_path_type (var i) B p))) (var 0)) C q in
          eqT (ty_of (hom_of e)) (term e) (wk 1 (relative_zero_path_base (var i) B p))
      | None => star
      end) :: relative_zero_path_type (var i) B p :: sg_ctx es =
    comparison_type (var i) B p :: relative_zero_path_type (var i) B p :: sg_ctx es).
  rewrite shifted.
  set (P := frame (var i) B p).
  set (E := relative_zero_field_type (gen P 0) (var i) B p (gen P 1) (gen P 2) (gen P 3)).
  change (relative_zero_path_type (var i) B p) with E.
  change ((let c := postc (Cel (view (wk_ty 1 E)) (var 0)) (wk 1 B) (wk 1 p) in
      eqT (ty_of (hom_of c)) (term c)
        (wk 1 (RelativeZeroBaseComparison.relative_zero_base_comparison (gen P 0) (var i) B p
          (gen P 1) (gen P 2) (gen P 3)))) :: E :: sg_ctx es =
      comparison_type (var i) B p :: E :: sg_ctx es).
  unfold E. now rewrite RelativeZeroSignatureArguments.over_type_shape.
Qed.
Local Lemma appended_field_instance rho X B p :
  sub_ty rho (relative_zero_path_type X B p) =
    relative_zero_path_type (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold relative_zero_path_type.
  change (sub_ty rho (relative_zero_field_type (gen (frame X B p) 0) X B p
    (gen (frame X B p) 1) (gen (frame X B p) 2) (gen (frame X B p) 3)) =
    relative_zero_path_type (sub rho X) (sub rho B) (sub rho p)).
  rewrite relative_zero_field_type_substitution, !RelativeZeroSignatureArguments.frame_substitution.
  reflexivity.
Qed.
Local Lemma appended_over_instance args X B p e :
  let X' := sub (at_ args) X in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  let P := frame X' B' p' in
  sub_ty (at_ (e :: args)) (comparison_type X B p) =
    relative_zero_over_type (gen P 0) X' B' p' (gen P 1) (gen P 2) (gen P 3) e.
Proof.
  unfold comparison_type; cbv zeta.
  rewrite relative_zero_over_type_substitution, !RelativeZeroSignatureArguments.sub_tail_weakening,
    !RelativeZeroSignatureArguments.frame_substitution.
  reflexivity.
Qed.
Theorem append_relative_zero_arguments_iff Sigma Gamma es i B p args e o :
  proj_of es i = Some (p,B) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  let P := frame X' B' p' in
  derivable Sigma (j_args Gamma (o :: e :: args) (sg_ctx (append_relative_zero es i B p))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (relative_zero_path_type X' B' p')) /\
  derivable Sigma (j_tm Gamma o
    (relative_zero_over_type (gen P 0) X' B' p' (gen P 1) (gen P 2) (gen P 3) e)).
Proof.
  intros projection X' B' p' P.
  rewrite append_relative_zero_context by exact projection.
  rewrite !arguments_ext_iff, appended_field_instance, appended_over_instance.
  tauto.
Qed.

Theorem append_relative_zero_iff_raw Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  derivable Sigma (j_tm Gamma X' star) -> derivable Sigma (j_tm Gamma B' star) ->
  derivable Sigma (j_tm Gamma p' (mapT X' B')) ->
  (exists e o, derivable Sigma (j_args Gamma (o :: e :: args) (sg_ctx (append_relative_zero es i B p)))) <->
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X' B' p') s)).
Proof.
  intros checked projection model X' B' p' X_type B_type p_type.
  rewrite relative_zero_truncation_iff_signature by assumption.
  split.
  - intros (e & o & extended).
    apply (append_relative_zero_arguments_iff _ _ _ _ _ _ _ _ _ projection) in extended.
    destruct extended as [_ [field over]].
    exists e, o. exact (relative_zero_signature_arguments _ _ _ _ _ _ _ X_type p_type field over).
  - intros (e & o & standalone).
    destruct (relative_zero_signature_fields _ _ _ _ _ _ _ standalone) as [field over].
    exists e, o.
    apply (append_relative_zero_arguments_iff _ _ _ _ _ _ _ _ _ projection).
    exact (conj model (conj field over)).
Qed.
