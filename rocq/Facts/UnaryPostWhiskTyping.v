(* Typing of native unary postcomposition for arbitrary equality depth. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowEndpointFormation ConeSubstitution NamedScope ContractionReflexivityTyping
  GenericTemplateInstantiation PostcompositionSubstitution ReflexivityEquality ReflexivityTemplate ResultTypeFormation
  SimultaneousWhiskDisk SimultaneousWhiskTyping SubstitutionJudgment UnaryPostWhiskCoherence UnaryPostWhiskResult UnaryPostWhiskResultTyping
  UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostTower MixedUnaryPostCoherence MixedUnaryPostContext WhiskScope.
Import ListNotations.

Local Lemma unary_post_result_instance W X B g fs p t :
  fs <> [] ->
  let H := Hom (Some ([W],X)) g fs in
  (unary_post_generic_type H)[^ unary_post_generic_arguments W X B p H] = ty_of H ->
  (unary_post_generic_result H)[^ t :: unary_post_generic_arguments W X B p H] =
    ty_of (hom_of (postc (Cel H t) B p)).
Proof.
  intros nonempty H input.
  set (a := [W;X;B;p] ++ face_args H).
  set (f := template_level_instance (a ++ [t])).
  set (G := unary_post_generic_hom H).
  assert (face_width : length (face_args H) = 2 * length fs).
  { unfold H, face_args. cbn [faces]. clear -fs.
    induction fs as [|[[k lhs] rhs] fs IH]; cbn [flat_map app length] in *; lia. }
  assert (width : length a = length (unary_post_generic_levels H)).
  { unfold a. rewrite length_app, face_width. unfold H.
    rewrite unary_post_generic_levels_length. reflexivity. }
  assert (argument_order : t :: unary_post_generic_arguments W X B p H = rev (a ++ [t])).
  { now rewrite rev_app_distr. }
  assert (renamed_hom : sub_hom f G = H).
  { assert (same : ty_of (sub_hom f G) = ty_of H).
    { unfold f. rewrite ty_of_substitution, <- template_lower_instance, length_app, width.
      cbn [length]. rewrite reflexivity_lower_ambient
        by (unfold G, H; apply unary_post_generic_type_scope).
      rewrite rev_app_distr.
      change ((wk_ty (length [t]) (unary_post_generic_type H))[^ [t] ++ rev a] = ty_of H).
      now rewrite reflexivity_substitute_outer. }
    pose proof (template_view_hom (sub_hom f G)) as target.
    change (gap_of (sub_hom f G)) with (gap_of H) in target.
    now rewrite same, template_view_hom in target. }
  assert (output : f 2 = B) by (unfold f, a; apply template_level_argument; reflexivity).
  assert (arrow : f 3 = p) by (unfold f, a; apply template_level_argument; reflexivity).
  assert (G_positive : faces G <> []).
  { intro no_faces. pose proof (numbered_dimension H 4) as same.
    change (dim G = length fs) in same.
    unfold dim at 1 in same. rewrite no_faces in same.
    destruct fs; [contradiction|discriminate]. }
  unfold unary_post_generic_result. rewrite argument_order, unary_post_generic_length.
  replace (S (length (unary_post_generic_levels H))) with (length (a ++ [t]))
    by (rewrite length_app, width; cbn [length]; lia).
  rewrite template_lower_instance. fold f.
  change (sub_ty f (ty_of (unary_post_result_hom (var 2) (var 3) G)) =
    ty_of (hom_of (postc (Cel H t) B p))).
  rewrite <- ty_of_substitution, unary_post_result_hom_substitution by (assumption || discriminate).
  change (ty_of (unary_post_result_hom (f 2) (f 3) (sub_hom f G)) =
    ty_of (hom_of (postc (Cel H t) B p))).
  rewrite renamed_hom, output, arrow.
  symmetry. now rewrite unary_post_whisk_hom by exact nonempty.
Qed.

Theorem unary_postcomposition_typed_with Sigma Gamma W X B g fs p t :
  definitions_ok Sigma ->
  unary_post_tower fs ->
  (forall F, g <= 1 -> unary_post_tower F ->
    derivable Sigma (j_ctx (unary_post_generic_context (Hom (Some ([W],X)) g F)))) ->
  (forall F, g <= 1 -> unary_post_tower F -> F <> [] ->
    coherent (unary_post_generic_context (Hom (Some ([W],X)) g F))
      (unary_post_generic_result (Hom (Some ([W],X)) g F))) ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let c := postc (Cel H t) B p in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked all context_form context_coherent nonempty W_type X_type B_type p_type H typed c.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  assert (view_H : view (ty_of H) = H).
  { apply positive_view_ty_of. unfold H, dim. cbn [faces]. destruct fs; [contradiction|cbn [length]; lia]. }
  pose proof (SimultaneousWhiskTyping.formed_view_gap _ _ _ formed) as gap.
  rewrite view_H in gap.
  change (g <= 1) in gap.
  destruct (unary_post_generic_arguments_typed Sigma Gamma W X B g fs p
    W_type X_type B_type p_type formed) as [args input].
  assert (instance : (unary_post_generic_result H)[^ t :: unary_post_generic_arguments W X B p H] =
    ty_of (hom_of c)) by exact (unary_post_result_instance W X B g fs p t nonempty input).
  rewrite <- instance.
  unfold c at 1. rewrite unary_post_whisk_term by exact nonempty.
  change (derivable Sigma (j_tm Gamma
    (gencoh (unary_post_generic_levels H ++ [ty_of (unary_post_generic_hom H)])
      (unary_post_generic_domain H) (([W;X;B;p] ++ face_args H) ++ [t]))
    ((unary_post_generic_result H)[^ t :: unary_post_generic_arguments W X B p H]))).
  unfold gencoh. rewrite rev_app_distr. cbn [rev app].
  replace (length (unary_post_generic_levels H ++ [ty_of (unary_post_generic_hom H)]))
    with (length (unary_post_generic_context H)) by (unfold unary_post_generic_context; now rewrite tel_ctx_length).
  fold (unary_post_generic_context H) (unary_post_generic_result H).
  apply reflexivity_apply_coherence.
  - exact (unary_post_generic_result_typed_with Sigma W X g fs checked gap all
      (fun F => context_form F gap) (fun F => context_coherent F gap) nonempty).
  - exact (context_coherent fs gap all nonempty).
  - apply substitution_iff. split.
    + exact (context_form fs gap all).
    + unfold unary_post_generic_context. rewrite tel_ctx_app. cbn [tel_ctx_from].
      apply arguments_ext_iff. split; [exact args|].
      change (derivable Sigma (j_tm Gamma t ((unary_post_generic_type H)[^ unary_post_generic_arguments W X B p H]))).
      fold H in input. now rewrite input.
Qed.

Theorem unary_equality_postcomposition_typed Sigma Gamma W X B g fs p t :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in
  derivable Sigma (j_tm Gamma t (ty_of H)) ->
  let c := postc (Cel H t) B p in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked all.
  apply (unary_postcomposition_typed_with Sigma Gamma W X B g fs p t checked (unary_post_equality_tower fs all)).
  - intros F gap kinds. now apply unary_post_context_typed_with.
  - intros F gap kinds positive. now apply unary_post_coherent_with.
Qed.

Theorem unary_post_typed_cell Sigma Gamma W X B A p e :
  definitions_ok Sigma ->
  base_of (view A) = Some ([W],X) ->
  faces (view A) <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma e A) ->
  let c := postc (Cel (view A) e) B p in
  derivable Sigma (j_tm Gamma (term c) (ty_of (hom_of c))).
Proof.
  intros checked based positive Wt Xt Bt pt typed c.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked typed)) as formed.
  pose proof (SimultaneousWhiskTyping.formed_type_view _ _ _ formed) as ty.
  destruct (view A) as [base g fs] eqn:shape. cbn [base_of faces] in based,positive. subst base.
  rewrite <- ty in formed,typed.
  assert (all : unary_post_tower fs).
  { exact (SimultaneousWhiskTyping.formed_multimap_faces Sigma Gamma [W] X g fs formed). }
  apply (unary_postcomposition_typed_with Sigma Gamma W X B g fs p e checked all);
    try assumption.
  - intros F gap kinds. now apply unary_post_context_typed_with.
  - intros F gap kinds nonempty. now apply unary_post_coherent_with.
Qed.
