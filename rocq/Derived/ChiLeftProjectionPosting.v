(* Posting the natural total coordinate of a left cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackConeCenterComputation PullbackConeComparison PullbackEndpointProjectionPasting SelfPullSupportingCoherences CylinderEvaluationPostcomposition UnaryArrowTransport ContractionReflexivityTyping FibrationCommaFormation FibrationSubstitution InverseResidualSubstitution
  JudgmentPresentations LastMapNaturalitySyntax LastRelativeEquationSyntax
  PasteSubstitution Presupposition ConeSubstitution ProductProjectionTyping RenamingSound ResultTypeFormation RuleWidths
  SourceSubstitution TypedRenaming TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiPostMapPasting ChiConeStructures ChiForwardNaturality ChiLeftInverse ChiLeftProjectionCanonicalTotal
  ChiPostMapTriple ChiRightCoordinatePostcomposition ChiSourceChange FibrationCommaTyping
  LastRelativeMapNaturality.
Import ListNotations.

Section Posting.
Context (v : sign) (s : side) (U V f E e W h z m : tm).
Local Definition L := Lsg v s V U f.
Local Definition args := [m;z;h;W].
Local Definition B := gen L 0.
Local Definition p := gen L 2.
Local Definition lift := lft L args 0.
Local Definition coord := thenm (var 3) (wk 4 U) (wk 4 E) (var 1) (wk 4 e).
Local Definition equation := reflT (mapT (var 3) (wk 4 E)) coord.
Local Definition N := natural_last_map L args (gens L) (lifts L args 4) U (var 1).
Local Definition M := natural_last_map L args (gens L) (lifts L args 4) E coord.
Local Definition square :=
  natural_last_map_equation L args U E e (var 1) coord equation (gens L) (lifts L args 4).

Definition chi_left_projection_posting :=
  ChiRightCoordinatePostcomposition.extract W B U E lift p e z N M square.
Definition chi_left_projection_posting_type :=
  eqq W E (thenm W B E lift (thenm B U E p e)) (thenm W U E z e)
    M (post_chi_coordinate W B U E lift p e z N).

Local Lemma coord_at m' z' h' W' :
  coord[! [m';z';h';W']] = thenm W' U E z' e.
Proof.
  unfold coord. rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma equation_at m' z' h' W' :
  equation[! [m';z';h';W']] = reflT (mapT W' E) (thenm W' U E z' e).
Proof.
  unfold equation, mapT. rewrite subst_reflT, InverseResidualSubstitution.subst_maps, coord_at.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Opaque thenm.
Theorem chi_left_projection_posting_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_args Γ args (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ chi_left_projection_posting chi_left_projection_posting_type).
Proof.
  intros registry Ut Vt Et ft et fields.
  destruct (read_left_cone Σ Γ v s U V f W h z m fields) as (Wt & ht & zt & mt).
  destruct (lax_comma_generators_typed Σ Γ v s V U f registry Vt Ut ft) as (Bt & _ & pt & _).
  pose proof (lax_comma_signature_formed Σ Γ v s V U f registry Vt Ut ft) as signed.
  change (signature_over Σ Γ Last (entries L)) in signed.
  set (frame := sg_ctx (entries L)).
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as ctx.
  assert (width : length frame = 4) by (unfold frame, L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (fun x A typed => weaken_typed_term_aligned Σ Γ frame x A registry ctx typed) as weak.
  rewrite width in weak.
  pose proof (weak _ _ Ut) as Uw.
  pose proof (weak _ _ Et) as Ew.
  pose proof (weak _ _ et) as ew.
  pose proof (variable_derivable Σ (frame ++ Γ) 3 star ctx eq_refl) as Ww.
  assert (var_t : derivable Σ (j_tm (frame ++ Γ) (var 1) (mapT (var 3) (wk 4 U)))).
  { pose proof (variable_derivable Σ (frame ++ Γ) 1 (mapT (var 1) (wk 2 U)) ctx
      ltac:(unfold frame, L; rewrite ChiSourceChange.left_chi_shape; reflexivity)) as result.
    unfold wk_ty in result.
    unfold mapT in result. rewrite ren_ty_as_sub, InverseResidualSubstitution.subst_maps in result.
    rewrite <- (SourceSubstitution.wk_as_sub 2 (wk 2 U)) in result.
    change (derivable Σ (j_tm (frame ++ Γ) (var 1) (mapT (var 3) (wk 2 (wk 2 U))))) in result.
    now rewrite wk_add in result. }
  pose proof (thenm_typed _ _ _ _ _ _ _ Ww Uw Ew var_t ew) as coord_t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Ww Ew coord_t) as equation_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et) as ze_t.
  set (later := ChiLeftInverse.left_fields v s U V f).
  assert (shape : Sg Last (later ++ [carrier]) = L) by apply ChiLeftInverse.left_carrier_shape.
  assert (size : sg_size L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor : sg_mor L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (last_relative_map_equation_naturality_typed later Σ Γ args U E e (var 1) coord equation registry) as naturality.
  cbv zeta in naturality. rewrite shape, size, mor in naturality.
  assert (source : derivable Σ (j_tm Γ (coord[! args]) (mapT W E))) by (unfold args; now rewrite coord_at).
  pose proof (naturality (identity_chi_left_operations v s U V f) signed fields Ut Et et zt source
    var_t coord_t equation_t) as comparison.
  assert (generators : gens L = [gen L 3;gen L 2;gen L 1;gen L 0]) by (unfold gens; now rewrite size).
  rewrite generators in comparison. unfold args in comparison.
  rewrite !coord_at, !equation_at in comparison.
  pose proof (chi_left_canonical_total_typed v s U V f W h z m Σ Γ registry Ut Vt ft fields) as canonical.
  unfold chi_left_canonical_total_type in canonical.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical)) as canon_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canon_t) as (_ & nt & _ & _).
  pose proof (chi_into_left_typed Σ Γ v s U V f W h z m registry Ut Vt ft Wt ht zt mt) as lift_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & right_route & _).
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false W E _ _ _ _ _ _ _ right_route)
    as (_ & _ & _ & _ & _ & _ & beta_e).
  unfold chi_left_projection_posting, square.
  rewrite generators.
  exact (ChiRightCoordinatePostcomposition.extract_typed Σ Γ W B U E lift p e z _ _ _
    registry Wt Bt Ut Et lift_t pt et zt nt beta_e comparison).
Qed.
End Posting.

Module Canonical.
Section Posting.
Context (v : sign) (s : side) (U V f E e W h z m : tm).
Local Definition L := Lsg v s V U f.
Local Definition args := [m;z;h;W].
Local Definition B := gen L 0.
Local Definition p := gen L 2.
Local Definition lift := lft L args 0.
Local Definition before := ChiLeftProjectionPosting.N v s U V f W h z m.
Local Definition after := ChiLeftProjectionPosting.M v s U V f E e W h z m.
Local Definition beta := left_coordinate_beta v s U V f false W h z m.
Local Definition a := thenm W B E lift (thenm B U E p e).
Local Definition b := thenm W U E (thenm W B U lift p) e.
Local Definition c := thenm W U E z e.
Local Definition source := thenm W B U lift p.
Local Definition post := PullbackEndpointProjectionPasting.post_path W U E e source z.
Local Definition assoc := ChiRightCoordinatePostcomposition.reassociate W B U E lift p e.
Local Definition image := post_chi_coordinate W B U E lift p e z.
Local Definition comparison := chi_left_canonical_total v s U V f W h z m.
Local Definition posting := chi_left_projection_posting v s U V f E e W h z m.
Local Definition change_post :=
  PullbackConeCenterComputation.post_equation W U E e source z before beta comparison.
Local Definition paste :=
  chi_map_paste_congruence W E a b c assoc assoc (post before) (post beta)
    (reflT (eqm W E a b) assoc) change_post.

Definition chi_left_projection_canonical_posting :=
  PullbackConeComparison.square_chain W E a c after (image before) (image beta) posting paste.
Definition chi_left_projection_canonical_posting_type :=
  eqq W E a c after (image beta).

Local Opaque thenm.
Theorem chi_left_projection_canonical_posting_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_args Γ args (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ chi_left_projection_canonical_posting chi_left_projection_canonical_posting_type).
Proof.
  intros registry Ut Vt Et ft et fields.
  destruct (read_left_cone Σ Γ v s U V f W h z m fields) as (Wt & ht & zt & mt).
  pose proof (chi_left_projection_posting_typed v s U V f E e W h z m Σ Γ registry Ut Vt Et ft et fields) as posted.
  unfold chi_left_projection_posting_type in posted.
  pose proof (chi_left_canonical_total_typed v s U V f W h z m Σ Γ registry Ut Vt ft fields) as compared.
  unfold chi_left_canonical_total_type in compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compared)) as compare_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compare_t) as (path & before_t & beta_t & _).
  apply typed_cell_endpoints in path as [source_t _].
  pose proof (PullbackConeCenterComputation.post_equation_typed Σ Γ W U E e source z before beta comparison
    Wt Ut Et et source_t zt before_t beta_t compared) as change_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry change_t)) as change_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ change_type) as (post_type & post_before & post_beta & _).
  apply typed_cell_endpoints in post_type as [bt ct].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted)) as posting_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posting_t) as (image_t & after_t & image_before_t & _).
  apply typed_cell_endpoints in image_t as [at_ _].
  destruct (lax_comma_generators_typed Σ Γ v s V U f registry Vt Ut ft) as (Bt & _ & pt & _).
  pose proof (chi_into_left_typed Σ Γ v s U V f W h z m registry Ut Vt ft Wt ht zt mt) as lift_t.
  pose proof (assoc3_typed Σ Γ W B U E lift p e Wt Bt Ut Et lift_t pt et) as assoc_forward.
  pose proof (reverse_map_equality_typed Σ Γ W E b a _ Wt Et bt at_ assoc_forward) as assoc_t.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E a b assoc registry assoc_t) as assoc_refl.
  pose proof (chi_map_paste_congruence_typed Σ Γ W E a b c assoc assoc (post before) (post beta)
    _ change_post Wt Et at_ bt ct assoc_t assoc_t post_before post_beta assoc_refl change_t) as paste_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry paste_t)) as paste_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ paste_type) as (_ & _ & image_beta_t & _).
  exact (PullbackConeComparison.square_chain_typed Σ Γ W E a c after (image before) (image beta) posting paste
    Wt Et at_ ct after_t image_before_t image_beta_t posted paste_t).
Qed.
End Posting.
End Canonical.
