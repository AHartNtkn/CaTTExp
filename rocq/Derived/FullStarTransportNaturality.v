From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyCommaTransportTemplate FibrationCommaFormation FullStarCommaPoint
  JudgmentPresentations LiftCarrierFormation MorphismTelescopeFormation OrdinaryMorphismFormation
  RecordedSignatureSyntax RuleWidths SubstitutionJudgment ConeSubstitution FibrationSubstitution
  FullStarTransportProjection PasteSubstitution Presupposition ProductProjectionTyping RenamingSound
  SignaturePartsSubstitution SignaturePlacedContextSubstitution SourceSubstitution Substitution
  TermFormation TransportCommaNaturality LastRelativeMapEquationSyntax RecordedSourceActions
  FibrationPremiseTyping FullStarCommaArguments FullStarDirectedMotionTyping FullStarDirectedSource
  FullStarRelativeCommaInstantiation LastMapNaturalitySyntax TransportSourceCommaMorphism.
From CaTTExp.Derived Require Import ChiConeStructures FibrationCommaTyping LastCarrierUnits
  LastRelativeMapNaturality ChiForwardNaturality LastMapNaturality LastRelativeEquationAction.

Section FullStarCommaFrameProofs.
(* The ordinary-morphism frame at a checked transport comma point (Def 19, §8). *)
Import ListNotations.

Theorem full_star_comma_point_arguments_typed Σ Γ v s E X p S_ u w r :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_args Γ (full_star_comma_point v s E X p S_ u w r)
    (sg_ctx (entries (comma_sg v s E X p)))).
Proof.
  intros checked E_type X_type S_type p_type u_type w_type r_type.
  destruct (full_star_comma_point_typed Σ Γ v s E X p S_ u w r
    checked E_type X_type S_type p_type u_type w_type r_type) as [lift _].
  apply term_derivation_iff in lift as (ps & row & premises).
  exact (Logic.proj2 (Logic.proj2 (Logic.proj2 (lift_rule_inputs Σ Γ
    (comma_sg v s E X p) (full_star_comma_point v s E X p S_ u w r) 0 _ ps row premises)))).
Qed.

Theorem full_star_comma_naturality_frame Σ Γ v s E X p σ τ h :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ τ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ h (mor_ctx J σ τ (one_mor Last (entries J) σ))) ->
  let T := morphism_frame J σ in let W := nth 3 σ (var 0) in
  telescope_contracts Σ Γ (eMor J σ) T (morphism_point J σ) /\
  derivable Σ (j_args Γ (h ++ τ) T) /\
  nth 3 (one_mor Last (entries J) σ) (var 0) = id_ob W /\
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm (T ++ Γ) (var 7) star) /\
  derivable Σ (j_tm (T ++ Γ) (var 3) (mapT (wk 8 W) (var 7))) /\
  (forall U F, derivable Σ (j_tm (sg_ctx (entries J) ++ Γ) F (mapT (var 3) (wk 4 U))) ->
    derivable Σ (j_tm (T ++ Γ) (wk 4 F) (mapT (var 7) (wk 8 U)))).
Proof.
  intros checked E_type X_type p_type J source target morphism T W.
  set (later := firstn 3 (entries J)).
  assert (shape : Sg Last (later ++ [carrier]) = J) by (unfold later, J; destruct v, s; reflexivity).
  assert (size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (identity : nth 3 (one_mor Last (entries J) σ) (var 0) = id_ob W).
  { pose proof (last_first_carrier_identity later σ) as id.
    assert (entries_width : total entry_size later = 3) by (unfold later, J; destruct v, s; reflexivity).
    assert (mors_width : total mor_size later = 3) by (unfold later, J; destruct v, s; reflexivity).
    rewrite entries_width, mors_width in id.
    change (nth 3 (one_mor Last (entries (Sg Last (later ++ [carrier]))) σ) (var 0) = id_ob W) in id.
    now rewrite shape in id. }
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (identity_chi_left_operations v s X E p) as operations.
  pose proof (LastRelativeMapNaturality.last_relative_map_frame_typed later Σ Γ σ checked) as generic.
  change (later ++ [carrier]) with (entries (Sg Last (later ++ [carrier]))) in generic.
  cbv zeta in generic. rewrite shape, ?size, ?mors in generic.
  destruct (generic operations signed source) as (contract & _ & source_carrier & target_carrier & carrier_map & lift).
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked operations context) as (placed & scoped & display).
  assert (J_eta : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  pose proof (morphism_frame_arguments_at_placement Σ Γ Last (entries J) σ τ h placed scoped display source target) as combine.
  rewrite J_eta in combine.
  exact (conj contract (conj (combine morphism) (conj identity
    (conj source_carrier (conj target_carrier (conj carrier_map lift)))))).
Qed.
End FullStarCommaFrameProofs.

Section FullStarRelativeCommaBodyProofs.
(* The relative map and its projection equation in the generic comma context (Def 19, §8). *)
Import ListNotations.

Theorem full_star_relative_comma_body_typed Σ Γ v s E X p a o :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in let U := gen J 0 in
  derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ o (eqm U X (thenm U E X a p) (gen J 2))) ->
  let Δ := sg_ctx (entries J) ++ Γ in
  let F := TransportCommaNaturality.total_map J E a in
  let e := TransportCommaNaturality.map_projection J E X p a o in
  derivable Σ (j_tm Δ F (mapT (var 3) (wk 4 E))) /\
  derivable Σ (j_tm Δ (var 1) (mapT (var 3) (wk 4 X))) /\
  derivable Σ (j_tm Δ e (eqm (var 3) (wk 4 X)
    (thenm (var 3) (wk 4 E) (wk 4 X) F (wk 4 p)) (var 1))).
Proof.
  intros checked E_type X_type p_type J U a_type o_type Δ F e.
  pose proof (lax_comma_signature_formed Σ Γ v s E X p checked E_type X_type p_type) as signed.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ Last (entries J)) signed) as sg_checked.
  pose proof (Forall_inv (Forall_inv_tail sg_checked)) as context.
  pose proof (identity_chi_left_operations v s X E p) as operations.
  destruct (operation_signature_scopes Σ Γ Last (entries J) checked operations context) as (placed & _ & _).
  assert (width : length (sg_ctx (entries J)) = 4).
  { rewrite sg_ctx_length. unfold J; destruct v, s; reflexivity. }
  pose proof (variables_of_weakened_telescope Σ Γ (sg_ctx (entries J)) [] context) as variables.
  cbn [app length Nat.add] in variables. rewrite width in variables.
  pose proof (placed_signature_context_action (shift_variables 4) Last AnySignature [] [] None (entries J)
    placed [] (entries J) eq_refl) as display.
  assert (direction : Sg Last (entries J) = J) by (unfold J; destruct v, s; reflexivity).
  change (sg_ctx (entries (sub_sg (fun i => var (4+i)) (Sg Last (entries J)))) =
    sub_ctx (shift_variables 4) (sg_ctx (entries J))) in display.
  rewrite <- ConeSubstitution.wk_sg_as_sub, direction in display.
  rewrite <- display in variables.
  assert (weakened : wk_sg 4 J = comma_sg v s (wk 4 E) (wk 4 X) (wk 4 p)).
  { unfold J. rewrite ConeSubstitution.wk_sg_as_sub, comma_sig_substitution. now rewrite <- !wk_as_sub. }
  rewrite weakened in variables.
  change (derivable Σ (j_args Δ [var 0;var 1;var 2;var 3]
    (sg_ctx (entries (Lsg v s (wk 4 E) (wk 4 X) (wk 4 p)))))) in variables.
  destruct (read_left_cone Σ Δ v s (wk 4 X) (wk 4 E) (wk 4 p) (var 3) (var 2) (var 1) (var 0)
    variables) as (source & first & second & arrow).
  pose proof (fun t A typed => weaken_typed_term_aligned Σ Γ (sg_ctx (entries J)) t A
    checked context typed) as weaken.
  rewrite width in weaken.
  pose proof (weaken _ _ E_type) as EE.
  pose proof (weaken _ _ X_type) as XX.
  pose proof (weaken _ _ p_type) as pp.
  pose proof (weaken _ _ a_type) as aa.
  pose proof (weaken _ _ o_type) as oo.
  change (derivable Σ (j_tm Δ (wk 4 p) (mapT (wk 4 E) (wk 4 X)))) in pp.
  change (derivable Σ (j_tm Δ (wk 4 a) (mapT (gen (wk_sg 4 J) 0) (wk 4 E)))) in aa.
  unfold wk_ty in oo. rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !wk_as_sub in oo.
  change (wk 4 U) with (gen (wk_sg 4 J) 0) in oo.
  change (wk 4 (gen J 2)) with (gen (wk_sg 4 J) 2) in oo.
  rewrite weakened in aa, oo.
  destruct (fibration_comma_lift_typed Σ Δ v s (wk 4 E) (wk 4 X) (wk 4 p)
    (var 3) (var 2) (var 1) (var 0) checked EE XX pp source first second arrow) as (lift & _ & beta).
  destruct (fibration_comma_typed Σ Δ v s (wk 4 E) (wk 4 X) (wk 4 p)
    checked EE XX pp) as (UU & _ & coordinate & _).
  unfold F, e, TransportCommaNaturality.total_map, TransportCommaNaturality.map_projection. cbv zeta.
  rewrite weakened.
  split; [exact (thenm_typed _ _ _ _ _ _ _ source UU EE lift aa)|].
  split; [exact second|].
  exact (transport_projection_cell_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    source UU EE XX lift aa pp coordinate second oo beta).
Qed.
End FullStarRelativeCommaBodyProofs.

Section FullStarRelativeCommaApplyProofs.
(* Naturality of the chosen transport lift at an ordinary comma morphism (Def 19, §8). *)
Import ListNotations.

Theorem full_star_relative_comma_naturality_typed Σ Γ v s E X p a o σ τ h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  let J := comma_sg v s E X p in let U := gen J 0 in
  derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ o (eqm U X (thenm U E X a p) (gen J 2))) ->
  derivable Σ (j_args Γ σ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ τ (sg_ctx (entries J))) ->
  derivable Σ (j_args Γ h (mor_ctx J σ τ (one_mor Last (entries J) σ))) ->
  let W := nth 3 σ (var 0) in let V := nth 3 τ (var 0) in let k := nth 3 h (var 0) in
  let F := TransportCommaNaturality.total_map J E a in
  let G := var 1 in let e := TransportCommaNaturality.map_projection J E X p a o in
  let nf := comma_transport_naturality J E a σ τ h in let ng := natural_last_map J σ τ h X G in
  derivable Σ (j_tm Γ nf (eqm W E (thenm W V E k (F[! τ])) (F[! σ]))) /\
  derivable Σ (j_tm Γ ng (eqm W X (thenm W V X k (G[! τ])) (G[! σ]))) /\
  derivable Σ (j_tm Γ (comma_transport_projection_naturality J E X p a o σ τ h)
    (relative_map_equation_naturality_type W V E X k p (F[! σ]) (F[! τ]) (G[! σ]) (G[! τ])
      (e[! σ]) (e[! τ]) nf ng)).
Proof.
  intros checked E_type X_type p_type J U a_type o_type source target morphism W V k F G e nf ng.
  set (D := sg_ctx (entries J)).
  assert (size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (width_D : length D = 4) by (unfold D; now rewrite sg_ctx_length).
  assert (widthσ : length σ = 4) by (rewrite (arguments_length _ _ _ _ source); exact width_D).
  assert (widthτ : length τ = 4) by (rewrite (arguments_length _ _ _ _ target); exact width_D).
  assert (widthh : length h = 4) by (rewrite (arguments_length _ _ _ _ morphism), mor_ctx_length, mors; reflexivity).
  destruct (full_star_comma_naturality_frame Σ Γ v s E X p σ τ h checked E_type X_type p_type
    source target morphism) as (contract & actual & identity & source_W & frame_V & frame_k & frame_map).
  destruct (full_star_relative_comma_body_typed Σ Γ v s E X p a o checked E_type X_type p_type a_type o_type)
    as (F_type & G_type & e_type).
  assert (W_at : (var 3)[! σ] = W).
  { unfold W. change (nth 3 σ (var (3 - length σ)) = nth 3 σ (var 0)). now rewrite widthσ. }
  assert (cancel : forall t, (wk 4 t)[! σ] = t).
  { intro t. rewrite <- widthσ at 1. apply SourceSubstitution.subst_args_cancel_wk. }
  pose proof (substitute_relative_term Σ Γ D σ F _ checked source F_type) as F_σ.
  pose proof (substitute_relative_term Σ Γ D σ G _ checked source G_type) as G_σ.
  pose proof (substitute_relative_term Σ Γ D σ e _ checked source e_type) as e_σ.
  change (derivable Σ (j_tm Γ (F[! σ]) (mapT ((var 3)[! σ]) ((wk 4 E)[! σ])))) in F_σ.
  change (derivable Σ (j_tm Γ (G[! σ]) (mapT ((var 3)[! σ]) ((wk 4 X)[! σ])))) in G_σ.
  rewrite subst_eqm, subst_thenm, !W_at, !cancel in e_σ.
  rewrite W_at, cancel in F_σ, G_σ.
  set (H := mor_ctx (wk_sg 4 J) (wks 4 σ) (vs 0 4) (wks 4 (one_mor Last (entries J) σ))).
  assert (width_H : length H = 4) by (unfold H; now rewrite mor_ctx_length, RuleWidths.wk_signature_mor_length, mors).
  assert (frame : derivable Σ (j_ctx (H ++ (D ++ Γ)))).
  { rewrite app_assoc. pose proof (term_context _ _ _ _ frame_V) as formed.
    unfold morphism_frame in formed. rewrite ?size, ?mors in formed.
    exact formed. }
  pose proof (weaken_typed_term_aligned Σ (D ++ Γ) H _ _ checked frame e_type) as e_frame.
  rewrite width_H, app_assoc in e_frame.
  unfold wk_ty in e_frame.
  rewrite ren_ty_as_sub, subst_eqm, subst_thenm, <- !wk_as_sub, !wk_add in e_frame.
  assert (n_pos : 0 < 4) by repeat constructor.
  pose proof (natural_last_map_typed Σ Γ J σ τ h E F checked) as nf_type.
  pose proof (natural_last_map_typed Σ Γ J σ τ h X G checked) as ng_type.
  pose proof (natural_last_map_equation_typed J σ E X p F G e Σ Γ τ h checked) as equation.
  unfold LastRelativeEquationAction.n, LastRelativeEquationAction.m, LastRelativeEquationAction.width,
    LastRelativeEquationAction.W, LastMapNaturalitySyntax.first_structure, LastMapNaturalitySyntax.first_morphism,
    LastMapNaturalitySyntax.natural_width in nf_type, ng_type, equation.
  rewrite ?size, ?mors in nf_type, ng_type, equation.
  cbv zeta in nf_type, ng_type, equation.
  pose proof (frame_map E F F_type) as F_frame.
  pose proof (frame_map X G G_type) as G_frame.
  split.
  - exact (nf_type n_pos n_pos contract widthσ widthτ widthh identity actual source_W E_type F_σ frame_V frame_k F_frame).
  - split.
    + exact (ng_type n_pos n_pos contract widthσ widthτ widthh identity actual source_W X_type G_σ frame_V frame_k G_frame).
    + exact (equation n_pos n_pos contract widthσ widthτ widthh identity actual source_W E_type X_type p_type
        F_σ G_σ e_σ frame_V frame_k F_frame G_frame e_frame).
Qed.
End FullStarRelativeCommaApplyProofs.

Section FullStarTransportNaturalityProofs.
(* The chosen transport values respect the checked source comma morphism (Def 19, §8). *)
Import ListNotations.

Local Lemma relative_transport_projection v s G S_ X u w r :
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let J := comma_sg v s E X p in let σ := full_star_comma_point v s E X p S_ u w r in
  (TransportCommaNaturality.total_map J E (part_of G 2))[! σ] = fst_ (comma_pair F S_ X To u w r) /\
  (TransportCommaNaturality.map_projection J E X p (part_of G 2) (part_of G 3))[! σ] =
    snd_ (comma_pair F S_ X To u w r).
Proof.
  intros F E p J σ.
  unfold J, σ, full_star_comma_point. cbv zeta.
  destruct (relative_comma_at_point v s E X p (part_of G 2) (part_of G 3)
    (gen (pull_sg E S_ X p u) 0) (gen (pull_sg E S_ X p u) 1)
    (thenm (gen (pull_sg E S_ X p u) 0) S_ X (gen (pull_sg E S_ X p u) 2) w)
    (full_star_comma_point_arrow v s (gen (pull_sg E S_ X p u) 0) S_ X
      (gen (pull_sg E S_ X p u) 2) (thenm (gen (pull_sg E S_ X p u) 0) E X (gen (pull_sg E S_ X p u) 1) p)
      u w (gen (pull_sg E S_ X p u) 3) r)) as [map_at projection_at].
  rewrite map_at, projection_at. destruct v; split; reflexivity.
Qed.

Theorem full_star_transport_naturality_typed Σ Γ v s G S_ X a b r W h :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT S_ X)) -> derivable Σ (j_tm Γ b (mapT S_ X)) ->
  derivable Σ (j_tm Γ h (mapT W S_)) -> derivable Σ (j_tm Γ r (arrv v s S_ X b a)) ->
  let F := Fam v s G in let E := fam_total F in let p := fam_map F in
  let J := comma_sg v s E X p in
  let ha := thenm W S_ X h a in let hb := thenm W S_ X h b in
  let rho := prefix_oriented v s W S_ X h b a r in
  let τ := full_star_comma_point v s E X p S_ b a r in
  let σ := full_star_comma_point v s E X p W hb ha rho in
  let m := transport_source_comma_morphism v s E X p S_ a b r W h in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in let k := nth 3 m (var 0) in
  let f := comma_pair F W X To hb ha rho in let g := comma_pair F S_ X To b a r in
  let xt := nth 1 σ (var 0) in let yt := nth 1 τ (var 0) in
  let nf := comma_transport_naturality J E (part_of G 2) σ τ m in
  let ng := natural_last_map J σ τ m X (var 1) in
  derivable Σ (j_tm Γ nf (eqm N E (thenm N M E k (fst_ g)) (fst_ f))) /\
  derivable Σ (j_tm Γ ng (eqm N X (thenm N M X k yt) xt)) /\
  derivable Σ (j_tm Γ (comma_transport_projection_naturality J E X p (part_of G 2) (part_of G 3) σ τ m)
    (relative_map_equation_naturality_type N M E X k p (fst_ f) (fst_ g) xt yt (snd_ f) (snd_ g) nf ng)).
Proof.
  intros checked family X_type S_type W_type a_type b_type h_type r_type F E p J ha hb rho τ σ m
    N M k f g xt yt nf ng.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(apply Nat.lt_0_succ)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  pose proof (fibration_part_typed Σ Γ X v s G 2 family ltac:(repeat constructor)) as lift_type.
  pose proof (fibration_part_typed Σ Γ X v s G 3 family ltac:(repeat constructor)) as lift_square.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type a_type) as ha_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type S_type X_type h_type b_type) as hb_type.
  pose proof (full_star_prefix_oriented_typed Σ Γ v s W S_ X h b a r checked
    W_type S_type X_type h_type b_type a_type r_type) as rho_type.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p W hb ha rho checked
    E_type X_type W_type p_type hb_type ha_type rho_type) as source.
  pose proof (full_star_comma_point_arguments_typed Σ Γ v s E X p S_ b a r checked
    E_type X_type S_type p_type b_type a_type r_type) as target.
  pose proof (full_star_transport_comma_arguments_typed Σ Γ v s E X p S_ a b r W h checked
    E_type X_type S_type W_type p_type a_type b_type h_type r_type) as morphism.
  pose proof (full_star_relative_comma_naturality_typed Σ Γ v s E X p (part_of G 2) (part_of G 3) σ τ m
    checked E_type X_type p_type lift_type lift_square source target morphism) as naturality.
  cbv zeta in naturality.
  fold J N M k nf ng in naturality.
  destruct (relative_transport_projection v s G W X hb ha rho) as [f_map f_square].
  destruct (relative_transport_projection v s G S_ X b a r) as [g_map g_square].
  cbv zeta in f_map, f_square, g_map, g_square.
  fold F E p J σ τ f g in f_map, f_square, g_map, g_square.
  rewrite f_map, g_map, f_square, g_square in naturality.
  exact naturality.
Qed.
End FullStarTransportNaturalityProofs.
