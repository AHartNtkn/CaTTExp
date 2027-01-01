(* Naturality of the chosen transport lift at an ordinary comma morphism (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastRelativeMapEquationSyntax MorphismTelescopeFormation OrdinaryMorphismFormation
  PasteSubstitution Presupposition RecordedSourceActions RenamingSound RuleWidths SourceSubstitution Substitution SubstitutionJudgment
  TransportCommaNaturality.
From CaTTExp.Derived Require Import FullStarCommaFrame FullStarRelativeCommaBody LastMapNaturality LastRelativeEquationAction.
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
