(* Normalize a change of the left-cone arrow when its input is reflexive. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DirectedArrowEquality FibrationSubstitution
  PasteSubstitution ResultTypeFormation Presupposition PullbackConeComparison RenamingInduction RenamingSound RenamingSyntax
  SourceSubstitution TypedRenaming UnaryPathAlgebra.
From CaTTExp.Derived Require Import ChiRightFrameSupport ChiSourceChange EqualityMapCongruence FibrationCommaTyping MapPathCongruenceComputation.
Import ListNotations.

Local Lemma chi_left_body_typed Σ Γ sign side E T u W t z :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  let P := Lsg sign side T E u in let A := arrv sign side W E (thenm W T E t u) z in
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm (A :: Γ) (ChiSourceChange.chi_left_body sign side E T u W t z) (wk_ty 1 (mapT W (gen P 0)))).
Proof.
  intros checked E_typed T_typed u_typed W_typed t_typed z_typed P A formed.
  pose proof (lax_comma_generators_typed Σ Γ sign side T E u checked T_typed E_typed u_typed) as [object_typed _].
  change (derivable Σ (j_tm Γ (gen P 0) star)) in object_typed.
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend Σ Γ A formed) as context.
  change (derivable Σ (j_ctx ([A] ++ Γ))) in context.
  pose proof (weaken_typed_term_aligned Σ Γ [A] E star checked context E_typed) as e.
  pose proof (weaken_typed_term_aligned Σ Γ [A] T star checked context T_typed) as T'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] u (mapT T E) checked context u_typed) as u'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] W star checked context W_typed) as w.
  pose proof (weaken_typed_term_aligned Σ Γ [A] t (mapT W T) checked context t_typed) as t'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] z (mapT W E) checked context z_typed) as z'.
  pose proof (variable_derivable Σ (A :: Γ) 0 A context eq_refl) as v0.
  assert (weakened_arrow : wk_ty 1 A =
    arrv sign side (wk 1 W) (wk 1 E) (thenm (wk 1 W) (wk 1 T) (wk 1 E) (wk 1 t) (wk 1 u)) (wk 1 z)).
  { unfold A, wk_ty. rewrite ren_ty_as_sub, !SourceSubstitution.wk_as_sub.
    set (f := fun i => var (1 + i)).
    destruct sign.
    - change (cellT side (sub f W) (sub f E) (sub f (thenm W T E t u)) (sub f z) =
        cellT side (sub f W) (sub f E) (thenm (sub f W) (sub f T) (sub f E) (sub f t) (sub f u)) (sub f z)).
      now rewrite PasteSubstitution.subst_thenm.
    - change (cellT side (sub f W) (sub f E) (sub f z) (sub f (thenm W T E t u)) =
        cellT side (sub f W) (sub f E) (sub f z) (thenm (sub f W) (sub f T) (sub f E) (sub f t) (sub f u))).
      now rewrite PasteSubstitution.subst_thenm. }
  rewrite weakened_arrow in v0.
  pose proof (chi_into_left_typed Σ (A :: Γ) sign side (wk 1 E) (wk 1 T) (wk 1 u) (wk 1 W) (wk 1 t) (wk 1 z)
    (var 0) checked e T' u' w t' z' v0) as body.
  cbv zeta in body. fold (ChiSourceChange.chi_left_body sign side E T u W t z) in body.
  assert (wk_object : wk 1 (gen P 0) = gen (Lsg sign side (wk 1 T) (wk 1 E) (wk 1 u)) 0).
  { rewrite SourceSubstitution.wk_as_sub. unfold P.
    change (gen (sub_sg (fun i => var (1 + i)) (Lsg sign side T E u)) 0 = gen (Lsg sign side (wk 1 T) (wk 1 E) (wk 1 u)) 0).
    now rewrite lsg_substitution, <- !SourceSubstitution.wk_as_sub. }
  rewrite <- wk_object in body.
  exact body.
Qed.

Section Identity.
Context (v : sign) (s : side) (E T u W h z m e : tm).
Local Definition L := Lsg v s T E u.
Local Definition A := arrv v s W E (thenm W T E h u) z.
Local Definition B := gen L 0.
Local Definition body := ChiSourceChange.chi_left_body v s E T u W h z.
Local Definition point := lft L [m;z;h;W] 0.
Local Definition canonical := chi_left_change v s E T u W h z m m (reflT A m).
Local Definition actual := chi_left_change v s E T u W h z m m e.
Local Definition identity := reflT (mapT W B) point.
Local Definition input_compare := map_path_congruence_witness_change (gap_at s) W B A body m m e (reflT A m).
Local Definition identity_compare := map_path_congruence_identity true (gap_at s) W B A body m.
Definition chi_left_change_identity_compare square :=
  unary_path_comparison_reverse W B point point actual identity
    (PullbackConeComparison.square_chain W B point point actual canonical identity (input_compare square) identity_compare).

Theorem chi_left_change_identity_compare_typed Σ Γ square :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m A) -> derivable Σ (j_tm Γ e (eqT A m m)) ->
  derivable Σ (j_tm Γ square (eqT (eqT A m m) e (reflT A m))) ->
  derivable Σ (j_tm Γ (chi_left_change_identity_compare square) (eqq W B point point identity actual)).
Proof.
  intros checked Et Tt ut Wt ht zt mt et sqt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as A_type.
  pose proof (chi_left_body_typed Σ Γ v s E T u W h z checked Et Tt ut Wt ht zt A_type) as body_t.
  destruct (lax_comma_generators_typed Σ Γ v s T E u checked Tt Et ut) as (Bt & _).
  assert (gap : side_holds (s_gap Eq (gap_at s) A))
    by (unfold A; destruct v,s; split; solve [discriminate | reflexivity]).
  pose proof (directed_arrow_refl_typed Σ Γ v s W E (thenm W T E h u) z m checked mt) as refl_type.
  assert (point_refl : refl_at (gap_at s) A m = reflT A m).
  { exact (f_equal (hd (var 0)) (right_arrow_point v s W E (thenm W T E h u) z m)). }
  pose proof (right_arrow_eq_path v s W E (thenm W T E h u) z true m m) as path_shape.
  change (cell Eq (gap_at s) A m m = eqT A m m) in path_shape.
  pose proof et as et'.
  pose proof refl_type as refl_type'.
  fold A in refl_type'.
  rewrite <- path_shape in et',refl_type',sqt.
  pose proof (map_path_congruence_witness_change_typed (gap_at s) W B A body m m Σ Γ e (reflT A m) square
    checked Wt Bt A_type gap body_t mt mt et' refl_type' sqt) as compare_t.
  pose proof (map_path_congruence_identity_typed Σ Γ true (gap_at s) W B A body m checked Wt Bt A_type gap body_t mt)
    as centre_t.
  rewrite point_refl in centre_t.
  unfold MapPathCongruenceComputation.target, body in compare_t,centre_t.
  rewrite !ChiSourceChange.chi_left_body_instance in compare_t,centre_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked compare_t)) as compare_type.
  apply typed_cell_endpoints in compare_type as [actual_t canonical_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked centre_t)) as centre_type.
  apply typed_cell_endpoints in centre_type as [_ identity_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked identity_t)) as identity_type.
  apply typed_cell_endpoints in identity_type as [point_t _].
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W B point point _ _ _ _ _
    Wt Bt point_t point_t actual_t canonical_t identity_t compare_t centre_t) as path.
  exact (unary_path_comparison_reverse_typed Σ Γ W B point point _ _ _ Wt Bt point_t point_t actual_t identity_t path).
Qed.
End Identity.

Lemma chi_left_change_substitution rho v s E T u W h z m n q :
  sub rho (chi_left_change v s E T u W h z m n q) =
  chi_left_change v s (sub rho E) (sub rho T) (sub rho u) (sub rho W) (sub rho h) (sub rho z)
    (sub rho m) (sub rho n) (sub rho q).
Proof.
  unfold chi_left_change. cbv zeta.
  rewrite map_path_congruence_substitution.
  change (sub rho (gen (Lsg v s T E u) 0)) with (gen (sub_sg rho (Lsg v s T E u)) 0).
  assert (arr_shape : sub_ty rho (arrv v s W E (thenm W T E h u) z) =
    arrv v s (sub rho W) (sub rho E) (thenm (sub rho W) (sub rho T) (sub rho E) (sub rho h) (sub rho u)) (sub rho z)).
  { destruct v; reflexivity. }
  rewrite lsg_substitution, arr_shape.
  unfold ChiSourceChange.chi_left_body. cbn [sub tr_tm sub_args map]. fold sub sub_sg.
  rewrite lsg_substitution, !sub_wk_ambient.
  reflexivity.
Qed.
