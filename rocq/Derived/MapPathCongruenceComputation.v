(* Substitution and reflexivity for equality congruence into a unary map space. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping ContractionTrace ConstantResultComposition EqualityPointElimination EqualityPathTransport EqualityTelescopeFormation
  PasteSubstitution Presupposition RenamingInduction RenamingSound RenamingSyntax ResidualFormation ResultTypeFormation SimultaneousWhiskDiskTyping SquareResultCongruence TypedRenaming SourceSubstitution
  StructureSourceSubstitution.
From CaTTExp.Derived Require Import EqualityMapCongruence.
Import ListNotations.

Lemma map_path_congruence_substitution sigma b g W U A F x y r :
  sub sigma (map_path_congruence b g W U A F x y r) =
  map_path_congruence b g (sub sigma W) (sub sigma U) (sub_ty sigma A) (sub (up_sub 1 sigma) F)
    (sub sigma x) (sub sigma y) (sub sigma r).
Proof.
  unfold map_path_congruence, EqualityMapCongruence.map_path_motive.
  rewrite StructureSourceSubstitution.subst_pt_con. cbn [sub_args map].
  rewrite subst_eqm, !sub_wk_ambient, subst_instantiated_source.
  rewrite subst_refl_at, subst_instantiated_source.
  assert (shift : sub (up_sub 2 sigma) (wk 1 F) = wk 1 (sub (up_sub 1 sigma) F)).
  { change 2 with (1 + 1). apply sub_wk_across. }
  now rewrite shift.
Qed.

Definition map_path_congruence_identity b g W U A F x :=
  conb (ordinary_motive (ePt b g A x)) (EqualityMapCongruence.map_path_motive W U F x)
    (refl_at 1 (mapT W U) (F[! [x]])).

Theorem map_path_congruence_identity_typed Σ Γ b g W U A F x :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_ty Γ A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm (A :: Γ) F (wk_ty 1 (mapT W U))) ->
  derivable Σ (j_tm Γ x A) ->
  derivable Σ (j_tm Γ (map_path_congruence_identity b g W U A F x)
    (eqq W U (F[! [x]]) (F[! [x]])
      (map_path_congruence b g W U A F x x (refl_at g A x)) (refl_at 1 (mapT W U) (F[! [x]])))).
Proof.
  intros checked Wt Ut At gap body xt.
  pose proof (equality_path_contraction Σ Γ b g A x At xt gap) as contract.
  destruct (equality_telescope_formation Σ Γ b g A x _ _ checked contract) as [formed _].
  pose proof (substitute_bound_term Σ Γ A (wk_ty 1 (mapT W U)) F x checked xt body) as source.
  change (derivable Σ (j_tm Γ (F[! [x]]) (mapT ((wk 1 W)[! [x]]) ((wk 1 U)[! [x]])))) in source.
  rewrite !SourceSubstitution.subst_args_cancel_wk in source.
  set (T := equality_path_frame b g A x).
  assert (map_formed : derivable Σ (j_ty Γ (mapT W U))).
  { apply maps_formation_iff. split; [exact (type_context _ _ _ At)|].
    split; [exact Ut|now constructor]. }
  assert (motive : derivable Σ (j_ty (T ++ Γ) (EqualityMapCongruence.map_path_motive W U F x))).
  { unfold EqualityMapCongruence.map_path_motive.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed Wt) as W_frame.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed Ut) as U_frame.
    pose proof (weaken_typed_term_aligned Σ Γ T _ _ checked formed source) as source_frame.
    set (B := equality_path_type b g (wk_ty 1 A) (wk 1 x) (var 0)).
    change (derivable Σ (j_ctx ([B] ++ (A :: Γ)))) in formed.
    pose proof (weaken_typed_term_aligned Σ (A :: Γ) [B] _ _ checked formed body) as target_frame.
    change (derivable Σ (j_tm (T ++ Γ) (wk 1 F)
      (mapT (wk 1 (wk 1 W)) (wk 1 (wk 1 U))))) in target_frame.
    rewrite !wk_add in target_frame.
    apply equality_type_formation_at_last_gap; [|exact source_frame|exact target_frame].
    apply maps_formation_iff. split; [exact formed|]. split; [exact U_frame|now constructor]. }
  assert (point : derivable Σ (j_tm Γ (refl_at 1 (mapT W U) (F[! [x]]))
    ((EqualityMapCongruence.map_path_motive W U F x)[^ equality_path_point g A x]))).
  { unfold equality_path_point. rewrite EqualityMapCongruence.map_path_instance.
    apply (refl_at_typed Σ Γ 1 (mapT W U) (F[! [x]]) (F[! [x]])).
    exact (equality_type_formation_at_last_gap Σ Γ (mapT W U) _ _ map_formed source source). }
  pose proof (equality_path_beta_typed Σ Γ b g A x _ _ At xt gap motive ltac:(discriminate) point) as comparison.
  unfold equality_path_point in comparison.
  now rewrite EqualityMapCongruence.map_path_instance in comparison.
Qed.

Section Input.
Context (g : nat) (W U : tm) (A : ty) (F x y : tm).
Local Definition T := cell Eq g A x y.
Local Definition target := eqm W U (F[! [x]]) (F[! [y]]).
Local Definition shift := fun i => var (1+i).
Local Definition lifted := sub (up_sub 1 shift) F.
Local Definition body := map_path_congruence true g (wk 1 W) (wk 1 U) (wk_ty 1 A) lifted (wk 1 x) (wk 1 y) (var 0).
Local Definition action := map_path_congruence true g W U A F x y.
Definition map_path_congruence_witness_change p q e := square_result_congruence g T target body p q e.

Local Lemma body_at t : body[! [t]] = action t.
Proof.
  unfold body, action, lifted.
  rewrite map_path_congruence_substitution.
  assert (unlift : sub (up_sub 1 (at_ [t])) (sub (up_sub 1 shift) F) = F).
  { transitivity (sub (up_sub 1 var) F).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [t] (var i)).
    - apply sub_tm_identity, up_sub_identity. intros i; reflexivity. }
  rewrite unlift, !SourceSubstitution.subst_args_cancel_wk.
  now rewrite EqualityPointElimination.substitute_at_one_weakening.
Qed.

Theorem map_path_congruence_witness_change_typed Σ Γ p q e :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_ty Γ A) -> side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm (A :: Γ) F (wk_ty 1 (mapT W U))) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ p T) -> derivable Σ (j_tm Γ q T) ->
  derivable Σ (j_tm Γ e (eqT T p q)) ->
  derivable Σ (j_tm Γ (map_path_congruence_witness_change p q e) (eqT target (action p) (action q))).
Proof.
  intros checked Wt Ut At gap Ft xt yt pt qt et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pt)) as Tt.
  pose proof (reflexivity_context_extend Σ Γ T Tt) as frame.
  change (derivable Σ (j_ctx (T :: Γ))) in frame.
  pose proof (fun a B typed => weaken_typed_term_aligned Σ Γ [T] a B checked frame typed) as weak.
  pose proof (variable_derivable Σ (T :: Γ) 0 T frame eq_refl) as var0.
  assert (shape : wk_ty 1 T = cell Eq g (wk_ty 1 A) (wk 1 x) (wk 1 y)).
  { unfold T, wk_ty. rewrite !ren_ty_as_sub, !SourceSubstitution.wk_as_sub. reflexivity. }
  rewrite shape in var0.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ [T] A checked frame At) as At'.
  pose proof (constant_body_weaken_under_input Σ Γ [T] A (mapT W U) F checked frame Ft) as lifted_t.
  fold lifted in lifted_t.
  pose proof (map_path_congruence_typed Σ (T :: Γ) true g (wk 1 W) (wk 1 U) (wk_ty 1 A) lifted
    (wk 1 x) (wk 1 y) (var 0) checked (weak _ _ Wt) (weak _ _ Ut) At'
    ltac:(unfold wk_ty; now apply rename_gap) lifted_t (weak _ _ xt) (weak _ _ yt) var0) as body_t.
  assert (lifted_at : forall t, lifted[! [wk 1 t]] = wk 1 (F[! [t]])).
  { intro t. unfold lifted. rewrite !SourceSubstitution.wk_as_sub. symmetry. apply subst_instantiated_source. }
  rewrite !lifted_at in body_t.
  pose proof (map_path_congruence_typed Σ Γ true g W U A F x y p checked Wt Ut At gap Ft xt yt pt) as action_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked action_t)) as target_t.
  pose proof (formed_higher_equality_type Σ Γ g A x y p q Tt) as path_shape.
  unfold T in et. rewrite path_shape in et. fold T in et.
  pose proof (constant_result_congruence_typed Σ Γ g T target body p q e checked Tt target_t
    ltac:(eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity])
    (fun z => formed_higher_reflexivity_typed Σ Γ 1 (mapT W U) _ _ z target_t) body_t pt qt et) as result.
  now rewrite !body_at in result.
Qed.
End Input.
