(* Thm 6 for the equality contraction (≡), in either orientation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping
  Presupposition RenamingInduction RenamingSound SourceSubstitution SubstitutionJudgment
  TermFormation TypedRenaming.

Lemma point_substitution_cancel_wks s Us :
  sub_args (at_ s) (wks (length s) Us) = Us.
Proof.
  unfold sub_args, wks. rewrite map_map.
  transitivity (map (fun u => u) Us); [|apply map_id].
  apply map_ext, SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma point_lookup u i : at_ [u] (S i) = var i.
Proof.
  unfold at_. rewrite nth_overflow by (cbn [length]; lia).
  f_equal. cbn [length]. lia.
Qed.

Local Lemma point_equality_argument (left : bool) g A u :
  (if left then cell Eq g (wk_ty 1 A) (wk 1 u) (var 0)
   else cell Eq g (wk_ty 1 A) (var 0) (wk 1 u))[^ [u]] =
  cell Eq g A u u.
Proof.
  assert (base : (wk_ty 1 A)[^ [u]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var) by apply point_lookup.
    apply sub_ty_identity. intros i. reflexivity. }
  assert (endpoint : (wk 1 u)[! [u]] = u).
  { rewrite SourceSubstitution.wk_as_sub, (sub_tm_comp u _ _ var) by apply point_lookup.
    apply sub_tm_identity. intros i. reflexivity. }
  destruct left.
  - change (cell Eq g ((wk_ty 1 A)[^ [u]]) ((wk 1 u)[! [u]]) u = cell Eq g A u u).
    now rewrite base, endpoint.
  - change (cell Eq g ((wk_ty 1 A)[^ [u]]) u ((wk 1 u)[! [u]]) = cell Eq g A u u).
    now rewrite base, endpoint.
Qed.

Theorem equality_telescope_formation Σ Γ left g A u T δ :
  definitions_ok Σ ->
  telescope_contracts Σ Γ (ePt left g A u) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contracted.
  destruct contracted as [K row inputs]. cbn [contracts_to] in row.
  injection row as <-. cbn [premises] in inputs.
  rewrite !Forall_cons_iff in inputs. destruct inputs as (base & endpoint & gap & _).
  apply derivable_side_holds in gap.
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend Σ Γ A base) as extended.
  cbn [telescope point_ app].
  split.
  - apply ContractionReflexivityTyping.reflexivity_context_extend.
    assert (shifted_base : derivable Σ (j_ty (A :: Γ) (wk_ty 1 A))).
    { apply (variable_rule_formation Σ (A :: Γ) 0 _ [j_ctx (A :: Γ)] checked eq_refl).
      now constructor. }
    pose proof (weaken_typed_term_aligned Σ Γ [A] u A checked extended endpoint) as shifted_endpoint.
    pose proof (variable_derivable Σ (A :: Γ) 0 A extended eq_refl) as variable.
    pose proof (rename_gap (Nat.add 1) Eq g A gap) as shifted_gap.
    destruct left; now apply ContractionReflexivityTyping.reflexivity_cell_formation.
  - fold (refl_at g A u).
    apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * apply arguments_empty_iff. exact (Presupposition.type_context Σ Γ A base).
      * replace (A[^ []]) with A; [exact endpoint|].
        symmetry. apply sub_ty_identity. intros i. unfold at_.
        rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
    + rewrite point_equality_argument.
      apply (refl_at_typed Σ Γ g A u u).
      now apply ContractionReflexivityTyping.reflexivity_cell_formation.
Qed.

(* [eqT] chooses the last gap for multimaps and preserves the given gap for cells. *)
Lemma equality_type_formation_at_last_gap Σ Γ A u v :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ u A) -> derivable Σ (j_tm Γ v A) ->
  derivable Σ (j_ty Γ (eqT A u v)).
Proof.
  intros formed left right.
  destruct A as [|Xs Z|k g B a b].
  - apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption. split; [discriminate|now split].
  - apply ContractionReflexivityTyping.reflexivity_cell_formation; try assumption. split; [discriminate|apply Nat.le_refl].
  - assert (same_gap : last_gap (view (cell k g B a b)) = set_gap g (view (cell k g B a b))).
    { unfold last_gap.
      destruct (faces (view (cell k g B a b))) eqn:shape; [|reflexivity].
      cbn [view faces] in shape. apply app_eq_nil in shape as [_ impossible].
      discriminate. }
    assert (gap : side_holds (s_gap Eq g (cell k g B a b))) by (split; [discriminate|reflexivity]).
    pose proof (ContractionReflexivityTyping.reflexivity_cell_formation Σ Γ Eq g _ _ _ formed left right gap) as equality.
    unfold eqT, eq_. rewrite same_gap, (reflexivity_view_at_formed _ _ _ _ _ _ _ equality).
    exact equality.
Qed.

(* The point supplies the extra argument premise of (con) at (con-β). *)
Lemma contraction_beta_formation_from_point Σ Γ M C p B ps :
  definitions_ok Σ ->
  (forall T δ, telescope_contracts Σ Γ (motive_tel M) T δ -> derivable Σ (j_args Γ δ T)) ->
  rule_tm Σ Γ (conb M C p) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked typed_point row inputs. cbn [rule_tm] in row.
  destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate].
  injection row as <- <-.
  apply Forall_app in inputs as [base_inputs motive_inputs].
  pose proof (typed_point _ _ (telescope_contraction Σ Γ (motive_tel M) K contracted base_inputs)) as point.
  rewrite !Forall_cons_iff in motive_inputs.
  destruct motive_inputs as (motive & condition_formed & typed & _).
  apply equality_type_formation_at_last_gap.
  - exact (substitute_relative_type Σ Γ (telescope K) (point_ K) C checked point motive).
  - eapply (derive Σ _ (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C;
        j_tm Γ p (C[^ point_ K]); j_args Γ (point_ K) (telescope K)])).
    + apply r_tm. cbn [rule_tm]. now rewrite contracted.
    + apply Forall_app. split; [exact base_inputs|].
      now repeat constructor.
  - exact typed.
Qed.

Theorem equality_contraction_beta_formation Σ Γ left g A u C p B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (conb (ePt left g A u) C p) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked.
  apply contraction_beta_formation_from_point; [exact checked|].
  intros T δ contracted.
  exact (Logic.proj2 (equality_telescope_formation Σ Γ left g A u T δ checked contracted)).
Qed.
