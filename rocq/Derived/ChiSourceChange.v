(* Change the directed arrow in the left signature of the comparison χ. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution FibrationSubstitution JudgmentPresentations
  Presupposition RenamingSound ResidualFormation SourceSubstitution Substitution SubstitutionJudgment
  TermFormation TypedRenaming.
From CaTTExp.Derived Require Import EqualityMapCongruence FibrationCommaTyping.
Import ListNotations.

Local Lemma left_chi_shape sign side E T u :
  Lsg sign side T E u =
    Sg Last [field (arrv sign side (var 2) (wk 3 E)
        (thenm (var 2) (wk 3 T) (wk 3 E) (var 1) (wk 3 u)) (var 0)) [Some 1];
      field (mapT (var 1) (wk 2 E)) [Some 1]; field (mapT (var 0) (wk 1 T)) [Some 1]; carrier].
Proof. destruct sign, side; reflexivity. Qed.

Lemma chi_into_left_typed Σ Γ sign side E T u W t z m :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ m (arrv sign side W E (thenm W T E t u) z)) ->
  let P := Lsg sign side T E u in derivable Σ (j_tm Γ (lft P [m; z; t; W] 0) (mapT W (gen P 0))).
Proof.
  intros checked E_typed T_typed u_typed W_typed t_typed z_typed m_typed P.
  pose proof (lax_comma_signature_formed Σ Γ sign side T E u checked T_typed E_typed u_typed) as signature.
  change (signature_over Σ Γ Last (entries P)) in signature.
  apply signature_over_iff in signature. change
    (Forall (derivable Σ) (j_side (s_signature P) :: sg_ok Γ P)) in signature.
  apply (derive Σ _ (j_side (s_signature P) :: sg_ok Γ P ++
    [j_args Γ [m; z; t; W] (sg_ctx (entries P))])).
  - apply r_tm. unfold P. rewrite left_chi_shape. reflexivity.
  - change (Forall (derivable Σ) ((j_side (s_signature P) :: sg_ok Γ P) ++
      [j_args Γ [m; z; t; W] (sg_ctx (entries P))])).
    apply Forall_app. split; [exact signature|]. constructor; [|constructor].
    unfold P. rewrite left_chi_shape. apply arguments_ext_iff. split.
    + apply arguments_ext_iff. split.
      * apply arguments_ext_iff. split.
        -- apply arguments_ext_iff. split; [|exact W_typed].
           apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
        -- change (derivable Σ (j_tm Γ t (mapT W ((wk (length [W]) T)[! [W]])))).
           now rewrite SourceSubstitution.subst_args_cancel_wk.
      * change (derivable Σ (j_tm Γ z (mapT W ((wk (length [t; W]) E)[! [t; W]])))).
        now rewrite SourceSubstitution.subst_args_cancel_wk.
    + destruct sign.
      all: cbn [arrv].
      * change (derivable Σ (j_tm Γ m (cellT side W ((wk (length [z; t; W]) E)[! [z; t; W]])
          (thenm W ((wk (length [z; t; W]) T)[! [z; t; W]]) ((wk (length [z; t; W]) E)[! [z; t; W]])
            t ((wk (length [z; t; W]) u)[! [z; t; W]])) z))).
        now rewrite !SourceSubstitution.subst_args_cancel_wk.
      * change (derivable Σ (j_tm Γ m (cellT side W ((wk (length [z; t; W]) E)[! [z; t; W]]) z
          (thenm W ((wk (length [z; t; W]) T)[! [z; t; W]]) ((wk (length [z; t; W]) E)[! [z; t; W]])
            t ((wk (length [z; t; W]) u)[! [z; t; W]]))))).
        now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Definition chi_left_body sign side E T u W t z :=
  lft (Lsg sign side (wk 1 T) (wk 1 E) (wk 1 u)) [var 0; wk 1 z; wk 1 t; wk 1 W] 0.

Definition chi_left_change sign side E T u W t z m m' r :=
  let P := Lsg sign side T E u in
  let A := arrv sign side W E (thenm W T E t u) z in
  map_path_congruence true (gap_at side) W (gen P 0) A
    (chi_left_body sign side E T u W t z) m m' r.

Local Lemma chi_left_body_instance sign side E T u W t z m :
  (chi_left_body sign side E T u W t z)[! [m]] = lft (Lsg sign side T E u) [m; z; t; W] 0.
Proof.
  unfold chi_left_body. cbn [sub tr_tm map]. fold sub sub_sg.
  rewrite lsg_substitution. change 1 with (length [m]) at 1 2 3 4 5 6.
  now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_left_change_typed Σ Γ sign side E T u W t z m m' r :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  let P := Lsg sign side T E u in let A := arrv sign side W E (thenm W T E t u) z in
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ m A) -> derivable Σ (j_tm Γ m' A) ->
  derivable Σ (j_tm Γ r (eqT A m m')) ->
  derivable Σ (j_tm Γ (chi_left_change sign side E T u W t z m m' r)
    (eqm W (gen P 0) (lft P [m; z; t; W] 0) (lft P [m'; z; t; W] 0))).
Proof.
  intros checked E_typed T_typed u_typed W_typed t_typed z_typed P A formed m_typed m'_typed r_typed.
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
  cbv zeta in body. fold (chi_left_body sign side E T u W t z) in body.
  assert (wk_object : wk 1 (gen P 0) = gen (Lsg sign side (wk 1 T) (wk 1 E) (wk 1 u)) 0).
  { rewrite SourceSubstitution.wk_as_sub. unfold P.
    change (gen (sub_sg (fun i => var (1 + i)) (Lsg sign side T E u)) 0 = gen (Lsg sign side (wk 1 T) (wk 1 E) (wk 1 u)) 0).
    now rewrite lsg_substitution, <- !SourceSubstitution.wk_as_sub. }
  rewrite <- wk_object in body.
  assert (gap : side_holds (s_gap Eq (gap_at side) A)) by (destruct sign, side; split; solve [discriminate | reflexivity]).
  assert (path_typed : derivable Σ (j_tm Γ r (equality_path_type true (gap_at side) A m m'))).
  { destruct sign, side; exact r_typed. }
  pose proof (map_path_congruence_typed Σ Γ true (gap_at side) W (gen P 0) A _ m m' r
    checked W_typed object_typed formed gap body m_typed m'_typed path_typed) as change_m.
  now rewrite !chi_left_body_instance in change_m.
Qed.
