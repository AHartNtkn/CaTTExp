(* The arrow contraction identifies cylinder maps with matching moved evaluations. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMapShape ArrowTelescopeContext ContractionReflexivity ContractionReflexivityTyping
  ConeSubstitution EqualityTelescopeFormation RenamingSound OrderedTensorDirectBeta Presupposition SimultaneousWhiskDiskTyping ResidualFormation RunSound SourceSubstitution Substitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition cylinder_telescope left right X p q r :=
  map (ArrowTelescopeContext.arrow_entry left right X [] p q r) [3; 2; 1; 0].

Local Definition cylinder_point left right X p q r :=
  map (arr left right X [] p q r) [3; 2; 1; 0].

Local Definition cylinder_type left right X := maps (left ++ I_ :: right) X.
Local Definition cylinder_center left right X p q r := arr left right X [] p q r 0.

Local Definition cylinder_equality_motive left right X p q r :=
  eqT (wk_ty 4 (cylinder_type left right X)) (wk 4 (cylinder_center left right X p q r)) (var 3).

Definition cylinder_to_center left right X p q r m l h same :=
  con (ordinary_motive (eArr left right X [] p q r))
    (cylinder_equality_motive left right X p q r)
    (reflT (cylinder_type left right X) (cylinder_center left right X p q r))
    [same; h; l; m].

Local Lemma cylinder_motive_instance left right X p q r m l h same :
  let args := [same; h; l; m] in
  (cylinder_equality_motive left right X p q r)[^ args] =
  eqT (cylinder_type left right X) (cylinder_center left right X p q r) m.
Proof.
  intro args. unfold cylinder_equality_motive. rewrite subst_eqT.
  assert (drop : (wk_ty 4 (cylinder_type left right X))[^ args] = cylinder_type left right X).
  { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var (cylinder_type left right X)).
    - apply sub_ty_comp. intro i. change ((wk (length args) (var i))[!args] = var i).
      apply SourceSubstitution.subst_args_cancel_wk.
    - apply sub_ty_identity. intro i. reflexivity. }
  rewrite drop.
  change ((wk 4 (cylinder_center left right X p q r))[!args]) with
    ((wk (length args) (cylinder_center left right X p q r))[!args]).
  now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem cylinder_to_center_typed Σ Γ left right X p q r m l h same :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (cylinder_type left right X)) ->
  derivable Σ (j_tm Γ p (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ q (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ r (cell To (length left) (maps (left ++ right) X) p q)) ->
  derivable Σ (j_tm Γ m (cylinder_type left right X)) ->
  derivable Σ (j_tm Γ l (arr_part left right X [] p q r 1 m l h)) ->
  derivable Σ (j_tm Γ h (arr_part left right X [] p q r 2 m l h)) ->
  derivable Σ (j_tm Γ same (arr_part left right X [] p q r 3 m l h)) ->
  derivable Σ (j_tm Γ (cylinder_to_center left right X p q r m l h same)
    (eqT (cylinder_type left right X) (cylinder_center left right X p q r) m)).
Proof.
  intros checked formed p_type q_type r_type m_type l_type h_type same_type.
  set (E := eArr left right X [] p q r).
  set (T := cylinder_telescope left right X p q r).
  set (δ := cylinder_point left right X p q r).
  set (A := cylinder_type left right X).
  set (C := cylinder_equality_motive left right X p q r).
  set (center := cylinder_center left right X p q r).
  set (K := Contraction
    [j_ty Γ A; j_tm Γ p (ty_of (arr_end (length left) (arr_hom left right X []) false));
      j_tm Γ q (ty_of (arr_end (length left) (arr_hom left right X []) true));
      j_tm Γ r (ty_of (tens (the_I (length left)) (arr_hom left right X []) p q))]
    T δ (fun U => j_side (s_maps U))).
  assert (data : Forall (derivable Σ) (premises K)).
  { unfold K. cbn [premises]. unfold arr_end at 1 2.
    rewrite !arrow_endpoint_map_shape, arrow_tensor_map_shape. now repeat constructor. }
  assert (row : contracts_to Γ E = Some K) by reflexivity.
  assert (contracted : telescope_contracts Σ Γ E T δ).
  { exact (telescope_contraction Σ Γ E K row data). }
  destruct (arrow_map_telescope_formation Σ Γ left right X p q r T δ checked contracted)
    as [frame point_args].
  assert (center_type : derivable Σ (j_tm Γ center A)).
  { eapply derive; [apply r_tm; reflexivity|exact data]. }
  assert (motive : derivable Σ (j_ty (T ++ Γ) C)).
  { assert (map_type : derivable Σ (j_ty (T ++ Γ) (wk_ty 4 A))).
    { change 4 with (length T). now apply SimultaneousWhiskDiskTyping.weaken_type_checked. }
    assert (lhs : derivable Σ (j_tm (T ++ Γ) (wk 4 center) (wk_ty 4 A))).
    { change 4 with (length T). now apply weaken_typed_term_aligned. }
    assert (rhs : derivable Σ (j_tm (T ++ Γ) (var 3) (wk_ty 4 A))).
    { apply variable_derivable; [exact frame|].
      change (nth_error (T ++ Γ) 3 = Some A).
      unfold T, cylinder_telescope, ArrowTelescopeContext.arrow_entry, A, cylinder_type.
      cbn [map nth_error app]. unfold wks. rewrite !(map_ext (wk 0) (fun t => t)), !map_id, wk_zero by apply wk_zero.
      reflexivity. }
    unfold C, cylinder_equality_motive. apply equality_type_formation_at_last_gap; assumption. }
  assert (at_point : derivable Σ (j_tm Γ (reflT A center) (C[^ δ]))).
  { unfold C, δ, cylinder_point. cbn [map]. fold center.
    rewrite cylinder_motive_instance. unfold reflT. apply (refl_at_typed Σ Γ (length (left ++ I_ :: right)) A center center).
    exact (equality_type_formation_at_last_gap Σ Γ A center center formed center_type center_type). }
  assert (args : derivable Σ (j_args Γ [same; h; l; m] T)).
  { unfold T, cylinder_telescope. cbn [map].
    repeat (apply arguments_ext_iff; split).
    - apply arguments_empty_iff. exact (type_context _ _ _ formed).
    - pose proof (ArrowTelescopeContext.arrow_point_part left right X [] p q r []) as body.
      cbn [length] in body. unfold ArrowTelescopeContext.arrow_entry. rewrite body. exact m_type.
    - pose proof (ArrowTelescopeContext.arrow_point_part left right X [] p q r [m]) as left_eq.
      cbn [length] in left_eq. unfold ArrowTelescopeContext.arrow_entry. rewrite left_eq. exact l_type.
    - pose proof (ArrowTelescopeContext.arrow_point_part left right X [] p q r [l; m]) as right_eq.
      cbn [length] in right_eq. unfold ArrowTelescopeContext.arrow_entry. rewrite right_eq. exact h_type.
    - pose proof (ArrowTelescopeContext.arrow_point_part left right X [] p q r [h; l; m]) as comparison.
      cbn [length] in comparison. unfold ArrowTelescopeContext.arrow_entry. rewrite comparison. exact same_type. }
  change (derivable Σ (j_tm Γ (con (ordinary_motive E) C (reflT A center) [same; h; l; m]) (eqT A center m))).
  pose proof (cylinder_motive_instance left right X p q r m l h same) as instance.
  change (C[^ [same; h; l; m]] = eqT A center m) in instance.
  rewrite <- instance.
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact data|].
  constructor; [exact motive|]. constructor.
  - eapply derive; [apply r_side; exact I|constructor].
  - now repeat constructor.
Qed.

Definition cylinders_equal left right X p q r m l h same n l' h' same' :=
  equality_span_map (left ++ I_ :: right) X (cylinder_center left right X p q r) m n
    (cylinder_to_center left right X p q r m l h same)
    (cylinder_to_center left right X p q r n l' h' same').

Theorem cylinders_equal_typed Σ Γ left right X p q r m l h same n l' h' same' :
  definitions_ok Σ ->
  derivable Σ (j_ty Γ (cylinder_type left right X)) ->
  derivable Σ (j_tm Γ p (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ q (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ r (cell To (length left) (maps (left ++ right) X) p q)) ->
  derivable Σ (j_tm Γ m (cylinder_type left right X)) ->
  derivable Σ (j_tm Γ l (arr_part left right X [] p q r 1 m l h)) ->
  derivable Σ (j_tm Γ h (arr_part left right X [] p q r 2 m l h)) ->
  derivable Σ (j_tm Γ same (arr_part left right X [] p q r 3 m l h)) ->
  derivable Σ (j_tm Γ n (cylinder_type left right X)) ->
  derivable Σ (j_tm Γ l' (arr_part left right X [] p q r 1 n l' h')) ->
  derivable Σ (j_tm Γ h' (arr_part left right X [] p q r 2 n l' h')) ->
  derivable Σ (j_tm Γ same' (arr_part left right X [] p q r 3 n l' h')) ->
  derivable Σ (j_tm Γ (cylinders_equal left right X p q r m l h same n l' h' same')
    (eqT (cylinder_type left right X) m n)).
Proof.
  intros checked formed p_type q_type r_type m_type l_type h_type same_type n_type l'_type h'_type same'_type.
  assert (center_type : derivable Σ (j_tm Γ (cylinder_center left right X p q r) (cylinder_type left right X))).
  { eapply derive with (ps :=
      [j_ty Γ (ty_of (arr_hom left right X []));
       j_tm Γ p (ty_of (arr_end (length left) (arr_hom left right X []) false));
       j_tm Γ q (ty_of (arr_end (length left) (arr_hom left right X []) true));
       j_tm Γ r (ty_of (tens (the_I (length left)) (arr_hom left right X []) p q))]).
    - apply r_tm. reflexivity.
    - unfold arr_end. rewrite !arrow_endpoint_map_shape, arrow_tensor_map_shape. now repeat constructor. }
  unfold cylinders_equal. apply equality_span_map_typed; try assumption;
    now apply cylinder_to_center_typed.
Qed.
