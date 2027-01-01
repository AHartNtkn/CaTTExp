From Stdlib Require List.
From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require EqualityTelescopeFormation.
From CaTTExp.Facts Require FibrationSubstitution.
From CaTTExp.Facts Require NamedTermSubstitution.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require RunSound.
From CaTTExp.Facts Require SourceSubstitution.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Derived Require ChiConeAction.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiRightConeTyping.
From CaTTExp.Derived Require ChiRightLiftChanges.
From CaTTExp.Derived Require ChiRightNormalization.
From CaTTExp.Derived Require ChiIdentityCancellation.
From CaTTExp.Derived Require ChiRightSpecialization.
From CaTTExp.Derived Require EqualityMapCongruence.
From CaTTExp.Derived Require InvertibleUnaryLift.
From CaTTExp.Derived Require UnaryInverseTransport.
From CaTTExp.Derived Require WeightedArrowComparison.
From CaTTExp.Derived Require ChiRightFrameSupport.
From CaTTExp.Facts Require CoherenceSound.
From CaTTExp.Facts Require ContractionReflexivityTyping.
From CaTTExp.Facts Require LiftCarrierFormation.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TypedRenaming.
From CaTTExp.Derived Require ChiRightKNormalization.

Module ChiRightMChange.
(* Change the arrow in the source cone while keeping the base arrow fixed. *)
Import List.
Import Judgments.
Import ConeSubstitution EqualityTelescopeFormation FibrationSubstitution NamedTermSubstitution PasteSubstitution Presupposition RunSound SourceSubstitution TermFormation.
Import ChiConeAction ChiConeStructures ChiRightConeTyping ChiRightLiftChanges ChiRightNormalization ChiIdentityCancellation ChiRightConeTyping ChiRightSpecialization EqualityMapCongruence InvertibleUnaryLift UnaryInverseTransport WeightedArrowComparison.
Import ChiRightFrameSupport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition image_arrow sign side W E X a b p m := term (postc (celv sign side W E a b m) X p).
Local Definition image_type sign side W E X a b p :=
  arrv sign side W X (thenm W E X a p) (thenm W E X b p).

Local Definition image_path sign side W E X a b p x y δ :=
  gencoh [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
    arrv sign side (v 0) (v 1) (v 4) (v 5); arrv sign side (v 0) (v 1) (v 4) (v 5);
    eqT (arrv sign side (v 0) (v 1) (v 4) (v 5)) (v 6) (v 7)]
    (eqT (image_type sign side (v 0) (v 1) (v 2) (v 4) (v 5) (v 3))
      (image_arrow sign side (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 6))
      (image_arrow sign side (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 7)))
    [W; E; X; p; a; b; x; y; δ].

Local Definition image_path_refl_type sign side W E X a b p m :=
  let A := arrv sign side W E a b in let B := image_type sign side W E X a b p in
  let M := image_arrow sign side W E X a b p m in
  eqT (eqT B M M) (image_path sign side W E X a b p m m (reflT A m)) (reflT B M).

Local Definition image_path_refl sign side W E X a b p m :=
  gencoh [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
    arrv sign side (v 0) (v 1) (v 4) (v 5)]
    (image_path_refl_type sign side (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) (v 6))
    [W; E; X; p; a; b; m].

Local Definition prepend_unit_type sign side W X a b M N q r :=
  let B := arrv sign side W X a b in let g := gap_at side in
  eqT (eqT B M N) r (unary_arrow_two g true W X (InvertibleUnaryLift.source_end sign a b)
    (InvertibleUnaryLift.target_end sign a b) M M N q r).

Local Definition prepend_unit sign side W X a b M N q r δ :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
    arrv sign side (v 0) (v 1) (v 2) (v 3); arrv sign side (v 0) (v 1) (v 2) (v 3);
    eqT (arrv sign side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 4);
    eqT (arrv sign side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5);
    eqT (eqT (arrv sign side (v 0) (v 1) (v 2) (v 3)) (v 4) (v 4)) (v 6)
      (reflT (arrv sign side (v 0) (v 1) (v 2) (v 3)) (v 4))]
    (prepend_unit_type sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; X; a; b; M; N; q; r; δ].

Definition m_transport sign side E X p T u W t z m m' k r δ :=
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let M := chi_right_image sign side W T E X t u p z m in
  let M' := chi_right_image sign side W T E X t u p z m' in
  let N := weighted_arrow sign side W X a b i k in
  unary_arrow_two (gap_at side) true W X (InvertibleUnaryLift.source_end sign a b) (InvertibleUnaryLift.target_end sign a b)
    M' M N (image_path sign side W E X (thenm W T E t u) z p m' m δ) r.

Local Definition m_change_motive sign side E X p T u W t z m k r :=
  let R := identity_chi_right sign side E X p T u in let w := wk 2 in
  eqm (w W) (w (gen R 0)) (w (lft R [r; k; m; z; t; W] 0))
    (lft (wk_sg 2 R) [m_transport sign side (w E) (w X) (w p) (w T) (w u) (w W) (w t) (w z)
      (w m) (v 1) (w k) (w r) (v 0); w k; v 1; w z; w t; w W] 0).

Local Definition m_change_refl sign side E X p T u W t z m k r :=
  let f := thenm W T E t u in let A := arrv sign side W E f z in
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let M := chi_right_image sign side W T E X t u p z m in
  let N := weighted_arrow sign side W X a b i k in
  let d := m_transport sign side E X p T u W t z m m k r (reflT A m) in
  chi_right_change_comparison sign side E X p T u W t z m k r d
    (prepend_unit sign side W X a b M N (image_path sign side W E X f z p m m (reflT A m)) r
      (image_path_refl sign side W E X f z p m)).

Definition m_change sign side E X p T u W t z m m' k r δ :=
  con (ordinary_motive (ePt false (gap_at side) (arrv sign side W E (thenm W T E t u) z) m))
    (m_change_motive sign side E X p T u W t z m k r)
    (m_change_refl sign side E X p T u W t z m k r) [δ; m'].

Definition chi_m_change_judgment sign side :=
  let Γ := right_body_context sign side in
  let R' := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  let m' := nth 2 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0) in
  let δ := chi_source_unit sign side (v 5) (v 7) (v 10) (v 4) (v 6) (v 3) (v 2) in
  let d := m_transport sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) m' (v 1) (v 0) δ in
  j_tm Γ (m_change sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) m' (v 1) (v 0) δ)
    (eqm (v 5) (gen R' 0) (lft R' (vs 0 6) 0) (lft R' [d; v 1; m'; v 3; v 4; v 5] 0)).

Local Lemma image_path_substitution f sign side W E X a b p x y δ :
  sub f (image_path sign side W E X a b p x y δ) =
  image_path sign side (sub f W) (sub f E) (sub f X) (sub f a) (sub f b) (sub f p) (sub f x) (sub f y) (sub f δ).
Proof. unfold image_path. now rewrite subst_gencoh. Qed.

Local Lemma unary_arrow_two_substitution f g through W X a b x y z p q :
  sub f (unary_arrow_two g through W X a b x y z p q) = unary_arrow_two g through (sub f W) (sub f X)
    (sub f a) (sub f b) (sub f x) (sub f y) (sub f z) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Local Lemma weighted_arrow_substitution f sign side W X a b i k :
  sub f (weighted_arrow sign side W X a b i k) =
  weighted_arrow sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f k).
Proof. exact (WeightedArrowComparison.composed_arrow_substitution f sign side W X a a b i k). Qed.

Local Lemma source_end_substitution f sign a b :
  sub f (InvertibleUnaryLift.source_end sign a b) = InvertibleUnaryLift.source_end sign (sub f a) (sub f b).
Proof. destruct sign; reflexivity. Qed.
Local Lemma target_end_substitution f sign a b :
  sub f (InvertibleUnaryLift.target_end sign a b) = InvertibleUnaryLift.target_end sign (sub f a) (sub f b).
Proof. destruct sign; reflexivity. Qed.

Local Lemma m_transport_substitution f sign side E X p T u W t z m m' k r δ :
  sub f (m_transport sign side E X p T u W t z m m' k r δ) =
  m_transport sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f W) (sub f t) (sub f z)
    (sub f m) (sub f m') (sub f k) (sub f r) (sub f δ).
Proof.
  unfold m_transport. rewrite unary_arrow_two_substitution, source_end_substitution, target_end_substitution,
    image_path_substitution, weighted_arrow_substitution, chi_right_base_whisk_substitution, !chi_right_image_substitution.
  unfold chi_right_base_source, chi_right_base_target. now rewrite !subst_thenm.
Qed.

Local Lemma sub_of_lift f R σ n : sub f (lft R σ n) = lft (sub_sg f R) (sub_args f σ) n.
Proof. reflexivity. Qed.

Local Lemma m_change_motive_instance sign side E X p T u W t z m m' k r δ :
  let R := identity_chi_right sign side E X p T u in
  (m_change_motive sign side E X p T u W t z m k r)[^ [δ; m']] =
  eqm W (gen R 0) (lft R [r; k; m; z; t; W] 0)
    (lft R [m_transport sign side E X p T u W t z m m' k r δ; k; m'; z; t; W] 0).
Proof.
  unfold m_change_motive. cbv zeta.
  rewrite subst_eqm, (SourceSubstitution.subst_args_cancel_wk [δ; m']), (SourceSubstitution.subst_args_cancel_wk [δ; m']),
    (SourceSubstitution.subst_args_cancel_wk [δ; m']).
  rewrite sub_of_lift, chi_right_signature_after_weakening, ChiConeAction.identity_R_substitution.
  cbn [sub_args map]. rewrite m_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [δ; m']).
Qed.

Local Lemma source_whisk_as_cell sign side W T E t u :
  let j := pre W t (celv sign side T E u u (identity_lift_arrow side T E u)) in
  let a := thenm W T E t u in j = celv sign side W E a a (term j).
Proof. cbv zeta. unfold celv at 2. apply ChiIdentityCancellation.cel_of_hom. destruct sign, side; reflexivity. Qed.

Local Lemma unit_action_type_as_eq sign side W E a b i m :
  ChiIdentityCancellation.unit_action_type sign side W E a b i m =
  eqT (arrv sign side W E a b) (weighted_arrow sign side W E a b i m) m.
Proof. unfold ChiIdentityCancellation.unit_action_type. fold (weighted_arrow sign side W E a b i m).
  generalize (weighted_arrow sign side W E a b i m). intros M. destruct sign, side; reflexivity. Qed.

Local Lemma source_unit_path_type sign side E X p T u W t z m :
  ChiIdentityCancellation.unit_action_type sign side W E (thenm W T E t u) z
    (ChiIdentityCancellation.unit_whisk sign side W T E t u) m =
  eqT (arrv sign side W E (thenm W T E t u) z)
    (nth 2 (chi_cone_image sign side E X p T u W t z m) (v 0)) m.
Proof.
  rewrite unit_action_type_as_eq. unfold weighted_arrow, ChiIdentityCancellation.unit_whisk.
  now rewrite <- source_whisk_as_cell.
Qed.

Local Lemma unary_path_source_typed Σ Γ sign side W X a b x y :
  let A := arrv sign side W X a b in derivable Σ (j_ty Γ (eqT A x y)) -> derivable Σ (j_tm Γ x A).
Proof. cbv zeta. destruct sign, side; intro formed; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ formed)). Qed.

Section ChangeMTemplate.
Context (sign : sign) (side : side).
Let Γ := right_body_context sign side.
Let E := v 10. Let X := v 9. Let p := v 8. Let T := v 7. Let u := v 6.
Let W := v 5. Let t := v 4. Let z := v 3. Let m := v 2. Let k := v 1. Let r := v 0.
Let R := identity_chi_right sign side E X p T u.
Let m' := nth 2 (chi_cone_image sign side E X p T u W t z m) (v 0).
Let δ := chi_source_unit sign side W T E t u z m.
Let A := arrv sign side W E (thenm W T E t u) z.
Let motive := m_change_motive sign side E X p T u W t z m k r.
Let point := m_change_refl sign side E X p T u W t z m k r.
Let d := m_transport sign side E X p T u W t z m m' k r δ.

Local Lemma source_arrow_formed : derivable [] (j_ty Γ A) /\ derivable [] (j_tm Γ m A).
Proof.
  pose proof (right_body_context_typed sign side) as ctx.
  split; apply (run_at_sound [] 34 40 _ _ ctx); destruct sign, side; vm_compute; reflexivity.
Qed.

Local Lemma source_path_typed : derivable [] (j_tm Γ m' A) /\
  derivable [] (j_tm Γ δ (equality_path_type false (gap_at side) A m m')).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct (right_body_variable_fields sign side) as (E_typed & _ & _ & T_typed & u_typed & t_typed & z_typed & W_typed).
  destruct source_arrow_formed as [_ m_typed].
  pose proof (chi_source_unit_typed [] Γ sign side W T E t u z m checked W_typed T_typed E_typed
    t_typed u_typed z_typed m_typed) as δ_typed.
  assert (raw_path : derivable [] (j_tm Γ δ (eqT A m' m))).
  { rewrite (source_unit_path_type sign side E X p T u W t z m) in δ_typed. exact δ_typed. }
  assert (formed : derivable [] (j_ty Γ (eqT A m' m))).
  { unfold δ, chi_source_unit, cancel_identity_action, gencoh in raw_path.
    apply term_derivation_iff in raw_path as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (source : derivable [] (j_tm Γ m' A)).
  { unfold A in formed |- *. exact (unary_path_source_typed [] Γ sign side W E (thenm W T E t u) z m' m formed). }
  split; [exact source|]. unfold A. now rewrite right_arrow_eq_path.
Qed.

Local Lemma source_change_reflexive_typed :
  derivable [] (j_tm Γ point (motive[^ equality_path_point (gap_at side) A m])).
Proof.
  assert (checked : definitions_ok []) by constructor.
  set (C := chi_right_comparison_type sign side E X p T u W t z m k).
  set (d0 := m_transport sign side E X p T u W t z m m k r (reflT A m)).
  set (f := thenm W T E t u).
  set (a := chi_right_base_source W T E X t u p). set (b := chi_right_base_target W E X z p).
  set (i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p)).
  set (M := chi_right_image sign side W T E X t u p z m).
  set (N := weighted_arrow sign side W X a b i k).
  set (β := prepend_unit sign side W X a b M N (image_path sign side W E X f z p m m (reflT A m)) r
    (image_path_refl sign side W E X f z p m)).
  pose proof (right_body_context_typed sign side) as ctx.
  destruct (right_body_lift_fields sign side) as (prefix & k_typed & C_formed & r_typed).
  assert (β_typed : derivable [] (j_tm Γ β (eqT C r d0))).
  { apply (run_at_sound [] 38 55 _ _ ctx). destruct sign, side; vm_compute; reflexivity. }
  assert (β_formed : derivable [] (j_ty Γ (eqT C r d0))).
  { unfold β, prepend_unit, gencoh in β_typed. apply term_derivation_iff in β_typed as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (d0_typed : derivable [] (j_tm Γ d0 C)).
  { unfold C in β_formed |- *. rewrite chi_right_comparison_is_weighted in β_formed |- *.
    unfold compared_with_weight in β_formed |- *.
    exact (Logic.proj2 (Logic.proj2 (right_comparison_fields [] Γ sign side _ _ _ _ _ _ _ _ β_formed))). }
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & _).
  destruct (identity_chi_right_structure [] Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  assert (path_refl : equality_path_point (gap_at side) A m = [reflT A m; m]) by (unfold A; apply right_arrow_point).
  rewrite path_refl. unfold motive. rewrite m_change_motive_instance.
  exact (chi_right_change_comparison_typed [] Γ sign side E X p T u W t z m k r d0 _ checked signature prefix
    k_typed C_formed r_typed d0_typed β_typed).
Qed.

Theorem chi_m_change_generic : derivable [] (chi_m_change_judgment sign side).
Proof.
  assert (checked : definitions_ok []) by constructor.
  destruct source_arrow_formed as [A_formed m_typed].
  destruct source_path_typed as [m'_typed δ_typed].
  assert (gap : side_holds (s_gap Eq (gap_at side) A)) by (unfold A; apply right_arrow_eq_gap).
  pose proof (equality_path_contraction [] Γ false (gap_at side) A m A_formed m_typed gap) as contract.
  destruct (equality_telescope_formation [] Γ false (gap_at side) A m _ _ checked contract) as [framed _].
  assert (formed : derivable [] (j_ty (equality_path_frame false (gap_at side) A m ++ Γ) motive)).
  { apply (run_at_sound [] 39 55 _ _ framed). destruct sign, side; vm_compute; reflexivity. }
  pose proof source_change_reflexive_typed as refl_point.
  assert (instance : motive[^ [δ; m']] = eqm W (gen R 0) (lft R (vs 0 6) 0) (lft R [d; k; m'; z; t; W] 0))
    by apply m_change_motive_instance.
  change (derivable [] (j_tm Γ (m_change sign side E X p T u W t z m m' k r δ)
    (eqm W (gen R 0) (lft R (vs 0 6) 0) (lft R [d; k; m'; z; t; W] 0)))).
  rewrite <- instance. unfold m_change. fold A motive point.
  apply equality_path_eliminate_typed; try assumption. discriminate.
Qed.
End ChangeMTemplate.
End ChiRightMChange.

Module ChiRightPointwise.
(* Compare the image of the right cone with the right cone itself. *)
Import List.
Import Judgments.
Import CoherenceSound ContractionReflexivityTyping LiftCarrierFormation Presupposition ResidualFormation RunSound SubstitutionJudgment TermFormation TypedRenaming.
Import ChiConeAction ChiConeStructures ChiIdentityCancellation ChiRightSpecialization ChiRightFrameSupport ChiRightKNormalization.
Import ChiRightMChange.
Import ListNotations.
Local Abbreviation v := var.

Local Definition chain_map_zigzag W X a b c d p q r :=
  glue (mH W X) [a; b; c; d] [(0, 1, p); (2, 1, q); (3, 2, r)] 0 3.
Local Definition chain_template := chain_map_zigzag (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition chain_domain := match chain_template with coh D _ _ => D | _ => [] end.
Local Definition chain_codomain := match chain_template with coh _ A _ => A | _ => star end.
Local Lemma chain_map_zigzag_typed Σ Γ W X a b c d p q r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) -> derivable Σ (j_tm Γ q (eqm W X c b)) ->
  derivable Σ (j_tm Γ r (eqm W X d c)) ->
  derivable Σ (j_tm Γ (chain_map_zigzag W X a b c d p q r) (eqm W X a d)).
Proof.
  intros W_typed X_typed a_typed b_typed c_typed d_typed p_typed q_typed r_typed.
  change (derivable Σ (j_tm Γ (coh chain_domain chain_codomain [r; q; p; d; c; b; a; X; W])
    (chain_codomain[^ [r; q; p; d; c; b; a; X; W]]))).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Σ (j_ty chain_domain chain_codomain)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 27 [] _ empty). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence.
  - exact formed.
  - apply (coherent_b_sound 14). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Definition pointwise_m sign side := nth 2 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_k sign side := nth 1 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_r sign side := nth 0 (chi_cone_image sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)) (v 0).
Local Definition pointwise_delta sign side := chi_source_unit sign side (v 5) (v 7) (v 10) (v 4) (v 6) (v 3) (v 2).
Local Definition pointwise_transported sign side := m_transport sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
  (v 2) (pointwise_m sign side) (v 1) (v 0) (pointwise_delta sign side).

Definition right_pointwise_template sign side :=
  let R := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  let W := v 5 in let t := v 4 in let z := v 3 in
  let m' := pointwise_m sign side in let k' := pointwise_k sign side in let r' := pointwise_r sign side in
  let d := pointwise_transported sign side in
  let P := chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) in
  let Q := right_canonical sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' in
  let U := lft R [d; v 1; m'; z; t; W] 0 in
  let H := lft R (vs 0 6) 0 in
  chain_map_zigzag W (gen R 0) P Q U H
    (right_normalization sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' k' r')
    (right_normalization sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' (v 1) d)
    (m_change sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) m' (v 1) (v 0) (pointwise_delta sign side)).

Theorem right_pointwise_template_typed Σ sign side :
  let R := identity_chi_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) in
  derivable Σ (j_tm (right_body_context sign side) (right_pointwise_template sign side)
    (eqm (v 5) (gen R 0) (chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2))
      (lft R (vs 0 6) 0))).
Proof.
  intro R.
  apply (derivable_registry_extension [] Σ). clear Σ.
  assert (checked : definitions_ok []) by now constructor.
  pose proof (chi_m_change_generic sign side) as change_m.
  set (Γ := right_body_context sign side).
  set (W := v 5). set (t := v 4). set (z := v 3).
  set (m' := pointwise_m sign side). set (k' := pointwise_k sign side). set (r' := pointwise_r sign side).
  set (d := pointwise_transported sign side).
  set (P := chi_into_right sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2)).
  set (Q := right_canonical sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m').
  set (U := lft R [d; v 1; m'; z; t; W] 0).
  set (H := lft R (vs 0 6) 0).
  set (ρ := m_change sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2) m' (v 1) (v 0) (pointwise_delta sign side)).
  change (derivable [] (j_tm Γ ρ (eqm W (gen R 0) H U))) in change_m.
  pose proof (term_context _ _ _ _ change_m) as ctx.
  destruct (right_body_variable_fields sign side) as (E_typed & X_typed & p_typed & T_typed & u_typed & t_typed & z_typed & W_typed).
  assert (m_eq : derivable [] (j_ty Γ (eqm W (gen R 0) H U))).
  { unfold ρ, m_change in change_m. apply term_derivation_iff in change_m as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ m_eq) as (map_formed & H_typed & U_typed & _).
  destruct (Logic.proj1 (maps_formation_iff [] Γ [W] (gen R 0)) map_formed) as (_ & R_typed & _).
  assert (m_typed : derivable [] (j_tm Γ (v 2) (arrv sign side W (v 10) (thenm W (v 7) (v 10) t (v 6)) z))).
  { eapply (run_at_sound [] 40 65 Γ _ ctx). destruct sign, side; vm_compute; reflexivity. }
  pose proof (chi_into_right_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z (v 2)
    checked E_typed X_typed p_typed T_typed u_typed W_typed t_typed z_typed m_typed) as P_typed.
  cbv zeta in P_typed. fold P R in P_typed.
  assert (P_args : derivable [] (j_args Γ [r'; k'; m'; z; t; W] (sg_ctx (entries R)))).
  { change (derivable [] (j_tm Γ (lft R [r'; k'; m'; z; t; W] 0) (mapT W (gen R 0)))) in P_typed.
    apply term_derivation_iff in P_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  assert (U_args : derivable [] (j_args Γ [d; v 1; m'; z; t; W] (sg_ctx (entries R)))).
  { unfold U in U_typed. apply term_derivation_iff in U_typed as (ps & row & premises).
    destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args). exact args. }
  pose proof (right_normalization_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' k' r'
    checked E_typed X_typed p_typed T_typed u_typed P_args) as from_P.
  pose proof (right_normalization_typed [] Γ sign side (v 10) (v 9) (v 8) (v 7) (v 6) W t z m' (v 1) d
    checked E_typed X_typed p_typed T_typed u_typed U_args) as from_U.
  assert (P_eq : derivable [] (j_ty Γ (eqm W (gen R 0) P Q))).
  { unfold right_normalization, ChiRightKNormalization.normalize_right_point in from_P.
    apply term_derivation_iff in from_P as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ P_eq) as [_ Q_typed].
  unfold right_pointwise_template. cbv zeta. fold Γ R W t z m' k' r' d P Q U H ρ.
  exact (chain_map_zigzag_typed [] Γ W (gen R 0) P Q U H _ _ _ W_typed R_typed P_typed Q_typed U_typed H_typed
    from_P from_U change_m).
Qed.
End ChiRightPointwise.
