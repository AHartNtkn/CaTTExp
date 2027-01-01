From Stdlib Require List.
From CaTTExp.Kernel Require Judgments.
From CaTTExp.Kernel Require Notions.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Derived Require GroupoidUnaryArrow.
From CaTTExp.Derived Require InvertibleUnaryLift.
From Stdlib Require Lia.
From CaTTExp.Facts Require LiftCarrierFormation.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require ResidualFormation.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Derived Require ChiConeStructures.
From CaTTExp.Derived Require ChiIdentityMaps.
From CaTTExp.Derived Require ChiLeftInverse.
From CaTTExp.Derived Require ChiSourceChange.
From CaTTExp.Facts Require RecordedSignatureSyntax.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Derived Require ChiConeAction.
From CaTTExp.Derived Require ChiForwardNaturality.
From CaTTExp.Derived Require ChiRightLiftChanges.
From CaTTExp.Derived Require LastCarrierUnits.
From CaTTExp.Derived Require LastMapNaturality.
From CaTTExp.Derived Require ChiRightSpecialization.
From CaTTExp.Derived Require ChiRightPointwiseComparisons.

Module GroupoidFibrationData.
(* The first six Fib fields on the exact map into a groupoid. *)
Import List.
Import Judgments Notions.
Import ProductProjectionTyping.
Import FibrationCommaTyping GroupoidUnaryArrow InvertibleUnaryLift.
Import ListNotations.

Section LiftFields.
Context (sign : sign) (side : side) (E X p : tm).
Let T := comma sign side E X p.
Let W := T 0.
Let x := thenm W E X (T 1) p.

Definition groupoid_fibration_objects := T 1.
Definition groupoid_fibration_lift := identity_lift_arrow side W E groupoid_fibration_objects.
Definition groupoid_fibration_projection c :=
  identity_lift_projection sign W X x (T 2) (groupoid_lax_comma_inverse sign side E X p c).
Definition groupoid_fibration_over c c' :=
  identity_lift_face sign side E X p W groupoid_fibration_objects (T 2) (T 3)
    (groupoid_lax_comma_inverse sign side E X p c) (groupoid_lax_comma_inverse_comparison sign side E X p c c').
End LiftFields.

Theorem groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let a := groupoid_fibration_objects sign side E X p in let l := groupoid_fibration_lift sign side E X p in
  let o := groupoid_fibration_projection sign side E X p c in
  let over := groupoid_fibration_over sign side E X p c c' in
  Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 a o l over (var 0));
     j_tm Γ p (fib_ty sign side X E p 1 a o l over (var 0));
     j_tm Γ a (fib_ty sign side X E p 2 a o l over (var 0));
     j_tm Γ o (fib_ty sign side X E p 3 a o l over (var 0));
     j_tm Γ l (fib_ty sign side X E p 4 a o l over (var 0));
     j_tm Γ over (fib_ty sign side X E p 5 a o l over (var 0))].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed a l o over.
  set (T := comma sign side E X p).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (T_typed & a_typed & b_typed & phi_typed).
  destruct (groupoid_lax_comma_arrow_invertible_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed) as [e_typed h_typed].
  set (e := groupoid_lax_comma_inverse sign side E X p c).
  set (h := groupoid_lax_comma_inverse_comparison sign side E X p c c').
  set (x := thenm (T 0) E X a p).
  assert (x_typed : derivable Σ (j_tm Γ x (mapT (T 0) X)))
    by exact (thenm_typed _ _ _ _ _ _ _ T_typed E_typed X_typed a_typed p_typed).
  assert (o_typed : derivable Σ (j_tm Γ o (eqm (T 0) X x (T 2)))).
  { exact (identity_lift_projection_typed Σ Γ sign (T 0) X x (T 2) e T_typed X_typed x_typed b_typed e_typed). }
  assert (l_typed : derivable Σ (j_tm Γ l (arrv sign side (T 0) E a a))).
  { destruct sign; exact (identity_lift_arrow_typed Σ Γ side (T 0) E a T_typed E_typed a_typed). }
  assert (over_typed : derivable Σ (j_tm Γ over (identity_lift_face_type sign side E X p (T 0) a (T 2) (T 3) e))).
  { exact (identity_lift_face_typed Σ Γ sign side E X p (T 0) a (T 2) (T 3) e h E_typed X_typed T_typed p_typed a_typed b_typed phi_typed e_typed h_typed). }
  repeat constructor; assumption.
Qed.

Corollary groupoid_identity_lift_data Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let a := T 1 in
  let l := identity_lift_arrow side (T 0) E a in
  exists o over, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 a o l over (var 0));
     j_tm Γ p (fib_ty sign side X E p 1 a o l over (var 0));
     j_tm Γ a (fib_ty sign side X E p 2 a o l over (var 0));
     j_tm Γ o (fib_ty sign side X E p 3 a o l over (var 0));
     j_tm Γ l (fib_ty sign side X E p 4 a o l over (var 0));
     j_tm Γ over (fib_ty sign side X E p 5 a o l over (var 0))].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T a l.
  exists (groupoid_fibration_projection sign side E X p c), (groupoid_fibration_over sign side E X p c c').
  exact (groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' checked E_typed X_typed
    p_typed c_typed c'_typed).
Qed.
End GroupoidFibrationData.

Module ChiInverseCompletion.
(* Turn the two map comparisons into the inverse pair required by Fib. *)
Import List Lia.
Import Judgments Notions.
Import LiftCarrierFormation Presupposition ResidualFormation TermFormation.
Import ChiConeStructures ChiIdentityMaps ChiLeftInverse ChiSourceChange FibrationCommaTyping InvertibleUnaryLift.
Import GroupoidFibrationData.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_inverse_part b sign side E X p T u right :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let χ := identity_chi sign side E X p T u in let back := identity_chi_reverse sign side E X p T u in
  inv b 0 star (gen L 0) (gen R 0) χ back back right (chi_identity_left_inverse sign side E X p T u).

Theorem identity_chi_inverse_from_right Σ Γ sign side E X p T u right :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let a := identity_lift_arrow side T E u in
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let χ := identity_chi sign side E X p T u in let back := identity_chi_reverse sign side E X p T u in
  derivable Σ (j_tm Γ right
    (eqm (gen R 0) (gen R 0) (thenm (gen R 0) (gen L 0) (gen R 0) back χ) (id_ob (gen R 0)))) ->
  derivable Σ (j_tm Γ (chi_inverse_part false sign side E X p T u right) (cart1 sign side E X p T u u a)) /\
  derivable Σ (j_tm Γ (chi_inverse_part true sign side E X p T u right)
    (cart2 sign side E X p T u u a (chi_inverse_part false sign side E X p T u right))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed a L R χ back right_typed.
  pose proof (identity_lift_arrow_typed Σ Γ side T E u T_typed E_typed u_typed) as arrow.
  assert (a_typed : derivable Σ (j_tm Γ a (arrv sign side T E u u))) by now destruct sign.
  pose proof (chi_map_typed Σ Γ sign side E X p T u u a checked E_typed X_typed p_typed
    T_typed u_typed u_typed a_typed) as chi_typed.
  pose proof (identity_chi_reverse_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as back_typed.
  pose proof (chi_identity_left_inverse_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as left_typed.
  destruct (lax_comma_generators_typed Σ Γ sign side T E u checked T_typed E_typed u_typed) as [L_typed _].
  change (derivable Σ (j_tm Γ (gen L 0) star)) in L_typed.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as points.
  assert (R_typed : derivable Σ (j_tm Γ (gen R 0) star)).
  { assert (η : Sg Last (entries R) = R) by apply identity_chi_right_direction.
    rewrite η in points.
    assert (binding : nth_error (sg_ctx (entries R)) 5 = Some star).
    { unfold R. rewrite identity_chi_right_context.
      unfold identity_chi_left. now rewrite ChiSourceChange.left_chi_shape. }
    pose proof (typed_argument_at _ _ _ _ _ _ points binding) as point.
    assert (size : sg_size R = 6) by exact (Logic.proj1 (identity_chi_right_widths sign side E X p T u)).
    unfold gens in point. now rewrite size in point. }
  assert (map_formed : derivable Σ (j_ty Γ (mapT (gen L 0) (gen R 0)))).
  { apply maps_formation_iff. split; [exact (term_context _ _ _ _ R_typed)|]. split; [exact R_typed|now constructor]. }
  set (ps := [j_ty Γ (mapT (gen L 0) (gen R 0)); j_side (s_gap Eq 0 star);
    j_tm Γ χ (mapT (gen L 0) (gen R 0)); j_tm Γ back (mapT (gen R 0) (gen L 0));
    j_tm Γ back (mapT (gen R 0) (gen L 0));
    j_tm Γ right (eqm (gen R 0) (gen R 0) (thenm (gen R 0) (gen L 0) (gen R 0) back χ) (id_ob (gen R 0)));
    j_tm Γ (chi_identity_left_inverse sign side E X p T u)
      (eqm (gen L 0) (gen L 0) (thenm (gen L 0) (gen R 0) (gen L 0) χ back) (id_ob (gen L 0)))]).
  assert (premises : Forall (derivable Σ) ps).
  { unfold ps. constructor; [exact map_formed|]. constructor.
    - eapply derive; [apply r_side; split; [discriminate|now split]|constructor].
    - constructor; [exact chi_typed|]. constructor; [exact back_typed|].
      constructor; [exact back_typed|]. constructor; [exact right_typed|].
      constructor; [exact left_typed|constructor]. }
  split; eapply (derive Σ _ ps); [apply r_tm; reflexivity|exact premises|apply r_tm; reflexivity|exact premises].
Qed.

Theorem groupoid_fibration_from_chi_right Σ Γ sign side E X p c c' right :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow side W E u in
  let L := identity_chi_left sign side E W u in let R := identity_chi_right sign side E X p W u in
  derivable Σ (j_tm Γ right (eqm (gen R 0) (gen R 0)
    (thenm (gen R 0) (gen L 0) (gen R 0)
      (identity_chi_reverse sign side E X p W u) (identity_chi sign side E X p W u))
    (id_ob (gen R 0)))) ->
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign side X E p 7 u o l over invχ)].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T W u l L R right_typed.
  destruct (groupoid_identity_lift_data Σ Γ sign side E X p c c' checked E_typed X_typed p_typed c_typed c'_typed)
    as (o & over & data).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & u_typed & _).
  destruct (identity_chi_inverse_from_right Σ Γ sign side E X p W u right checked E_typed X_typed
    p_typed W_typed u_typed right_typed) as [inv_typed cmp_typed].
  exists o, over, (chi_inverse_part false sign side E X p W u right),
    (chi_inverse_part true sign side E X p W u right).
  apply Forall_app with (l1 :=
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over (v 0));
     j_tm Γ p (fib_ty sign side X E p 1 u o l over (v 0));
     j_tm Γ u (fib_ty sign side X E p 2 u o l over (v 0));
     j_tm Γ o (fib_ty sign side X E p 3 u o l over (v 0));
     j_tm Γ l (fib_ty sign side X E p 4 u o l over (v 0));
     j_tm Γ over (fib_ty sign side X E p 5 u o l over (v 0))]).
  split; [exact data|]. now repeat constructor.
Qed.
End ChiInverseCompletion.

Module ChiRightAssembly.
(* The right inverse comparison for χ at an identity lift. *)
Import List.
Import Judgments.
Import LiftCarrierFormation Presupposition ProductProjectionTyping RecordedSignatureSyntax SubstitutionJudgment TermFormation.
Import ChiConeAction ChiConeStructures ChiForwardNaturality ChiIdentityMaps ChiLeftInverse ChiRightLiftChanges LastCarrierUnits LastMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition right_fields R := firstn 5 (entries R).
Local Lemma right_carrier_shape sign side E X p T u :
  let R := identity_chi_right sign side E X p T u in Sg Last (right_fields R ++ [carrier]) = R.
Proof. unfold right_fields; destruct sign, side; reflexivity. Qed.

Definition chi_identity_right_comparison sign side E X p T u pointwise :=
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  chain_three_maps B B composite (chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3))
    (lft R (gens R) 0) (id_ob B) (back_then_chi_naturality sign side E X p T u) pointwise
    (last_first_carrier_unit (right_fields R)).

Theorem chi_identity_right_comparison_typed Σ Γ sign side E X p T u pointwise :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  let B := gen R 0 in
  let composite := thenm B (gen L 0) B (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u) in
  let cone_image := chi_into_right sign side E X p T u B (gen R 1) (gen R 2) (gen R 3) in
  derivable Σ (j_tm Γ pointwise (eqm B B cone_image (lft R (gens R) 0))) ->
  derivable Σ (j_tm Γ (chi_identity_right_comparison sign side E X p T u pointwise) (eqm B B composite (id_ob B))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R B composite cone_image typed_pointwise.
  destruct (identity_chi_right_structure Σ Γ sign side E X p T u checked E_typed X_typed p_typed T_typed u_typed)
    as [signature _].
  fold R in signature.
  assert (shape : Sg Last (right_fields R ++ [carrier]) = R) by apply right_carrier_shape.
  pose proof (generated_structure_typed Σ Γ Last (entries R) signature) as points.
  assert (eta : Sg Last (entries R) = R) by apply identity_chi_right_eta.
  rewrite eta in points.
  assert (binding : nth_error (sg_ctx (entries R)) 5 = Some star) by (unfold R; destruct sign, side; reflexivity).
  pose proof (typed_argument_at _ _ _ _ _ _ points binding) as B_typed.
  assert (g : gens R = [gen R 5; gen R 4; gen R 3; gen R 2; gen R 1; gen R 0]) by apply identity_chi_right_gens.
  rewrite g in B_typed. change (derivable Σ (j_tm Γ B star)) in B_typed.
  pose proof (last_first_carrier_lift_typed (right_fields R) Σ Γ (gens R)) as inferred_self.
  change (signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_args Γ (gens R) (sg_ctx (entries (Sg Last (right_fields R ++ [carrier]))))) ->
    derivable Σ (j_tm Γ (lft (Sg Last (right_fields R ++ [carrier])) (gens R) 0)
      (mapT (nth (total entry_size (right_fields R)) (gens R) (v 0)) (gen (Sg Last (right_fields R ++ [carrier])) 0))))
    in inferred_self.
  rewrite shape in inferred_self. specialize (inferred_self signature points).
  assert (width : total entry_size (right_fields R) = 5) by (unfold right_fields, R; destruct sign, side; reflexivity).
  assert (head : nth (total entry_size (right_fields R)) (gens R) (v 0) = B) by (rewrite width, g; reflexivity).
  rewrite head in inferred_self.
  change (derivable Σ (j_tm Γ (lft R (gens R) 0) (mapT B B))) in inferred_self.
  pose proof (last_first_carrier_unit_typed (right_fields R) Σ Γ checked) as unit.
  change (operation_entries (entries (Sg Last (right_fields R ++ [carrier]))) ->
    signature_over Σ Γ Last (entries (Sg Last (right_fields R ++ [carrier]))) ->
    derivable Σ (j_tm Γ (last_first_carrier_unit (right_fields R))
      (eqm (gen (Sg Last (right_fields R ++ [carrier])) 0) (gen (Sg Last (right_fields R ++ [carrier])) 0)
      (lft (Sg Last (right_fields R ++ [carrier])) (gens (Sg Last (right_fields R ++ [carrier]))) 0)
      (id_ob (gen (Sg Last (right_fields R ++ [carrier])) 0))))) in unit.
  rewrite shape in unit.
  specialize (unit (identity_chi_right_operations sign side E X p T u) signature).
  pose proof (back_then_chi_naturality_typed Σ Γ sign side E X p T u checked E_typed X_typed p_typed
    T_typed u_typed) as natural.
  cbv zeta in natural. fold R L B composite cone_image in natural.
  assert (formed : derivable Σ (j_ty Γ (eqm B B composite cone_image))).
  { unfold back_then_chi_naturality, chi_left_lift_naturality, natural_last_map in natural.
    apply term_derivation_iff in natural as (ps & row & premises).
    exact (contraction_rule_formation _ _ _ _ _ _ _ _ checked row premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [composite_typed image_typed].
  unfold chi_identity_right_comparison. cbv zeta. fold L R B composite cone_image.
  exact (chain_three_maps_typed Σ Γ B B composite cone_image (lft R (gens R) 0) (id_ob B) _ _ _
    B_typed B_typed composite_typed image_typed inferred_self (object_identity_typed Σ Γ B B_typed)
    natural typed_pointwise unit).
Qed.
End ChiRightAssembly.

Module GroupoidFibration.
(* The two comparisons give the exact groupoid fibration data. *)
Import List.
Import Judgments Notions.
Import ChiConeStructures ChiIdentityMaps ChiRightSpecialization FibrationCommaTyping InvertibleUnaryLift.
Import ChiRightPointwiseComparisons.
Import ChiInverseCompletion ChiRightAssembly ChiRightPointwise GroupoidFibrationData.
Import ListNotations.

Definition chi_identity_right_inverse sign side E X p T u :=
  let R := identity_chi_right sign side E X p T u in
  chi_identity_right_comparison sign side E X p T u
    (sub (at_ (gens R ++ [u; T; p; X; E])) (right_pointwise_template sign side)).

Theorem chi_identity_right_inverse_typed Σ Γ sign side E X p T u :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ u (mapT T E)) ->
  let L := identity_chi_left sign side E T u in let R := identity_chi_right sign side E X p T u in
  derivable Σ (j_tm Γ (chi_identity_right_inverse sign side E X p T u) (eqm (gen R 0) (gen R 0)
    (thenm (gen R 0) (gen L 0) (gen R 0) (identity_chi_reverse sign side E X p T u) (identity_chi sign side E X p T u))
    (id_ob (gen R 0)))).
Proof.
  intros checked E_typed X_typed p_typed T_typed u_typed L R.
  unfold chi_identity_right_inverse. cbv zeta. fold R.
  apply chi_identity_right_comparison_typed; try assumption.
  apply specialize_right_template; try assumption. apply right_pointwise_template_typed.
Qed.

Section FibrationFields.
Context (sign : sign) (side : side) (E X p : tm).
Let T := comma sign side E X p.
Let W := T 0.
Let u := groupoid_fibration_objects sign side E X p.
Let l := groupoid_fibration_lift sign side E X p.
Let right := chi_identity_right_inverse sign side E X p W u.

Definition groupoid_fibration_chi_inverse := chi_inverse_part false sign side E X p W u right.
Definition groupoid_fibration_chi_inverse_comparison := chi_inverse_part true sign side E X p W u right.

Definition groupoid_fibration_judgments Γ c c' :=
  let o := groupoid_fibration_projection sign side E X p c in
  let over := groupoid_fibration_over sign side E X p c c' in
  let invχ := groupoid_fibration_chi_inverse in
  [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
   j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
   j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
   j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
   j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
   j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
   j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
   j_tm Γ groupoid_fibration_chi_inverse_comparison (fib_ty sign side X E p 7 u o l over invχ)].
End FibrationFields.

Theorem groupoid_fibration_fields_typed Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  Forall (derivable Σ) (groupoid_fibration_judgments sign side E X p Γ c c').
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed.
  set (T := comma sign side E X p). set (W := T 0).
  set (u := groupoid_fibration_objects sign side E X p).
  destruct (lax_comma_generators_typed Σ Γ sign side E X p checked E_typed X_typed p_typed)
    as (W_typed & u_typed & _).
  pose proof (chi_identity_right_inverse_typed Σ Γ sign side E X p W u checked E_typed X_typed p_typed
    W_typed u_typed) as right_typed.
  destruct (identity_chi_inverse_from_right Σ Γ sign side E X p W u _ checked E_typed X_typed p_typed
    W_typed u_typed right_typed) as [inv_typed cmp_typed].
  pose proof (groupoid_identity_lift_data_typed Σ Γ sign side E X p c c' checked E_typed X_typed p_typed
    c_typed c'_typed) as first_fields.
  unfold groupoid_fibration_judgments. cbv zeta.
  apply Forall_app with (l1 := firstn 6 (groupoid_fibration_judgments sign side E X p Γ c c')).
  split; [exact first_fields|now repeat constructor].
Qed.

Corollary groupoid_fibration_after_fields_typed Σ Γ sign E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd 1 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd 1 1 X) c)) ->
  Forall (derivable Σ) (groupoid_fibration_judgments sign After E X p Γ c c').
Proof. exact (groupoid_fibration_fields_typed Σ Γ sign After E X p c c'). Qed.

Corollary groupoid_fibration_matching_gap Σ Γ sign side E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd (gap_at side) 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd (gap_at side) 1 X) c)) ->
  let T := comma sign side E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow side W E u in
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign side X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign side X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign side X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign side X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign side X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign side X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign side X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign side X E p 7 u o l over invχ)].
Proof.
  intros checked E_typed X_typed p_typed c_typed c'_typed T W u l.
  exists (groupoid_fibration_projection sign side E X p c), (groupoid_fibration_over sign side E X p c c'),
    (groupoid_fibration_chi_inverse sign side E X p), (groupoid_fibration_chi_inverse_comparison sign side E X p).
  exact (groupoid_fibration_fields_typed Σ Γ sign side E X p c c' checked E_typed X_typed p_typed
    c_typed c'_typed).
Qed.

Corollary groupoid_fibration_after Σ Γ sign E X p c c' :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ c (fst (grpd 1 1 X))) ->
  derivable Σ (j_tm Γ c' (snd (grpd 1 1 X) c)) ->
  let T := comma sign After E X p in let W := T 0 in let u := T 1 in
  let l := identity_lift_arrow After W E u in
  exists o over invχ cmp, Forall (derivable Σ)
    [j_tm Γ E (fib_ty sign After X E p 0 u o l over invχ);
     j_tm Γ p (fib_ty sign After X E p 1 u o l over invχ);
     j_tm Γ u (fib_ty sign After X E p 2 u o l over invχ);
     j_tm Γ o (fib_ty sign After X E p 3 u o l over invχ);
     j_tm Γ l (fib_ty sign After X E p 4 u o l over invχ);
     j_tm Γ over (fib_ty sign After X E p 5 u o l over invχ);
     j_tm Γ invχ (fib_ty sign After X E p 6 u o l over invχ);
     j_tm Γ cmp (fib_ty sign After X E p 7 u o l over invχ)].
Proof. exact (groupoid_fibration_matching_gap Σ Γ sign After E X p c c'). Qed.
End GroupoidFibration.
