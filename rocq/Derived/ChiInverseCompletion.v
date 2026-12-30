(* Turn the two map comparisons into the inverse pair required by Fib. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import LiftCarrierFormation Presupposition ResidualFormation TermFormation.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityMaps ChiLeftInverse ChiSourceChange
  FibrationCommaTyping GroupoidFibrationData InvertibleUnaryLift.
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
