(* The two comparisons give the exact groupoid fibration data. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Derived Require Import ChiConeStructures ChiIdentityMaps ChiInverseCompletion ChiRightAssembly
  ChiRightPointwise ChiRightSpecialization FibrationCommaTyping GroupoidFibrationData InvertibleUnaryLift.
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
