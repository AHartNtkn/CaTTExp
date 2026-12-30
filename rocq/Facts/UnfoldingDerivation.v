(* Extend the rule-local unfolding proofs to complete derivations. *)
From CaTTExp.Kernel Require Import Judgments Rules Unfolding.
From CaTTExp.Facts Require Import Presupposition UnfoldingArrowRows UnfoldingBuilders UnfoldingCell
  UnfoldingComposite UnfoldingContractionRows UnfoldingHom UnfoldingNaturalData UnfoldingPlacement
  UnfoldingResidual UnfoldingRules.

(* Opaque unfolding in the object and higher-cell inverse rows. *)

Section Inverse.
Context (h : nat) (body : tm).
Local Abbreviation U := (unfold_tm h body).
Local Abbreviation T := (unfold_ty h body).
Local Abbreviation H' := (unfold_hom h body).
Local Abbreviation J' := (unfold_judgment h body).
Local Abbreviation Ctx := (unfold_ctx h body).

Local Definition inverse_triangle H x y t u :=
  eq_ (with_face H To x x)
    (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u)))
    (idt H x).

Local Lemma unfold_inverse_triangle H x y t u :
  T (inverse_triangle H x y t u) = inverse_triangle (H' H) (U x) (U y) (U t) (U u).
Proof.
  unfold inverse_triangle. rewrite unfold_eq, unfold_idt, unfold_with_face.
  pose proof (f_equal term (unfold_seqc h body (Cel (with_face H To x y) t)
    (Cel (with_face H To y x) u))) as composition.
  change (U (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u))) =
    term (seqc (Cel (H' (with_face H To x y)) (U t)) (Cel (H' (with_face H To y x)) (U u)))) in composition.
  rewrite !unfold_with_face in composition.
  now rewrite composition.
Qed.

Local Lemma unfold_higher_inverse_premises Γ g A x y t s s' l r :
  map J'
    [j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y);
     j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
     j_tm Γ l (inverse_triangle (inverse_hom g A) y x s t);
     j_tm Γ r (inverse_triangle (inverse_hom g A) x y t s')] =
    [j_ty (Ctx Γ) (cell To g (T A) (U x) (U y));
     j_tm (Ctx Γ) (U t) (cell To g (T A) (U x) (U y));
     j_tm (Ctx Γ) (U s) (cell To g (T A) (U y) (U x));
     j_tm (Ctx Γ) (U s') (cell To g (T A) (U y) (U x));
     j_tm (Ctx Γ) (U l) (inverse_triangle (inverse_hom g (T A)) (U y) (U x) (U s) (U t));
     j_tm (Ctx Γ) (U r) (inverse_triangle (inverse_hom g (T A)) (U x) (U y) (U t) (U s'))].
Proof. cbn [map unfold_judgment]. now rewrite !unfold_inverse_triangle, !unfold_inverse_hom. Qed.

Local Lemma unfold_higher_inverse_result g A x y t s s' l r :
  T (cell Eq g (cell To g A x y)
    (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r)) t) =
  cell Eq g (cell To g (T A) (U x) (U y))
    (arrow_of (inverse_hom g (T A)) (U x) (U y)
      (inv false g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r))) (U t).
Proof.
  change (cell Eq g (cell To g (T A) (U x) (U y))
    (U (arrow_of (inverse_hom g A) x y (inv false g A x y t s s' l r))) (U t) =
    cell Eq g (cell To g (T A) (U x) (U y))
      (arrow_of (inverse_hom g (T A)) (U x) (U y)
        (inv false g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r))) (U t)).
  now rewrite unfold_arrow_of, unfold_inverse_hom.
Qed.

Local Definition higher_inverse_row Γ (b : bool) g A x y t s s' l r :=
  let H := inverse_hom g A in
  ([j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y);
     j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
     j_tm Γ l (inverse_triangle H y x s t); j_tm Γ r (inverse_triangle H x y t s')],
   if b then cell Eq g (cell To g A x y) (arrow_of H x y (inv false g A x y t s s' l r)) t
   else cell Eq g A x y).

Local Lemma inverse_row_is_higher Σ Γ b g A x y t s s' l r :
  A <> star -> rule_tm Σ Γ (inv b g A x y t s s' l r) =
    Some (higher_inverse_row Γ b g A x y t s s' l r).
Proof. destruct A; [contradiction|reflexivity|reflexivity]. Qed.

Local Lemma unfold_inverse_row_higher Σ Σ' Γ b g A x y t s s' l r B ps :
  A <> star -> rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (inv b g A x y t s s' l r)) = Some (map J' ps, T B).
Proof.
  intros higher row. rewrite inverse_row_is_higher in row by exact higher.
  assert (translated : T A <> star) by (destruct A; [exact higher|discriminate|discriminate]).
  change (rule_tm Σ' (Ctx Γ) (inv b g (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r)) =
    Some (map J' ps, T B)).
  rewrite inverse_row_is_higher by exact translated.
  apply (f_equal (fun r => option_map (fun '(qs, C) => (map J' qs, T C)) r)) in row.
  cbn [option_map] in row. rewrite <- row. clear row translated higher. unfold higher_inverse_row.
  cbn [option_map]. apply (f_equal Some), (f_equal2 (@Datatypes.pair (list judgment) ty)).
  - symmetry. apply unfold_higher_inverse_premises.
  - destruct b; [symmetry; apply unfold_higher_inverse_result|reflexivity].
Qed.

Theorem unfold_inverse_row Σ Σ' Γ b g A x y t s s' l r B ps :
  rule_tm Σ Γ (inv b g A x y t s s' l r) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (inv b g A x y t s s' l r)) = Some (map J' ps, T B).
Proof.
  destruct A; try solve [apply (unfold_inverse_row_higher Σ Σ'); discriminate].
  intro row. change (rule_tm Σ' (Ctx Γ) (inv b g star (U x) (U y) (U t) (U s) (U s') (U l) (U r)) =
    Some (map J' ps, T B)).
  destruct b; cbn [rule_tm] in row |- *; injection row as <- <-.
  all: cbn [map unfold_judgment]; now rewrite !unfold_eqT, ?unfold_cong_T, !unfold_thenm, !unfold_id_ob.
Qed.
End Inverse.

Section Derivation.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

(* The remaining rows and contractions use data computed from signatures. *)
Definition unfolding_indexed_rows : Prop :=
  forall Σ Σ' Γ t A ps,
    (match t with gen _ _ | lft _ _ _ => True | _ => False end) ->
    rule_tm Σ Γ t = Some (ps, A) ->
    rule_tm Σ' (Ctx Γ) (U t) = Some (map J' ps, T A).

Definition unfolding_remaining_contractions : Prop :=
  forall Γ E,
    (match E with eLift _ _ | eMor _ _ => True | _ => False end) ->
    contraction_computation_unfolds h b Γ E.

Lemma unfold_side_rule Σ s :
  (forall P, first_or_last P -> first_or_last (unfold_sg h b P)) ->
  (forall P, any_signature P -> any_signature (unfold_sg h b P)) ->
  side_holds s -> derivable Σ (J' (j_side s)).
Proof.
  intros first_last any valid. cbn [unfold_judgment].
  eapply derive; [apply r_side|constructor].
  destruct s; cbn [unfold_side] in *.
  - now apply unfold_gap.
  - now apply unfold_coherent.
  - now apply unfold_cells.
  - now apply unfold_maps.
  - now apply first_last.
  - now apply any.
Qed.

Lemma unfold_natural_rule Σ Γ P C D :
  displayed_natural (unfold_sg h b P) (T C) (unfold_natural_data h b D) ->
  natural_data_ok (Ctx Γ) (unfold_natural_data h b D) = map J' (natural_data_ok Γ D) ->
  unfolded_rule_premises h b Σ (natural_data_ok Γ D) ->
  derivable Σ (J' (j_natural Γ P C D)).
Proof.
  intros displayed premises_agree premises. cbn [unfold_judgment].
  eapply derive; [exact (r_natural Σ _ _ _ _ displayed)|].
  rewrite premises_agree. now apply Forall_map.
Qed.

Theorem unfold_derivable_from_rows Σ Σ' :
  not_var b -> 1 <= h -> definitions_ok Σ' -> unfolding_symbol_action h b Σ Σ' ->
  unfolding_indexed_rows -> unfolding_remaining_contractions ->
  forall J, derivable Σ J -> derivable Σ' (J' J).
Proof.
  intros nonvariable cutoff checked symbols indexed contraction_data.
  pose proof (unfold_first_or_last h b nonvariable cutoff) as first_last.
  pose proof (unfold_any_signature h b nonvariable cutoff) as any.
  pose proof (unfold_displayed_natural_from_placement h b
    (fun vis t => unfold_cov h b nonvariable cutoff vis [] None t)
    (fun vis w => unfold_star_term h b nonvariable cutoff vis [] None w)) as displayed.
  assert (contracts : forall Γ E, contraction_computation_unfolds h b Γ E).
  { intros Γ E. destruct E; try solve [apply unfold_point_contraction | apply unfold_residual_contraction | apply unfold_arrow_contraction].
    all: now apply contraction_data. }
  apply derivable_induction. intros J ps row _ premises.
  pose proof row as original.
  destruct row; try solve [eapply unfold_ordinary_rule; [exact original|exact I|exact premises]].
  - apply rule_tm_iff in H.
    destruct t; try solve [eapply unfold_variable_rule; eassumption |
      eapply unfold_coherence_rule; eassumption | eapply unfold_operation_rule; eassumption].
    all: apply term_derivation_iff; exists (map J' ps); split; [|now apply Forall_map].
    + eapply (unfold_con_row h b Σ Σ'); [apply contracts|exact H].
    + eapply (unfold_conb_row h b Σ Σ'); [apply contracts|exact H].
    + now eapply (unfold_inverse_row h b Σ Σ').
    + eapply (indexed Σ Σ'); [exact I|exact H].
    + eapply (indexed Σ Σ'); [exact I|exact H].
    + now eapply (unfold_arrow_row h b Σ Σ').
    + now eapply (unfold_residual_row h b Σ Σ').
  - exact (unfold_side_rule Σ' s first_last any H).
  - eapply unfold_natural_rule; [now apply displayed|apply unfold_natural_data_ok|exact premises].
Qed.
End Derivation.
