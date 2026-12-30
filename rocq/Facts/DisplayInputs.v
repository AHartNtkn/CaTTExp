(* Typed displays of the inputs of telescope and term constructors. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Displays Judgments.
From CaTTExp.Facts Require Import DisplayBoundaries JudgmentPresentations Presupposition RenamingInduction SubstitutionJudgment.

Local Lemma contraction_premises_only K K' :
  Some K = Some K' -> premises K = premises K'.
Proof. intro row. exact (f_equal (fun r => match r with Some K => premises K | None => [] end) row). Qed.

Lemma telescope_displays_formed Σ Γ E T δ :
  telescope_contracts Σ Γ E T δ ->
  Forall (display_derivable Σ) (telescope_displays Γ E).
Proof.
  intros contracted. destruct contracted as [K eq premises].
  destruct E as [lf g A u|P s|P s|Xs Ys Z bs p q r|lf X Z Ws t];
    cbn [contracts_to] in eq.
  - apply contraction_premises_only in eq. rewrite <- eq in premises.
    cbn [Rules.premises telescope_displays] in *.
    rewrite !Forall_cons_iff in premises |- *. destruct premises as (base & term & _).
    exact (conj base (conj (typed_display _ _ _ _ term) (Forall_nil _))).
  - destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; try discriminate.
    all: apply contraction_premises_only in eq; rewrite <- eq in premises;
      cbn [Rules.premises telescope_displays] in *.
    all: apply Forall_inv_tail in premises as parts;
      change (Forall (derivable Σ) (sg_ok Γ P ++ ps)) in parts;
      apply Forall_app in parts as [signature arguments];
      rewrite !Forall_cons_iff; split.
    all: try solve [split; [exact (derivable_side_holds _ _ (Forall_inv premises))|exact signature]].
    all: split; [apply arguments_premises_iff; now exists ps | constructor].
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args; [|discriminate].
    apply contraction_premises_only in eq. rewrite <- eq in premises.
    cbn [Rules.premises telescope_displays] in *.
    apply Forall_inv_tail in premises as parts.
    change (Forall (derivable Σ) (sg_ok Γ P ++ ps)) in parts. apply Forall_app in parts as [signature arguments].
    rewrite !Forall_cons_iff. split.
    + split; [exact (derivable_side_holds _ _ (Forall_inv premises))|exact signature].
    + split; [apply arguments_premises_iff; now exists ps|constructor].
  - apply contraction_premises_only in eq. rewrite <- eq in premises.
    cbn [Rules.premises telescope_displays] in *. now apply checked_arrow_displays.
  - apply contraction_premises_only in eq. rewrite <- eq in premises.
    cbn [Rules.premises telescope_displays] in *. exact (checked_residual_displays Σ Γ lf X Z Ws t premises).
Qed.

Local Lemma contraction_displays_formed Σ Γ E C p args K :
  contracts_to Γ (motive_tel E) = Some K ->
  telescope_contracts Σ Γ (motive_tel E) (telescope K) (point_ K) ->
  derivable Σ (j_ty (telescope K ++ Γ) C) ->
  derivable Σ (motive_condition Γ K E C) ->
  derivable Σ (j_tm Γ p (C[^point_ K])) ->
  (forall s, args = Some s -> derivable Σ (j_args Γ s (telescope K))) ->
  Forall (display_derivable Σ) (contraction_displays Γ E C p args).
Proof.
  intros row contracted motive condition point arguments.
  unfold contraction_displays. rewrite row, !Forall_cons_iff.
  split; [now exists (telescope K), (point_ K)|].
  split; [exact (typed_display _ _ _ _ point)|].
  split; [exact motive|].
  apply Forall_app. split.
  - destruct E; [constructor|]. constructor; [exact condition|constructor].
  - destruct args as [s|]; constructor. apply (arguments s eq_refl). constructor.
Qed.

Local Lemma term_premises_only (ps qs : list judgment) (A B : ty) :
  Some (ps, A) = Some (qs, B) -> ps = qs.
Proof. intro row. exact (f_equal (fun r => match r with Some (ps, _) => ps | None => [] end) row). Qed.

Local Lemma inverse_data_displays Σ Γ t s s' l r A B B' L R :
  Forall (derivable Σ) [j_tm Γ t A; j_tm Γ s B; j_tm Γ s' B'; j_tm Γ l L; j_tm Γ r R] ->
  Forall (display_derivable Σ) (map (show_tm Γ) [t; s; s'; l; r]).
Proof.
  intro checked.
  do 5 (constructor; [exact (typed_display _ _ _ _ (Forall_inv checked))|];
    apply Forall_inv_tail in checked).
  constructor.
Qed.

Lemma term_displays_formed Σ Γ t A :
  derivable Σ (j_tm Γ t A) ->
  Forall (display_derivable Σ) (term_displays Σ Γ t).
Proof.
  intros typing. apply term_derivation_iff in typing as (ps & row & premises).
  destruct t as [i|D B s|h s|E C p s|E C p|b g B x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i].
  - constructor.
  - apply term_premises_only in row. subst ps. cbn [term_displays].
    constructor; [exact (Forall_inv premises)|].
    constructor; [exact (Forall_inv (Forall_inv_tail (Forall_inv_tail premises)))|constructor].
  - cbn [rule_tm term_displays] in *. destruct (symbol Σ h) as [[D B]|]; [|discriminate].
    apply term_premises_only in row. subst ps. constructor; [exact (Forall_inv premises)|constructor].
  - apply con_uses_telescope_contraction in row as (K & computed & iff).
    apply iff in premises as [telescope premises]. rewrite !Forall_cons_iff in premises.
    destruct premises as (motive & condition & point & arguments & _).
    eapply contraction_displays_formed; try eassumption. now intros args [= <-].
  - apply conb_uses_telescope_contraction in row as (K & computed & iff).
    apply iff in premises as [telescope premises]. rewrite !Forall_cons_iff in premises.
    destruct premises as (motive & condition & point & _).
    eapply contraction_displays_formed; try eassumption. discriminate.
  - cbn [rule_tm] in row. cbn [term_displays].
    change (Forall (display_derivable Σ) ([show_ty Γ B; show_tm Γ x; show_tm Γ y] ++
      map (show_tm Γ) [t; s; s'; l; r])).
    apply Forall_app.
    destruct B; apply term_premises_only in row; subst ps; split.
    + pose proof (Forall_inv premises) as formed.
      pose proof (map_displays _ _ _ _ formed) as objects.
      constructor.
      * eapply derive; [apply r_star|].
        constructor; [exact (type_context _ _ _ formed)|constructor].
      * constructor; [exact (Forall_inv (Forall_inv_tail objects))|].
        constructor; [exact (Forall_inv objects)|constructor].
    + exact (inverse_data_displays _ _ _ _ _ _ _ _ _ _ _ _
        (Forall_inv_tail (Forall_inv_tail premises))).
    + exact (cell_displays _ _ _ _ _ _ _ (Forall_inv premises)).
    + exact (inverse_data_displays _ _ _ _ _ _ _ _ _ _ _ _ (Forall_inv_tail premises)).
    + exact (cell_displays _ _ _ _ _ _ _ (Forall_inv premises)).
    + exact (inverse_data_displays _ _ _ _ _ _ _ _ _ _ _ _ (Forall_inv_tail premises)).
  - cbn [rule_tm term_displays] in *. destruct (i <? sg_size P); [|discriminate].
    apply term_premises_only in row. subst ps. constructor; [|constructor].
    split; [exact (derivable_side_holds _ _ (Forall_inv premises))|exact (Forall_inv_tail premises)].
  - cbn [rule_tm term_displays] in *. destruct (i <? sg_mor P); [|discriminate].
    destruct (dir_of P); apply term_premises_only in row; subst ps;
      apply Forall_inv_tail in premises as parts;
      change (Forall (derivable Σ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])) in parts;
      apply Forall_app in parts as [signature arguments].
    all: constructor; [split; [exact (derivable_side_holds _ _ (Forall_inv premises))|exact signature]|].
    all: constructor; [exact (Forall_inv arguments)|constructor].
  - cbn [rule_tm term_displays] in *. destruct (i <? 4); [|discriminate].
    apply term_premises_only in row. subst ps. now apply checked_arrow_displays.
  - cbn [rule_tm term_displays] in *. destruct (i <? 2); [|discriminate].
    apply term_premises_only in row. subst ps. exact (checked_residual_displays Σ Γ lf X Z Ws t premises).
Qed.
