(* The two cone comparisons of the ordinary binary product. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation CompleteSubstitution ConePartsSubstitution ConeSubstitution
  PasteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Definition product_leg (first : bool) A B := gen (times_sg A B) (if first then 1 else 2).

Definition pairing_arguments A B W a b :=
  let f := thenm W A top a (bang A) in
  let g := thenm W B top b (bang B) in
  let H := last_gap (view (maps [W] top)) in
  [arrow_of H f g (top_eq W f g); b; a; W].

Definition product_pairing_beta (first : bool) A B W a b :=
  cone_beta (times_sg A B) (pairing_arguments A B W a b) (if first then 1 else 2).

Local Definition pair_context :=
  [maps [var 1] (var 2); maps [var 0] (var 2); star; star; star].

Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma product_leg_template (first : bool) :
  let A := var 1 in let B := var 0 in
  derivable [] (j_tm [star; star] (product_leg first A B) (maps [times A B] (if first then A else B))).
Proof.
  destruct first; cbn zeta; apply (run_sound [] 30 [] _ empty_ctx); vm_compute; reflexivity.
Qed.

Local Lemma product_pairing_beta_template (first : bool) :
  let A := var 4 in let B := var 3 in let W := var 2 in let a := var 1 in let b := var 0 in
  let X := if first then A else B in let p := if first then a else b in
  derivable [] (j_tm pair_context (product_pairing_beta first A B W a b)
    (eqT (maps [W] X) (thenm W (times A B) X (pairing A B W a b) (product_leg first A B)) p)).
Proof.
  destruct first; cbn zeta; apply (run_sound [] 45 [] _ empty_ctx); vm_compute; reflexivity.
Qed.

Lemma product_leg_substitution f first A B :
  sub f (product_leg first A B) = product_leg first (sub f A) (sub f B).
Proof.
  unfold product_leg.
  change (gen (sub_sg f (times_sg A B)) (if first then 1 else 2) =
    gen (times_sg (sub f A) (sub f B)) (if first then 1 else 2)).
  now rewrite times_signature_substitution.
Qed.

Local Lemma product_cone_beta_substitution f A B r b a W (first : bool) :
  let P := times_sg A B in let i := if first then 1 else 2 in
  sub f (cone_beta P [r; b; a; W] i) =
    cone_beta (sub_sg f P) (sub_args f [r; b; a; W]) i.
Proof.
  cbn zeta. destruct first.
  - pose proof (cone_beta_selected_substitution f Last
      (firstn 2 (entries (times_sg A B))) [r; b] []
      (maps [var 0] (wk 1 A)) (wk 1 A) a [W]
      eq_refl ltac:(constructor) eq_refl ltac:(repeat constructor) ltac:(repeat constructor) eq_refl)
      as comparison.
    exact comparison.
  - pose proof (cone_beta_selected_substitution f Last
      (firstn 1 (entries (times_sg A B))) [r] [field (maps [var 0] (wk 1 A)) [Some 1]]
      (maps [var 1] (wk 2 B)) (wk 2 B) b [a; W]
      eq_refl ltac:(eapply (carrier_cone_field []); [constructor|reflexivity|apply Nat.le_0_l|apply Nat.le_0_l]) eq_refl ltac:(repeat constructor) ltac:(repeat constructor) eq_refl)
      as comparison.
    exact comparison.
Qed.

Local Lemma product_pairing_beta_substitution f first A B W a b :
  sub f (product_pairing_beta first A B W a b) =
  product_pairing_beta first (sub f A) (sub f B) (sub f W) (sub f a) (sub f b).
Proof.
  unfold product_pairing_beta at 1.
  unfold pairing_arguments at 1.
  rewrite (product_cone_beta_substitution f A B _ b a W first).
  fold (pairing_arguments A B W a b).
  rewrite times_signature_substitution.
  pose proof (pairing_substitution f A B W a b) as compared.
  change (lft (sub_sg f (times_sg A B)) (sub_args f (pairing_arguments A B W a b)) 0 =
    lft (times_sg (sub f A) (sub f B)) (pairing_arguments (sub f A) (sub f B) (sub f W) (sub f a) (sub f b)) 0) in compared.
  rewrite times_signature_substitution in compared.
  pose proof (f_equal (fun t => match t with lft _ args _ => args | _ => [] end) compared) as args.
  change (sub_args f (pairing_arguments A B W a b) =
    pairing_arguments (sub f A) (sub f B) (sub f W) (sub f a) (sub f b)) in args.
  now rewrite args.
Qed.

Theorem product_leg_typed Σ Γ (first : bool) A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (product_leg first A B) (maps [times A B] (if first then A else B))).
Proof.
  intros registry A_typed B_typed.
  pose proof (derivable_registry_extension [] Σ _ (product_leg_template first)) as template.
  assert (args : derivable Σ (j_sub Γ [B; A] [star; star])).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    do 2 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite product_leg_substitution in instance.
  destruct first.
  - change (derivable Σ (j_tm Γ (product_leg true A B)
      (maps [sub (at_ [B; A]) (times (var 1) (var 0))] A))) in instance.
    now rewrite times_substitution in instance.
  - change (derivable Σ (j_tm Γ (product_leg false A B)
      (maps [sub (at_ [B; A]) (times (var 1) (var 0))] B))) in instance.
    now rewrite times_substitution in instance.
Qed.

Theorem product_pairing_beta_typed Σ Γ (first : bool) A B W a b :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ a (maps [W] A)) ->
  derivable Σ (j_tm Γ b (maps [W] B)) ->
  let X := if first then A else B in let p := if first then a else b in
  derivable Σ (j_tm Γ (product_pairing_beta first A B W a b)
    (eqT (maps [W] X) (thenm W (times A B) X (pairing A B W a b) (product_leg first A B)) p)).
Proof.
  intros registry A_typed B_typed W_typed a_typed b_typed.
  pose proof (derivable_registry_extension [] Σ _ (product_pairing_beta_template first)) as template.
  assert (args : derivable Σ (j_sub Γ [b; a; W; B; A] pair_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ A_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite product_pairing_beta_substitution, subst_eqT, subst_thenm, times_substitution,
    pairing_substitution, product_leg_substitution in instance.
  destruct first; exact instance.
Qed.
