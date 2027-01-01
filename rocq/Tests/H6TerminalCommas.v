(* H.6: the terminal commas over ⋆ have both a lift and a contraction at that lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Facts Require Import CheckedContractionReuse JudgmentPresentations
  KernelDecidable MorphismContractionComputation ResultTypeFormation SharedArgumentSubstitution.

Local Definition lift_point P s := lifts P s (sg_mor P).

Local Definition lift_point_subject Γ P s C p :=
  let point := lift_point P s in
  j_tm Γ (con (eLift P s) C p point) (C[^ point]).

(* At its canonical point a contraction obtains the final argument judgment
   from formation of the contraction inputs. Check the remaining premises
   with the existing staged checker. *)
Local Definition lift_point_checks Γ P s C p :=
  match compute_contraction Γ (eLift P s) with
  | None => false
  | Some K =>
      prepared_premises_b [] (premises K ++
        [j_ty (telescope K ++ Γ) C; condition K C;
         j_tm Γ p (shared_sub_ty (point_ K) C)])
  end.

Local Lemma lift_point_checks_sound Γ P s C p :
  lift_point_checks Γ P s C p = true ->
  derivable [] (lift_point_subject Γ P s C p).
Proof.
  unfold lift_point_checks. rewrite compute_contraction_eq.
  destruct (contracts_to Γ (eLift P s)) as [K|] eqn:computed; [|discriminate].
  intro checked. apply prepared_premises_sound in checked; [|exact no_definitions].
  rewrite shared_sub_ty_eq in checked.
  apply Forall_app in checked as [inputs remaining].
  assert (point : point_ K = lift_point P s).
  { cbn [contracts_to] in computed.
    destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); now inversion computed. }
  pose proof (telescope_formation [] Γ (eLift P s) (telescope K) (point_ K)
    no_definitions (telescope_contraction [] Γ (eLift P s) K computed inputs)) as [_ args].
  unfold lift_point_subject. rewrite <- point.
  apply term_derivation_iff.
  eexists. split.
  - cbn [rule_tm motive_tel]. now rewrite computed.
  - apply Forall_app. split; [exact inputs|].
    change (Forall (derivable []) ([j_ty (telescope K ++ Γ) C;
      condition K C; j_tm Γ p (C[^ point_ K])] ++ [j_args Γ (point_ K) (telescope K)])).
    apply Forall_app. split; [exact remaining | now constructor].
Qed.

(* Keep the ranked checker available to extraction. The VM regression
   reaches [fine] through the staged checks without opening this certificate. *)
Local Lemma lift_point_fallback Γ P s C p :
  { verdict : result_ | verdict = check_kernel [] (lift_point_subject Γ P s C p) }.
Proof. now exists (check_kernel [] (lift_point_subject Γ P s C p)). Qed.

Local Definition check_lift_point Γ P s C p :=
  if lift_point_checks Γ P s C p then fine else
  proj1_sig (lift_point_fallback Γ P s C p).

Local Lemma check_lift_point_exact Γ P s C p (_ : unit) :
  check_lift_point Γ P s C p = check_kernel [] (lift_point_subject Γ P s C p).
Proof.
  unfold check_lift_point.
  destruct lift_point_checks eqn:checked; [|apply proj2_sig].
  symmetry. apply kernel_fine_of_derivable; [exact no_definitions|].
  now apply lift_point_checks_sound.
Qed.

Local Definition terminal_context v s :=
  sub_ctx (at_ [id_ob top; top; top]) (firstn (fib_size - 2) (FC v s)) ++ FC v s.

Definition terminal_comma flip v s :=
  let X := var (2 * fib_size - 2) in
  let F := Fam v s (vs 0 (fib_size - 2) ++ [id_ob top; top]) in
  let G := fam v s (fib_size - 2) in
  star_comma_sg flip top X F None X G (Some 3).

Local Definition comma_tests flip v s :=
  let P := terminal_comma flip v s in
  let Γ := sg_ctx (entries P) ++ terminal_context v s in
  let Q := wk_sg (sg_size P) P in
  let σ := ids (sg_size Q) in
  let width := sg_mor Q in
  let T := maps [var (sg_size Q - 1)] (gen Q 0) in
  let h := lft Q σ 0 in
  let C := eqT (wk_ty width T) (wk width h) (var (width - 1)) in
  [J (j_tm Γ h T);
   fun _ => Check_corresponding_judgment (fun _ => [])
     (fun _ => lift_point_subject Γ Q σ C (reflT T h))
     (fun _ => check_lift_point Γ Q σ C (reflT T h))
     (check_lift_point_exact Γ Q σ C (reflT T h))].

Definition terminal_comma_tests (_ : unit) : list test :=
  comma_tests false Cocart After ++ comma_tests true Cart Before.
