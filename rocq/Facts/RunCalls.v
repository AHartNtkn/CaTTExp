(* Premise order and context-cache calls in the fuel-bounded checker. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality.

Definition all_fine_reaches (f : judgment -> result_) (P : judgment) (ps : list judgment) : Prop :=
  exists before after, ps = before ++ P :: after /\ all_fine f before = fine.

Lemma all_fine_after_prefix f before rest :
  all_fine f before = fine -> all_fine f (before ++ rest) = all_fine f rest.
Proof.
  induction before as [|P before IH]; cbn [app all_fine]; [reflexivity|].
  destruct (f P); try discriminate. now intros accepted; apply IH.
Qed.

Lemma all_fine_reaches_cons f P Q ps :
  all_fine_reaches f P (Q :: ps) <->
    P = Q \/ (f Q = fine /\ all_fine_reaches f P ps).
Proof.
  split.
  - intros ([|J before] & after & order & accepted).
    + cbn [app] in order. injection order as <- _. now left.
    + cbn [app] in order. injection order as <- tail.
      cbn [all_fine] in accepted. destruct (f Q) eqn:head; try discriminate.
      right. split; [reflexivity|]. now exists before, after.
  - intros [->|[accepted (before & after & -> & earlier)]].
    + now exists [], ps.
    + exists (Q :: before), after. split; [reflexivity|].
      cbn [all_fine]. now rewrite accepted.
Qed.

Lemma all_fine_reaches_member f P ps : all_fine_reaches f P ps -> In P ps.
Proof.
  intros (before & after & -> & _). apply in_or_app. now right; left.
Qed.

(* The function supplied to all_fine by the term branch of run_at. A type
   premise first checks its context, then uses that context as the cache. *)
Definition run_term_premise Σ side_fuel fuel known (J : judgment) :=
  match J with
  | j_ty Δ _ => match run_at Σ side_fuel fuel known (j_ctx Δ) with
    | fine => run_at Σ side_fuel fuel Δ J | failed => failed end
  | _ => run_at Σ side_fuel fuel known J
  end.

Lemma run_at_term_premises Σ side_fuel fuel known Γ t A ps :
  rule_tm Σ Γ t = Some (ps, A) ->
  run_at Σ side_fuel (S fuel) known (j_tm Γ t A) =
    all_fine (run_term_premise Σ side_fuel fuel known) ps.
Proof.
  intros row. cbn [run_at run_rows checker_row side_result_at]. rewrite row.
  rewrite (Logic.proj2 (eqty_eq A A) eq_refl). reflexivity.
Qed.

Lemma reached_term_premise_result Σ side_fuel fuel known Γ t A ps P :
  rule_tm Σ Γ t = Some (ps, A) ->
  all_fine_reaches (run_term_premise Σ side_fuel fuel known) P ps ->
  exists after,
    run_at Σ side_fuel (S fuel) known (j_tm Γ t A) =
    match run_term_premise Σ side_fuel fuel known P with
    | fine => all_fine (run_term_premise Σ side_fuel fuel known) after
    | failed => failed
    end.
Proof.
  intros row (before & after & order & accepted).
  exists after. rewrite (run_at_term_premises _ _ _ _ _ _ _ _ row), order.
  now rewrite all_fine_after_prefix by exact accepted.
Qed.

Local Definition term_premise_call Σ side_fuel fuel known P J : Prop :=
  match J with
  | j_ty Δ _ => P = j_ctx Δ \/ (run_at Σ side_fuel fuel known (j_ctx Δ) = fine /\ P = J)
  | _ => P = J
  end.

(* The context loop visits declaration types at strictly shorter suffixes.
   It checks a declaration only after its suffix succeeds at this depth. *)
Local Fixpoint context_calls_at Σ side_fuel fuel known (Γ : list ty) P : Prop :=
  if ctx_eqb Γ known then False else
  match Γ with
  | [] => False
  | A :: Δ => context_calls_at Σ side_fuel fuel known Δ P \/
      (run_at Σ side_fuel (S fuel) known (j_ctx Δ) = fine /\ P = j_ty Δ A)
  end.

Lemma run_at_natural_premises Σ side_fuel fuel known Γ P C D ps :
  natural_premises_at side_fuel Γ P C D = Some ps ->
  run_at Σ side_fuel (S fuel) known (j_natural Γ P C D) =
    all_fine (run_at Σ side_fuel fuel known) ps.
Proof. intro row. cbn [run_at run_rows checker_row side_result_at]. now rewrite row. Qed.

Definition checker_calls_at Σ side_fuel fuel known (P J : judgment) : Prop :=
  match J with
  | j_ctx Γ => context_calls_at Σ side_fuel fuel known Γ P
  | j_ty _ _ | j_sub _ _ _ =>
      exists ps, rule Σ J ps /\ all_fine_reaches (run_at Σ side_fuel fuel known) P ps
  | j_args Γ s Δ =>
      exists ps, subst_ok Γ s Δ = Some ps /\ all_fine_reaches (run_at Σ side_fuel fuel known) P ps
  | j_tm Γ t A =>
      exists ps premise, rule_tm Σ Γ t = Some (ps, A) /\
        all_fine_reaches (run_term_premise Σ side_fuel fuel known) premise ps /\
        term_premise_call Σ side_fuel fuel known P premise
  | j_natural Γ R C D =>
      exists ps, natural_premises_at side_fuel Γ R C D = Some ps /\
        all_fine_reaches (run_at Σ side_fuel fuel known) P ps
  | j_side _ => False
  end.

Lemma leading_term_side_check_reached Σ side_fuel fuel known Γ t A s ps :
  rule_tm Σ Γ t = Some (j_side s :: ps, A) ->
  checker_calls_at Σ side_fuel fuel known (j_side s) (j_tm Γ t A).
Proof.
  intro row. exists (j_side s :: ps), (j_side s). repeat split; [exact row|].
  now exists [], ps.
Qed.
