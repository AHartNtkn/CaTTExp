(* Descent of the recursive calls reached by the checker. In particular,
   a signature tail can use the placement certified by its leading test. *)
From Stdlib Require Import Arith.Wf_nat.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality SideChecks TypingRuleRank GeneratedSignatureRank
  NaturalityRank PointContractionRuleRank ResidualContractionRuleRank ArrowContractionRuleRank
  CarrierContractionRuleRank.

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

Local Lemma reached_premise_decreases cost f P J ps :
  typing_rule_decreases cost J ps -> all_fine_reaches f P ps ->
  judgment_rank cost P < judgment_rank cost J.
Proof.
  unfold typing_rule_decreases. rewrite Forall_forall.
  intros decreases reached. apply decreases. now apply all_fine_reaches_member in reached.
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

Local Definition ranked_ordinary_telescope (E : tel) : Prop :=
  match E with
  | ePt _ _ _ _ | eArr _ _ _ _ _ _ _ | eRes _ _ _ _ _ => True
  | eLift P _ | eMor P _ => single_carrier_signature P = true
  end.

Local Definition ranked_contraction_motive (M : contraction_motive) : Prop :=
  match M with
  | ordinary_motive E => ranked_ordinary_telescope E
  | family_motive P _ _ _ _ _ => single_carrier_signature P = true
  end.

Definition ranked_checker_row (J : judgment) : Prop :=
  match J with
  | j_tm _ (con M _ _ _ | conb M _ _) _ => ranked_contraction_motive M
  | _ => True
  end.

Local Lemma single_carrier_signature_shape P :
  single_carrier_signature P = true -> exists d, P = Sg d [carrier].
Proof.
  destruct P as [d [|e [|e' es]]]; intro checked; try discriminate.
  destruct e; try discriminate. now exists d.
Qed.

Local Lemma ranked_contraction_decreases Σ cost M B p :
  ranked_contraction_motive M ->
  (forall args, term_typing_rule_decreases Σ cost (con M B p args)) /\
  term_typing_rule_decreases Σ cost (conb M B p).
Proof.
  destruct M as [E|P sigma sources variance F G]; cbn [ranked_contraction_motive].
  - destruct E; cbn [ranked_ordinary_telescope]; intros covered.
    + apply point_contraction_typing_rules_decrease.
    + destruct (single_carrier_signature_shape _ covered) as [d ->].
      apply carrier_lift_typing_rules_decrease.
    + destruct (single_carrier_signature_shape _ covered) as [d ->].
      exact (carrier_morphism_typing_rules_decrease Σ cost (ordinary_motive (eMor (Sg d [carrier]) s)) d s B p eq_refl).
    + apply arrow_contraction_typing_rules_decrease.
    + apply residual_contraction_typing_rules_decrease.
  - intros covered. destruct (single_carrier_signature_shape _ covered) as [d ->].
    exact (carrier_morphism_typing_rules_decrease Σ cost
      (family_motive (Sg d [carrier]) sigma sources variance F G) d sigma B p eq_refl).
Qed.

(* The child fuel and context cache are witnesses for a call. Descent
   holds even if those witnesses are chosen anew at each edge. *)
Definition guarded_checker_premise Σ P J : Prop :=
  ranked_checker_row J /\ exists side_fuel fuel known, checker_calls_at Σ side_fuel fuel known P J.

Local Lemma context_calls_at_decrease Σ cost side_fuel fuel known Γ P :
  context_calls_at Σ side_fuel fuel known Γ P ->
  judgment_rank cost P < judgment_rank cost (j_ctx Γ).
Proof.
  induction Γ as [|A Γ IH]; cbn [context_calls_at]; destruct (ctx_eqb _ known); try contradiction.
  intros [earlier|[_ ->]].
  - specialize (IH earlier).
    change (judgment_rank cost P < S (type_rank cost A) + context_rank cost Γ). cbn [judgment_rank] in IH. lia.
  - change (context_rank cost Γ + type_rank cost A < S (type_rank cost A) + context_rank cost Γ). lia.
Qed.

Local Lemma term_premise_call_rank Σ cost side_fuel fuel known P J :
  term_premise_call Σ side_fuel fuel known P J -> judgment_rank cost P <= judgment_rank cost J.
Proof.
  destruct J; cbn [term_premise_call]; try now intros ->.
  intros [->|[_ ->]]; cbn [judgment_rank]; lia.
Qed.

Local Lemma accepted_signature_placement Σ side_fuel fuel known P :
  run_at Σ side_fuel fuel known (j_side (s_signature P)) = fine -> first_or_last P.
Proof.
  destruct fuel as [|fuel]; [discriminate|]. rewrite run_at_side. unfold side_result_at.
  destruct (side_budget_short side_fuel (s_signature P)); [discriminate|].
  destruct (side_b_at side_fuel (s_signature P)) eqn:accepted; [|discriminate].
  intros _. exact (side_b_at_sound _ _ accepted).
Qed.

Local Lemma ordered_signature_premise_decreases cost f P J K ps :
  (f (j_side (s_signature P)) = fine -> first_or_last P) ->
  judgment_rank cost (j_side (s_signature P)) < judgment_rank cost J ->
  (first_or_last P -> typing_rule_decreases cost J (j_side (s_signature P) :: ps)) ->
  all_fine_reaches f K (j_side (s_signature P) :: ps) ->
  judgment_rank cost K < judgment_rank cost J.
Proof.
  intros sound leading tail. rewrite all_fine_reaches_cons.
  intros [->|[checked reached]]; [exact leading|].
  specialize (tail (sound checked)). unfold typing_rule_decreases in tail.
  rewrite Forall_forall in tail. apply tail. right. now apply all_fine_reaches_member in reached.
Qed.

Lemma ranked_term_premise_decreases Σ (f : judgment -> result_) Γ t A ps K :
  definitions_ok Σ -> ranked_checker_row (j_tm Γ t A) ->
  (forall P, f (j_side (s_signature P)) = fine -> first_or_last P) ->
  rule_tm Σ Γ t = Some (ps, A) -> all_fine_reaches f K ps ->
  raw_typing_rank Σ K < raw_typing_rank Σ (j_tm Γ t A).
Proof.
  intros checked covered sound row reached.
  destruct t as [v|D C args|h args|M C p args|M C p|b g C x y u s s' l r
    |P i|P s i|Xs Ys Z bs p q r i|left X C Ws u i]; try contradiction.
  all: try solve [apply displayed_typing_premise_decreases; [exact checked|];
    exists ps; split; [now apply r_tm|]; split; [now apply all_fine_reaches_member in reached|exact I]].
  - eapply reached_premise_decreases; [|exact reached].
    exact (Logic.proj1 (ranked_contraction_decreases Σ _ M C p covered) args Γ A ps row).
  - eapply reached_premise_decreases; [|exact reached].
    exact (Logic.proj2 (ranked_contraction_decreases Σ _ M C p covered) Γ A ps row).
  - assert (order : ps = j_side (s_signature P) :: sg_ok Γ P).
    { cbn [rule_tm] in row. destruct (i <? sg_size P); [now injection row|discriminate]. }
    subst ps. eapply ordered_signature_premise_decreases;
      [apply sound|cbn [judgment_rank term_rank]; lia| |exact reached].
    intro placed. exact (Logic.proj1 (placed_signature_typing_rules_decrease Σ _ P placed) i Γ A _ row).
  - assert (order : ps = j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))]).
    { cbn [rule_tm] in row. destruct (i <? sg_mor P); [|discriminate].
      destruct (dir_of P); now injection row. }
    subst ps. eapply ordered_signature_premise_decreases;
      [apply sound|cbn [judgment_rank term_rank]; lia| |exact reached].
    intro placed. exact (Logic.proj2 (placed_signature_typing_rules_decrease Σ _ P placed) s i Γ A _ row).
Qed.

Lemma guarded_checker_premise_decreases Σ P J :
  definitions_ok Σ -> guarded_checker_premise Σ P J ->
  raw_typing_rank Σ P < raw_typing_rank Σ J.
Proof.
  intros checked (covered & side_fuel & fuel & known & call).
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ D A F]; cbn [checker_calls_at] in call; try contradiction.
  - eapply context_calls_at_decrease. exact call.
  - destruct call as (ps & row & reached).
    apply displayed_typing_premise_decreases; [exact checked|].
    exists ps. repeat split; [exact row|now apply all_fine_reaches_member in reached].
  - destruct call as (ps & premise & row & reached & visit).
    eapply Nat.le_lt_trans; [eapply term_premise_call_rank; exact visit|].
    eapply ranked_term_premise_decreases; try eassumption.
    intros R. apply accepted_signature_placement.
  - destruct call as (ps & row & reached).
    eapply reached_premise_decreases; [|exact reached].
    exact (flattened_arguments_decrease (typing_symbol_cost Σ) Γ s Δ ps row).
  - destruct call as (ps & row & reached).
    apply displayed_typing_premise_decreases; [exact checked|].
    exists ps. repeat split; [exact row|now apply all_fine_reaches_member in reached].
  - destruct call as (ps & row & reached).
    unfold natural_premises_at in row. destruct (natural_b side_fuel D A F); [|discriminate].
    injection row as <-.
    eapply reached_premise_decreases; [apply natural_typing_premises_decrease|exact reached].
Qed.

Theorem guarded_checker_premises_well_founded Σ :
  definitions_ok Σ -> well_founded (guarded_checker_premise Σ).
Proof.
  intros checked. apply (well_founded_lt_compat _ (raw_typing_rank Σ)).
  intros P J. now apply guarded_checker_premise_decreases.
Qed.
