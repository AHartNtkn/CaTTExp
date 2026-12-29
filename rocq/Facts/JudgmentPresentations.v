(* The standalone presentations and the existing rule-table premises agree. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RuleWidths RenamingInduction.
Import ListNotations.

Lemma telescope_contracts_iff Σ Γ E T point :
  telescope_contracts Σ Γ E T point <->
  exists K, contracts_to Γ E = Some K /\ T = telescope K /\ point = point_ K /\
    Forall (derivable Σ) (premises K).
Proof.
  split.
  - intros contraction. destruct contraction as [K computed checked].
    exists K. repeat split; assumption.
  - intros (K & computed & -> & -> & checked).
    now apply telescope_contraction.
Qed.

Lemma computed_telescope_contracts_iff Σ Γ E K :
  contracts_to Γ E = Some K ->
  telescope_contracts Σ Γ E (telescope K) (point_ K) <->
  Forall (derivable Σ) (premises K).
Proof.
  intros computed. split.
  - intros checked. apply telescope_contracts_iff in checked as (K' & chosen & _ & _ & checked).
    rewrite computed in chosen. now injection chosen as <-.
  - now apply telescope_contraction.
Qed.

Lemma telescope_contracts_unique Σ Γ E T δ T' δ' :
  telescope_contracts Σ Γ E T δ -> telescope_contracts Σ Γ E T' δ' ->
  T = T' /\ δ = δ'.
Proof.
  intros left right.
  apply telescope_contracts_iff in left as (K & computed & -> & -> & _).
  apply telescope_contracts_iff in right as (K' & chosen & -> & -> & _).
  rewrite computed in chosen. now injection chosen as <-.
Qed.

Lemma telescope_contracts_widths Σ Γ E T δ :
  telescope_contracts Σ Γ E T δ -> length T = tel_size E /\ length δ = tel_size E.
Proof.
  intros checked. destruct checked as [K computed checked].
  split.
  - now apply (contraction_telescope_length Γ).
  - now apply (contraction_point_length Γ).
Qed.

Lemma signature_over_iff Σ Γ d es :
  signature_over Σ Γ d es <->
  Forall (derivable Σ) (j_side (s_signature (Sg d es)) :: sg_ok Γ (Sg d es)).
Proof.
  split.
  - intros checked. destruct checked as [es placed structure]. constructor; [|exact structure].
    eapply derive; [apply r_side; exact placed|constructor].
  - intros premises. constructor.
    + exact (derivable_side_holds Σ (s_signature (Sg d es)) (Forall_inv premises)).
    + exact (Forall_inv_tail premises).
Qed.

Lemma contraction_premises_iff Σ Γ E K ordinary :
  contracts_to Γ E = Some K ->
  Forall (derivable Σ) (premises K ++ ordinary) <->
  telescope_contracts Σ Γ E (telescope K) (point_ K) /\ Forall (derivable Σ) ordinary.
Proof. intros computed. now rewrite Forall_app, (computed_telescope_contracts_iff Σ Γ E K computed). Qed.

Lemma con_uses_telescope_contraction Σ Γ E C p args A ps :
  rule_tm Σ Γ (con E C p args) = Some (ps, A) ->
  exists K, contracts_to Γ (motive_tel E) = Some K /\
    (Forall (derivable Σ) ps <->
      telescope_contracts Σ Γ (motive_tel E) (telescope K) (point_ K) /\
      Forall (derivable Σ) [j_ty (telescope K ++ Γ) C; motive_condition Γ K E C;
        j_tm Γ p (C[^ point_ K]); j_args Γ args (telescope K)]).
Proof.
  cbn [rule_tm]. destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:computed; [|discriminate].
  intros row. injection row as <- _. exists K. split; [reflexivity|].
  now apply contraction_premises_iff.
Qed.

Lemma conb_uses_telescope_contraction Σ Γ E C p A ps :
  rule_tm Σ Γ (conb E C p) = Some (ps, A) ->
  exists K, contracts_to Γ (motive_tel E) = Some K /\
    (Forall (derivable Σ) ps <->
      telescope_contracts Σ Γ (motive_tel E) (telescope K) (point_ K) /\
      Forall (derivable Σ) [j_ty (telescope K ++ Γ) C; motive_condition Γ K E C;
        j_tm Γ p (C[^ point_ K])]).
Proof.
  cbn [rule_tm]. destruct (contracts_to Γ (motive_tel E)) as [K|] eqn:computed; [|discriminate].
  intros row. injection row as <- _. exists K. split; [reflexivity|].
  now apply contraction_premises_iff.
Qed.
