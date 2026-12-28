(* Soundness of successful runs of the executable kernel checker. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality NaturalityPremises SideChecks SubstitutionJudgment.
Import ListNotations.

Local Lemma all_fine_sound f (P : judgment -> Prop) ps :
  (forall J, f J = fine -> P J) -> all_fine f ps = fine -> Forall P ps.
Proof.
  intros sound. induction ps as [|J ps IH]; cbn [all_fine]; [now constructor|].
  destruct (f J) eqn:accepted; try discriminate.
  intro tail. constructor; [now apply sound|now apply IH].
Qed.

Local Lemma any_fine_sound f options failure :
  failure <> fine -> any_fine f options failure = fine ->
  exists ps, In ps options /\ f ps = fine.
Proof.
  revert failure. induction options as [|ps options IH]; cbn [any_fine].
  - contradiction.
  - intros failure failed.
    assert (accepted_tail : forall status, status <> fine -> any_fine f options status = fine ->
      exists ps', In ps' (ps :: options) /\ f ps' = fine).
    { intros status not_fine accepted.
      destruct (IH status not_fine accepted) as (ps' & occurs & good).
      exists ps'. split; [now right|exact good]. }
    destruct (f ps) eqn:result.
    1: { intros _. exists ps. split; [now left|exact result]. }
    all: destruct failure; try contradiction; apply accepted_tail; discriminate.
Qed.

Section RunSoundness.
Context (coherent_test_sound : forall Θ A, coherent_b depth Θ A = true -> coherent Θ A).
Context (Σ : list opaque).

Theorem run_sound fuel known J :
  derivable Σ (j_ctx known) -> run Σ fuel known J = fine -> derivable Σ J.
Proof.
  revert known J. induction fuel as [|fuel IH]; [discriminate|].
  intros known J known_ok.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P A]; cbn [run].
  - destruct (ctx_eqb Γ known) eqn:same.
    + intros _. apply (leqb_eq eqty eqty_eq) in same. now subst Γ.
    + (* The context loop also recurses on the length at this fuel. *)
      clear same. induction Γ as [|A Γ tail_sound].
      * intros _. eapply derive; [apply r_empty|constructor].
      * cbn beta iota zeta.
        destruct (ctx_eqb (A :: Γ) known) eqn:same.
        { intros _. apply (leqb_eq eqty eqty_eq) in same. now rewrite same. }
        match goal with
        | |- (match ?tail with fine => _ | _ => _ end) = _ -> _ =>
            destruct tail eqn:tail_result
        end; try discriminate.
        intro accepted. eapply derive; [apply r_ext|].
        constructor; [eapply IH; [now apply tail_sound|exact accepted]|constructor].
  - destruct A as [|Xs Z|k g A t u].
    + intro accepted. eapply derive; [apply r_star|].
      constructor; [now apply (IH known _ known_ok)|constructor].
    + intro accepted. eapply derive; [apply r_maps|].
      eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
    + intro accepted. eapply derive; [apply r_cell|].
      eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - destruct (rule_tm Σ Γ t) as [[ps B]|] eqn:premises; [|discriminate].
    destruct (eqty A B) eqn:same; [|discriminate].
    apply eqty_eq in same. subst B.
    intro accepted. eapply derive; [now apply r_tm, premises|].
    eapply all_fine_sound; [|exact accepted].
    intros [Γ'|Δ T|Γ' u T|Γ' args Δ|Γ' args Δ|s|Γ' R T] result;
      try solve [now apply (IH known _ known_ok)].
    (* The context of a type premise can become the cache after a successful check. *)
    destruct (run Σ fuel known (j_ctx Δ)) eqn:context; try discriminate.
    exact (IH Δ _ (IH known _ known_ok context) result).
  - destruct (subst_ok Γ s Δ) as [ps|] eqn:premises; [|discriminate].
    intro accepted. apply arguments_premises_iff. exists ps. split; [exact premises|].
    eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - intro accepted. eapply derive; [apply r_sub|].
    eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - destruct (side_b s) eqn:checked; [|discriminate].
    intros _. apply side_b_sound in checked; [|exact coherent_test_sound].
    eapply derive; [now apply r_side|constructor].
  - intro accepted.
    apply any_fine_sound in accepted as (ps & returned & fine_ps); [|discriminate].
    eapply derive.
    + unfold natural_premises in returned. eapply natural_premises_from_sound. exact returned.
    + eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact fine_ps].
Qed.

Theorem check_sound Γ t A : check Σ Γ t A = fine -> derivable Σ (j_tm Γ t A).
Proof.
  unfold check. destruct (run Σ 400 [] (j_ctx Γ)) eqn:context; try discriminate.
  apply run_sound. eapply run_sound; [|exact context].
  eapply derive; [apply r_empty|constructor].
Qed.

Theorem check__sound Γ t :
  check_ Σ Γ t = fine -> exists A, infer Σ Γ t = Some A /\ derivable Σ (j_tm Γ t A).
Proof.
  unfold check_. destruct (infer Σ Γ t) as [A|] eqn:inferred; [|discriminate].
  intro accepted. exists A. split; [reflexivity|now apply check_sound].
Qed.

End RunSoundness.
