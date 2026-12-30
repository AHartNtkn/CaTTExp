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

Section RunSoundness.
Context (Σ : list opaque).

Theorem run_at_sound side_fuel fuel known J :
  derivable Σ (j_ctx known) -> run_at Σ side_fuel fuel known J = fine -> derivable Σ J.
Proof.
  revert known J. induction fuel as [|fuel IH]; [discriminate|].
  intros known J known_ok.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P A D]; cbn [run_at run_rows checker_row side_result_at].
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
      eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
    + intro accepted. eapply derive; [apply r_maps|].
      eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
    + intro accepted. eapply derive; [apply r_cell|].
      eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - destruct (rule_tm Σ Γ t) as [[ps B]|] eqn:premises; [|discriminate].
    destruct (eqty A B) eqn:same; [|discriminate].
    apply eqty_eq in same. subst B.
    intro accepted. eapply derive; [now apply r_tm, premises|].
    eapply all_fine_sound; [|exact accepted].
    intros [Γ'|Δ T|Γ' u T|Γ' args Δ|Γ' args Δ|s|Γ' R T D] result;
      try solve [now apply (IH known _ known_ok)].
    (* The context of a type premise can become the cache after a successful check. *)
    fold (run_at Σ side_fuel fuel known (j_ctx Δ)) in result.
    destruct (run_at Σ side_fuel fuel known (j_ctx Δ)) eqn:context; try discriminate.
    exact (IH Δ _ (IH known _ known_ok context) result).
  - destruct (subst_ok Γ s Δ) as [ps|] eqn:premises; [|discriminate].
    intro accepted. apply arguments_premises_iff. exists ps. split; [exact premises|].
    eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - intro accepted. eapply derive; [apply r_sub|].
    eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
  - change (run_at Σ side_fuel (S fuel) known (j_side s) = fine -> derivable Σ (j_side s)).
    rewrite run_at_side. unfold side_result_at.
    destruct (side_budget_short side_fuel s); [discriminate|].
    destruct (side_b_at side_fuel s) eqn:checked; [|discriminate].
    intros _. apply side_b_at_sound in checked.
    eapply derive; [now apply r_side|constructor].
  - destruct (natural_premises_at side_fuel Γ P A D) as [ps|] eqn:premises; [|discriminate].
    intro accepted. eapply derive; [eapply natural_premises_at_sound; exact premises|].
    eapply all_fine_sound; [exact (fun J => IH known J known_ok)|exact accepted].
Qed.

Theorem run_sound fuel known J :
  derivable Σ (j_ctx known) -> run Σ fuel known J = fine -> derivable Σ J.
Proof. apply run_at_sound. Qed.

Theorem check_sound Γ t A : check Σ Γ t A = fine -> derivable Σ (j_tm Γ t A).
Proof.
  unfold check. destruct (run Σ default_fuel [] (j_ctx Γ)) eqn:context; try discriminate.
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
