(* Restore the original directed endpoints after comparing their rebases (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackSquarePastingLaws ConeSubstitution Presupposition SubstitutionJudgment.
From Stdlib Require Import Lia.
Import ListNotations.
Local Abbreviation v := var.

Local Definition restore_parameters gap :=
[star; star; maps [v 0] (v 1); maps [v 0] (v 1);
    maps [v 0] (v 1); maps [v 0] (v 1); eqm (v 0) (v 1) (v 2) (v 4);
    eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 2) (v 4);
    eqm (v 0) (v 1) (v 3) (v 5);
    unary_arrow gap (v 0) (v 1) (v 2) (v 3);
    unary_arrow gap (v 0) (v 1) (v 4) (v 5);
    unary_arrow_eq gap (v 0) (v 1) (v 4) (v 5)
      (move_unary_arrow gap (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
        (reverse_map_equality (v 0) (v 1) (v 2) (v 4) (v 6))
        (reverse_map_equality (v 0) (v 1) (v 3) (v 5) (v 7)) (v 10)) (v 11);
    eqq (v 0) (v 1) (v 2) (v 4) (v 8) (v 6); eqq (v 0) (v 1) (v 3) (v 5) (v 9) (v 7)].

Definition restore_directed_source gap W X a b a' b' p q p' q' old new h hp hq :=
  let v := var in
  gencoh (restore_parameters gap) (unary_arrow_eq gap (v 0) (v 1) (v 2) (v 3)
    (move_unary_arrow gap (v 0) (v 1) (v 4) (v 5) (v 2) (v 3) (v 8) (v 9) (v 11)) (v 10))
    [W; X; a; b; a'; b'; p; q; p'; q'; old; new; h; hp; hq].


Lemma restore_directed_source_typed Σ Γ gap W X a b a' b' p q p' q' old new h hp hq :
  gap <= 1 ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ a' (mapT W X)) -> derivable Σ (j_tm Γ b' (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a a')) -> derivable Σ (j_tm Γ q (eqm W X b b')) ->
  derivable Σ (j_tm Γ p' (eqm W X a a')) -> derivable Σ (j_tm Γ q' (eqm W X b b')) ->
  derivable Σ (j_tm Γ old (unary_arrow gap W X a b)) ->
  derivable Σ (j_tm Γ new (unary_arrow gap W X a' b')) ->
  derivable Σ (j_tm Γ h (unary_arrow_eq gap W X a' b'
    (move_unary_arrow gap W X a b a' b'
      (reverse_map_equality W X a a' p) (reverse_map_equality W X b b' q) old) new)) ->
  derivable Σ (j_tm Γ hp (eqq W X a a' p' p)) ->
  derivable Σ (j_tm Γ hq (eqq W X b b' q' q)) ->
  derivable Σ (j_tm Γ (restore_directed_source gap W X a b a' b' p q p' q' old new h hp hq)
    (unary_arrow_eq gap W X a b (move_unary_arrow gap W X a' b' a b p' q' new) old)).
Proof.
  intros gap_bound W_type X_type a_type b_type a'_type b'_type p_type q_type p'_type q'_type
    old_type new_type h_type hp_type hq_type.
  unfold restore_directed_source. cbn beta zeta.
  set (T := unary_arrow_eq gap (v 14) (v 13) (v 12) (v 11)
    (move_unary_arrow gap (v 14) (v 13) (v 10) (v 9) (v 12) (v 11) (v 6) (v 5) (v 3)) (v 4)).
  set (args := [hq;hp;h;new;old;q';p';q;p;b';a';b;a;X;W]).
  assert (result : T[^args] = unary_arrow_eq gap W X a b (move_unary_arrow gap W X a' b' a b p' q' new) old).
  { unfold T, unary_arrow_eq. now rewrite subst_eqT, move_unary_arrow_substitution. }
  rewrite <- result.
  change (derivable Σ (j_tm Γ (coh (tel_ctx (restore_parameters gap)) T args) (T[^args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 40 30).
  - destruct gap as [|[|n]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
  - destruct gap as [|[|n]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
  - unfold args, restore_parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
