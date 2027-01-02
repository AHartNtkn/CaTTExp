(* Distribution commutes with changing the posted map along an equality. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality DirectedArrowPrecomposition
  DirectedPostcompositionEquality DirectedPostcompositionPair FibrationSubstitution FibrationUnaryWhiskering PasteSubstitution PullbackLiftTotalArrow
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryWhiskeringEquations SelfPullDataSubstitution.
From CaTTExp.Derived Require Import ChiRightConeRebase.
Import ListNotations.

Section Distribution.
Context (v : sign) (s : side) (W U X a b c m k p q eq : tm).
Local Definition lp x := thenm W U X x p.
Local Definition rq x := thenm W U X x q.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition path x := wh W U X x p q eq.
Local Definition post := post_lift_cell v s W U X.
Local Definition seq_ := DirectedPostcompositionPair.seq_ v s W.
Local Definition composite := seq_ U a b c m k.
Local Definition im := post a c composite p.
Local Definition prem := post a b m p.
Local Definition out := post b c k p.
Local Definition target := seq_ X (lp a) (lp b) (lp c) prem out.
Local Definition change x y z := directed_postcomposition_equality v s W U X x y z p q eq.
Local Definition initial := distr v s W U a b m c k X p.
Local Definition original := distr v s W U a b m c k X q.
Local Definition aligned :=
  precompose_directed_transport v s W X (rq a) (rq b) (rq c) (lp a) (lp b) (lp c) (path a) (path b) (path c)
    (post a c composite q) (post a b m q) (post b c k q) im prem original (change a c composite) (change a b m).
Local Definition moved_k := move (rq b) (rq c) (lp b) (lp c) (path b) (path c) (post b c k q).
Local Definition moved_composite := seq_ X (lp a) (lp b) (lp c) prem moved_k.
Local Definition reverse_k := directed_arrow_equality_reverse v s W X (lp b) (lp c) out moved_k (change b c k).
Local Definition adjust := ChiRightConeRebase.change_outgoing v s W X (lp a) (lp b) (lp c) prem moved_k out reverse_k.
Local Definition transported := directed_arrow_equality_chain v s W X (lp a) (lp c) im moved_composite target aligned adjust.
Definition directed_pair_change_posting_type :=
  eqT (eqT (arrv v s W X (lp a) (lp c)) im target) transported initial.
End Distribution.

Local Definition parameters v s :=
  [star; star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   arrv v s (var 0) (var 1) (var 3) (var 4); arrv v s (var 0) (var 1) (var 4) (var 5);
   mapT (var 1) (var 2); mapT (var 1) (var 2); eqm (var 1) (var 2) (var 8) (var 9)].
Local Definition template v s :=
  directed_pair_change_posting_type v s (var 10) (var 9) (var 8) (var 7) (var 6) (var 5)
    (var 4) (var 3) (var 2) (var 1) (var 0).
Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 110). destruct v, s; vm_compute; reflexivity. Qed.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof. apply (run_sound [] 130 [] _ empty_context). destruct v, s; vm_compute; reflexivity. Qed.

Definition directed_pair_change_posting v s W U X a b c m k p q eq :=
  coh (tel_ctx (parameters v s)) (template v s) [eq;q;p;k;m;c;b;a;X;U;W].

Theorem directed_pair_change_posting_typed Σ Γ v s W U X a b c m k p q eq :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ m (arrv v s W U a b)) -> derivable Σ (j_tm Γ k (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ p (mapT U X)) -> derivable Σ (j_tm Γ q (mapT U X)) ->
  derivable Σ (j_tm Γ eq (eqm U X p q)) ->
  derivable Σ (j_tm Γ (directed_pair_change_posting v s W U X a b c m k p q eq)
    (directed_pair_change_posting_type v s W U X a b c m k p q eq)).
Proof.
  intros Wt Ut Xt atype btype ctype mt kt pt qt et.
  set (D := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [eq;q;p;k;m;c;b;a;X;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_change_posting_type v s W U X a b c m k p q eq) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_change_posting.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
