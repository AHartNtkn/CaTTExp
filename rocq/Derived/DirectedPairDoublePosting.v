(* Compare distribution after posting to each leg of a composable pair of maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping DirectedArrowEquality DirectedArrowPrecomposition
  DirectedPostcompositionEquality DirectedPostcompositionPair FibrationSubstitution FibrationUnaryWhiskering PasteSubstitution PullbackLiftTotalArrow
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryWhiskeringEquations SelfPullDataSubstitution.
From CaTTExp.Derived Require Import ChiRightConeRebase.
Import ListNotations.
Local Abbreviation v := var.

Section Distribution.
Context (variance : sign) (side : side) (W U S X a b c m k q t : tm).
Local Definition j := thenm U S X q t.
Local Definition left x := thenm W S X (thenm W U S x q) t.
Local Definition right x := thenm W U X x j.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition path x := assoc3 W U S X x q t.
Local Definition post := post_lift_cell variance side W.
Local Definition seq_ := DirectedPostcompositionPair.seq_ variance side W.
Local Definition once a b z := post U X a b z j.
Local Definition twice a b z := post S X (thenm W U S a q) (thenm W U S b q) (post U S a b z q) t.
Local Definition lhs := twice a c (seq_ U a b c m k).
Local Definition prefix := twice a b m.
Local Definition outgoing := twice b c k.
Local Definition rhs := seq_ X (left a) (left b) (left c) prefix outgoing.
Local Definition through_S := seq_ S (thenm W U S a q) (thenm W U S b q) (thenm W U S c q)
  (post U S a b m q) (post U S b c k q).
Local Definition intermediate := post S X (thenm W U S a q) (thenm W U S c q) through_S t.
Local Definition initial := distr variance side W U a b m c k S q.
Local Definition first_path := post_lift_arrow_equation variance side W S X t (thenm W U S a q) (thenm W U S c q)
  (post U S a c (seq_ U a b c m k) q) through_S initial.
Local Definition second_path := postcompose_directed_pair variance side W S X t (thenm W U S a q) (thenm W U S b q)
  (thenm W U S c q) (post U S a b m q) (post U S b c k q).
Local Definition chain := directed_arrow_equality_chain variance side W X (left a) (left c).
Local Definition double := chain lhs intermediate rhs first_path second_path.
Local Definition associativity x y z := directed_postcomposition_associativity false variance side W U S X x y z q t.
Local Definition direct := distr variance side W U a b m c k X j.
Local Definition aligned := precompose_directed_transport variance side W X (right a) (right b) (right c) (left a) (left b) (left c)
  (path a) (path b) (path c) (once a c (seq_ U a b c m k)) (once a b m) (once b c k)
  lhs prefix direct (associativity a c (seq_ U a b c m k)) (associativity a b m).
Local Definition moved_k := move (right b) (right c) (left b) (left c) (path b) (path c) (once b c k).
Local Definition moved_composite := seq_ X (left a) (left b) (left c) prefix moved_k.
Local Definition reverse_k := directed_arrow_equality_reverse variance side W X (left b) (left c)
  outgoing moved_k (associativity b c k).
Local Definition adjust := ChiRightConeRebase.change_outgoing variance side W X (left a) (left b) (left c) prefix moved_k outgoing reverse_k.
Local Definition single := chain lhs moved_composite rhs aligned adjust.
Definition directed_pair_double_posting_type :=
  eqT (eqT (arrv variance side W X (left a) (left c)) lhs rhs) single double.
End Distribution.

Local Definition parameters v s :=
  [star; star; star; star;
   mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   arrv v s (var 0) (var 1) (var 4) (var 5); arrv v s (var 0) (var 1) (var 5) (var 6);
   mapT (var 1) (var 2); mapT (var 2) (var 3)].

Local Definition template v s :=
  directed_pair_double_posting_type v s (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4)
    (var 3) (var 2) (var 1) (var 0).

Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof.
  apply (coherent_b_sound 130). destruct v, s; vm_compute; reflexivity.
Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s :
  derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  apply (run_sound [] 130 [] _ empty_context).
  destruct v, s.
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
  - abstract (vm_compute; reflexivity).
Qed.

Definition directed_pair_double_posting v s W U S X a b c m k q t :=
  coh (tel_ctx (parameters v s)) (template v s) [t;q;k;m;c;b;a;X;S;U;W].

Theorem directed_pair_double_posting_typed Σ Γ v s W U S X a b c m k q t :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ m (arrv v s W U a b)) -> derivable Σ (j_tm Γ k (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ q (mapT U S)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ (directed_pair_double_posting v s W U S X a b c m k q t)
    (directed_pair_double_posting_type v s W U S X a b c m k q t)).
Proof.
  intros Wt Ut St Xt atype btype ctype mt kt qt tt.
  set (D := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [t;q;k;m;c;b;a;X;S;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_double_posting_type v s W U S X a b c m k q t) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_double_posting.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
