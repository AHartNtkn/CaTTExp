(* Read a twice-posted factoring equation after reassociating its maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedPostcompositionEquality
  DirectedPostcompositionPair Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import DirectedPairDoublePosting DirectedPairTransportFusion.
Import ListNotations.

Section Distribution.
Context (v : sign) (s : side) (W U S X a b c m k q t : tm).
Local Definition composite := DirectedPostcompositionPair.seq_ v s W U a b c m k.
Local Definition left x := DirectedPairDoublePosting.left W U S X q t x.
Local Definition right x := DirectedPairDoublePosting.right W U S X q t x.
Local Definition once x y z := DirectedPairDoublePosting.once v s W U S X q t x y z.
Local Definition twice x y z := DirectedPairDoublePosting.twice v s W U S X q t x y z.
Local Definition path x := reverse_map_equality W X (left x) (right x) (assoc3 W U S X x q t).
Local Definition compare x y z := directed_postcomposition_associativity true v s W U S X x y z q t.
Local Definition before := DirectedPairDoublePosting.double v s W U S X a b c m k q t.
Local Definition after := DirectedPairDoublePosting.direct v s W U S X a b c m k q t.
Local Definition recovered :=
  directed_pair_transport v s W X (left a) (left b) (left c) (right a) (right b) (right c) (path a) (path b) (path c)
    (twice a c composite) (twice a b m) (twice b c k) (once a c composite) (once a b m) (once b c k) before
    (compare a c composite) (compare a b m) (compare b c k).
Definition directed_pair_double_posting_back_type :=
  eqT (eqT (arrv v s W X (right a) (right c)) (once a c composite)
    (DirectedPostcompositionPair.seq_ v s W X (right a) (right b) (right c) (once a b m) (once b c k))) recovered after.
End Distribution.

Local Definition parameters := DirectedPairDoublePosting.parameters.
Local Definition template v s :=
  directed_pair_double_posting_back_type v s (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4)
    (var 3) (var 2) (var 1) (var 0).
Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 110). destruct v, s; vm_compute; reflexivity. Qed.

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

Definition directed_pair_double_posting_back v s W U S X a b c m k q t :=
  coh (tel_ctx (parameters v s)) (template v s) [t;q;k;m;c;b;a;X;S;U;W].

Theorem directed_pair_double_posting_back_typed Σ Γ v s W U S X a b c m k q t :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ m (arrv v s W U a b)) -> derivable Σ (j_tm Γ k (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ q (mapT U S)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ (directed_pair_double_posting_back v s W U S X a b c m k q t)
    (directed_pair_double_posting_back_type v s W U S X a b c m k q t)).
Proof.
  intros Wt Ut St Xt atype btype ctype mt kt qt tt.
  set (D := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [t;q;k;m;c;b;a;X;S;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_double_posting_back_type v s W U S X a b c m k q t) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_double_posting_back.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
