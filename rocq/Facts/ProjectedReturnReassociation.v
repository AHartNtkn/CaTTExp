(* Reassociate an exact inverse and forward route as a roundtrip of projected maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RoundtripReadback RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).
Section Return.
Context (W A B C D f g p q F i first last : tm).
Local Definition fg := thenm W B A f g.
Local Definition gp := thenm B A C g p.
Local Definition pF := thenm A C D p F.
Local Definition gp_F := thenm B C D gp F.
Local Definition iF := thenm B C D i F.
Local Definition posted_first := post B C D gp i F first.
Local Definition raw := chain B D gp_F iF q posted_first last.
Local Definition start := thenm W C D (thenm W A C fg p) F.
Local Definition fgp := thenm W B C f gp.
Local Definition fgp_F := thenm W C D fgp F.
Local Definition f_gpF := thenm W B D f gp_F.
Local Definition f_q := thenm W B D f q.
Local Definition prefix := chain W D start fgp_F f_gpF
  (post W C D (thenm W A C fg p) fgp F (assoc3 W B A C f g p))
  (assoc3 W B C D f gp F).
Definition projected_return_explicit :=
  chain W D start f_gpF f_q prefix (wh W B D f gp_F q raw).
Local Definition nested := thenm B A D g pF.
Definition projected_inverse_reassociated :=
  chain B D nested iF q
    (chain B D nested gp_F iF
      (reverse_map_equality B D gp_F nested (assoc3 B A C D g p F)) posted_first) last.
Local Definition associated_start := thenm W A D fg pF.
Local Definition before := thenm W B D f nested.
Definition projected_return_reassociated :=
  chain W D start associated_start f_q (assoc3 W A C D fg p F)
    (chain W D associated_start before f_q (assoc3 W B A D f g pF)
      (wh W B D f nested q projected_inverse_reassociated)).
Definition projected_return_reassociation_type :=
  eqq W D start f_q projected_return_explicit projected_return_reassociated.
End Return.
Local Definition parameters :=
  [star;star;star;star;star;mapT (v 0) (v 2);mapT (v 2) (v 1);mapT (v 1) (v 3);mapT (v 2) (v 4);
    mapT (v 3) (v 4);mapT (v 2) (v 3);
    eqm (v 2) (v 3) (thenm (v 2) (v 1) (v 3) (v 6) (v 7)) (v 10);
    eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 10) (v 9)) (v 8)].
Definition projected_return_reassociation W A B C D f g p q F i first last :=
  gencoh parameters
    (projected_return_reassociation_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) (v 10) (v 11) (v 12)) [W;A;B;C;D;f;g;p;q;F;i;first;last].

Theorem projected_return_reassociation_typed Σ Γ W A B C D f g p q F i first last :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT W B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ F (mapT C D)) -> derivable Σ (j_tm Γ i (mapT B C)) ->
  derivable Σ (j_tm Γ first (eqm B C (thenm B A C g p) i)) ->
  derivable Σ (j_tm Γ last (eqm B D (thenm B C D i F) q)) ->
  derivable Σ (j_tm Γ (projected_return_reassociation W A B C D f g p q F i first last)
    (projected_return_reassociation_type W A B C D f g p q F i first last)).
Proof.
  intros Wt At Bt Ct Dt ft gt pt qt Ft it first_t last_t.
  set (D0 := tel_ctx parameters).
  set (C0 := projected_return_reassociation_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
    (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [last;first;i;F;q;p;g;f;D;C;B;A;W]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 34); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
