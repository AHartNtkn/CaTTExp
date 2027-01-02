(* Compare the regrouped return with the precomposition of the inverse return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).

Local Definition reverse := reverse_map_equality.
Section Return.
Context (A B C D X f q G K L start p h beta r : tm).
Local Definition fq := thenm A B D f q.
Local Definition qG := thenm B D C q G.
Local Definition fq_G := thenm A D C fq G.
Local Definition f_qG := thenm A B C f qG.
Local Definition fp := thenm A B C f p.
Local Definition left := thenm A C X start K.
Local Definition GK := thenm D C X G K.
Local Definition fq_GK := thenm A D X fq GK.
Local Definition right := thenm A D X fq L.
Local Definition expanded_head :=
  chain A C start f_qG fq_G (chain A C start fp f_qG h (wh A B C f p qG beta))
    (reverse A C fq_G f_qG (assoc3 A B D C f q G)).
Local Definition from_left :=
  chain A X left fq_GK right
    (chain A X left (thenm A C X fq_G K) fq_GK
      (post A C X start fq_G K expanded_head) (assoc3 A D C X fq G K))
    (wh A D X fq GK L r).
Local Definition pK := thenm B C X p K.
Local Definition qG_K := thenm B C X qG K.
Local Definition q_GK := thenm B D X q GK.
Local Definition qL := thenm B D X q L.
Local Definition prefixed_pK := thenm A B X f pK.
Local Definition prefixed_qL := thenm A B X f qL.
Local Definition after_inverse :=
  chain B X pK q_GK qL
    (chain B X pK qG_K q_GK (post B C X p qG K beta) (assoc3 B D C X q G K))
    (wh B D X q GK L r).
Definition prefixed_projected_inverse_return :=
  chain A X left prefixed_qL right
    (chain A X left prefixed_pK prefixed_qL
      (chain A X left (thenm A C X fp K) prefixed_pK (post A C X start fp K h) (assoc3 A B C X f p K))
      (wh A B X f pK qL after_inverse))
    (reverse A X right prefixed_qL (assoc3 A B D X f q L)).
Definition prefixed_projected_inverse_return_type :=
  eqq A X left right from_left prefixed_projected_inverse_return.
End Return.

Local Definition parameters :=
  [star;star;star;star;star; mapT (v 0) (v 1); mapT (v 1) (v 3);
    mapT (v 3) (v 2); mapT (v 2) (v 4); mapT (v 3) (v 4); mapT (v 0) (v 2); mapT (v 1) (v 2);
    eqm (v 0) (v 2) (v 10) (thenm (v 0) (v 1) (v 2) (v 5) (v 11));
    eqm (v 1) (v 2) (v 11) (thenm (v 1) (v 3) (v 2) (v 6) (v 7));
    eqm (v 3) (v 4) (thenm (v 3) (v 2) (v 4) (v 7) (v 8)) (v 9)].
Definition prefixed_projected_inverse_return_coherence A B C D X f q G K L start p h beta r :=
  gencoh parameters
    (prefixed_projected_inverse_return_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [A;B;C;D;X;f;q;G;K;L;start;p;h;beta;r].

Theorem prefixed_projected_inverse_return_coherence_typed Σ Γ A B C D X f q G K L start p h beta r :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ G (mapT D C)) ->
  derivable Σ (j_tm Γ K (mapT C X)) -> derivable Σ (j_tm Γ L (mapT D X)) ->
  derivable Σ (j_tm Γ start (mapT A C)) -> derivable Σ (j_tm Γ p (mapT B C)) ->
  derivable Σ (j_tm Γ h (eqm A C start (thenm A B C f p))) ->
  derivable Σ (j_tm Γ beta (eqm B C p (thenm B D C q G))) ->
  derivable Σ (j_tm Γ r (eqm D X (thenm D C X G K) L)) ->
  derivable Σ (j_tm Γ (prefixed_projected_inverse_return_coherence A B C D X f q G K L start p h beta r)
    (prefixed_projected_inverse_return_type A B C D X f q G K L start p h beta r)).
Proof.
  intros At Bt Ct Dt Xt ft qt Gt Kt Lt start_t pt ht beta_t rt.
  set (D0 := tel_ctx parameters).
  set (C0 := prefixed_projected_inverse_return_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;beta;h;p;start;L;K;G;q;f;X;D;C;B;A]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ At).
Qed.
