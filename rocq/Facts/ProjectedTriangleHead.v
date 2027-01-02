(* Move the restricted right return across the forward comparison square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).

Section Comparison.
Context (A C D E X a p F G K L start mid h assoc_back square right : tm).
Local Definition pF := thenm A C D p F.
Local Definition aG := thenm A D E a G.
Local Definition FG := thenm C D E F G.
Local Definition pF_G := thenm A D E pF G.
Local Definition p_FG := thenm A C E p FG.
Local Definition head :=
  chain A E start mid p_FG h
    (chain A E mid pF_G p_FG
      (chain A E mid aG pF_G assoc_back (post A D E a pF G square))
      (assoc3 A C D E p F G)).
Local Definition GK := thenm D E X G K.
Local Definition FG_K := thenm C E X FG K.
Local Definition F_GK := thenm C D X F GK.
Local Definition F_L := thenm C D X F L.
Local Definition left_map := thenm A E X start K.
Local Definition left_post := thenm A E X p_FG K.
Local Definition left_nested := thenm A C X p FG_K.
Local Definition left_finish := thenm A C X p F_L.
Local Definition from_left :=
  chain A X left_map left_nested left_finish
    (chain A X left_map left_post left_nested (post A E X start p_FG K head) (assoc3 A C E X p FG K))
    (wh A C X p FG_K F_L
      (chain C X FG_K F_GK F_L (assoc3 C D E X F G K) (wh C D X F GK L right))).
Local Definition right_post := thenm A E X aG K.
Local Definition right_nested := thenm A D X a GK.
Local Definition right_finish := thenm A D X a L.
Local Definition left_base := thenm A D X pF L.
Local Definition through_right :=
  chain A X left_map right_nested right_finish
    (chain A X left_map right_post right_nested (post A E X start aG K (chain A E start mid aG h assoc_back)) (assoc3 A D E X a G K))
    (wh A D X a GK L right).
Local Definition through_square :=
  chain A X right_finish left_base left_finish (post A D X a pF L square) (assoc3 A C D X p F L).
Definition projected_triangle_head_route :=
  chain A X left_map right_finish left_finish through_right through_square.
Definition projected_triangle_head_type :=
  eqq A X left_map left_finish from_left projected_triangle_head_route.
End Comparison.

Local Definition parameters :=
  [star;star;star;star;star; mapT (v 0) (v 2); mapT (v 0) (v 1);
    mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 3) (v 4); mapT (v 2) (v 4);
    mapT (v 0) (v 3); mapT (v 0) (v 3);
    eqm (v 0) (v 3) (v 11) (v 12);
    eqm (v 0) (v 3) (v 12) (thenm (v 0) (v 2) (v 3) (v 5) (v 8));
    eqm (v 0) (v 2) (v 5) (thenm (v 0) (v 1) (v 2) (v 6) (v 7));
    eqm (v 2) (v 4) (thenm (v 2) (v 3) (v 4) (v 8) (v 9)) (v 10)].
Definition projected_triangle_head A C D E X a p F G K L start mid h assoc_back square right :=
  gencoh parameters
    (projected_triangle_head_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
      (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16))
    [A;C;D;E;X;a;p;F;G;K;L;start;mid;h;assoc_back;square;right].

Theorem projected_triangle_head_typed Σ Γ A C D E X a p F G K L start mid h assoc_back square right :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ D star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT A D)) -> derivable Σ (j_tm Γ p (mapT A C)) ->
  derivable Σ (j_tm Γ F (mapT C D)) ->
  derivable Σ (j_tm Γ G (mapT D E)) -> derivable Σ (j_tm Γ K (mapT E X)) ->
  derivable Σ (j_tm Γ L (mapT D X)) ->
  derivable Σ (j_tm Γ start (mapT A E)) ->
  derivable Σ (j_tm Γ mid (mapT A E)) ->
  derivable Σ (j_tm Γ h (eqm A E start mid)) ->
  derivable Σ (j_tm Γ assoc_back (eqm A E mid (thenm A D E a G))) ->
  derivable Σ (j_tm Γ square (eqm A D a (thenm A C D p F))) ->
  derivable Σ (j_tm Γ right (eqm D X (thenm D E X G K) L)) ->
  derivable Σ (j_tm Γ (projected_triangle_head A C D E X a p F G K L start mid h assoc_back square right)
    (projected_triangle_head_type A C D E X a p F G K L start mid h assoc_back square right)).
Proof.
  intros At Ct Dt Et Xt atype pt Ft Gt Kt Lt start_t mid_t ht assoc_back_t square_t right_t.
  set (D0 := tel_ctx parameters).
  set (C0 := projected_triangle_head_type (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
    (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [right;square;assoc_back;h;mid;start;L;K;G;F;p;a;X;E;D;C;A]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ At).
Qed.
