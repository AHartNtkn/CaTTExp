(* Normalize the unit paths at the end of the projected triangle. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post W X Y a b f h := term (postc (Cel (Hm W X a b) h) Y f).

Local Definition reverse := reverse_map_equality.
Section Tail.
Context (A C D p f source middle h k : tm).
Local Definition IC := id_ob C.
Local Definition ID := id_ob D.
Local Definition fID := thenm C D D f ID.
Local Definition ICf := thenm C C D IC f.
Local Definition under_source := thenm A C D p source.
Local Definition under_fID := thenm A C D p fID.
Local Definition under_ICf := thenm A C D p ICf.
Local Definition target := thenm A C D p f.
Local Definition pIC := thenm A C C p IC.
Local Definition pIC_f := thenm A C D pIC f.
Local Definition right_path :=
  chain C D source f ICf (chain C D source middle f h (chain C D middle fID f k (unit_r C D f)))
    (reverse C D ICf f (unit_l C D f)).
Local Definition under_left :=
  chain A D under_source under_ICf target (wh A C D p source ICf right_path)
    (chain A D under_ICf pIC_f target (reverse A D pIC_f under_ICf (assoc3 A C C D p IC f))
      (post A C D pIC p f (unit_r A C p))).
Local Definition under_right :=
  chain A D under_source under_fID target (wh A C D p source fID (chain C D source middle fID h k)) (wh A C D p fID f (unit_r C D f)).
Definition projected_triangle_unit_tail_type := eqq A D under_source target under_left under_right.
End Tail.
Local Definition parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
    eqm (v 1) (v 2) (v 5) (v 6); eqm (v 1) (v 2) (v 6) (thenm (v 1) (v 2) (v 2) (v 4) (id_ob (v 2)))].
Definition projected_triangle_unit_tail A C D p f source middle h k :=
  gencoh parameters (projected_triangle_unit_tail_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [A;C;D;p;f;source;middle;h;k].
Theorem projected_triangle_unit_tail_typed Σ Γ A C D p f source middle h k :
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ f (mapT C D)) ->
  derivable Σ (j_tm Γ source (mapT C D)) ->
  derivable Σ (j_tm Γ middle (mapT C D)) ->
  derivable Σ (j_tm Γ h (eqm C D source middle)) ->
  derivable Σ (j_tm Γ k (eqm C D middle (thenm C D D f (id_ob D)))) ->
  derivable Σ (j_tm Γ (projected_triangle_unit_tail A C D p f source middle h k)
    (projected_triangle_unit_tail_type A C D p f source middle h k)).
Proof.
  intros At Ct Dt pt ft source_t middle_t ht kt.
  set (D0 := tel_ctx parameters).
  set (C0 := projected_triangle_unit_tail_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [k;h;middle;source;f;p;D;C;A]).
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

Local Definition square_tail_parameters :=
  [star; star; star; mapT (v 0) (v 2); mapT (v 0) (v 1); mapT (v 1) (v 2);
    eqm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5))].
Local Definition square_tail_type W A X a p f alpha :=
  let target := thenm W A X p f in
  let I := id_ob X in
  let a_I := thenm W X X a I in
  let p_I := thenm W X X target I in
  let f_I := thenm A X X f I in
  let nested := thenm W A X p f_I in
  eqq W X a_I target
    (chain W X a_I p_I target (post W X X a target I alpha)
      (chain W X p_I nested target (assoc3 W A X X p f I) (wh W A X p f_I f (unit_r A X f))))
    (chain W X a_I a target (unit_r W X a) alpha).
Definition projected_triangle_square_tail W A X a p f alpha :=
  gencoh square_tail_parameters (square_tail_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;A;X;a;p;f;alpha].
Theorem projected_triangle_square_tail_typed Σ Γ W A X a p f alpha :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ p (mapT W A)) -> derivable Σ (j_tm Γ f (mapT A X)) ->
  derivable Σ (j_tm Γ alpha (eqm W X a (thenm W A X p f))) ->
  derivable Σ (j_tm Γ (projected_triangle_square_tail W A X a p f alpha)
    (square_tail_type W A X a p f alpha)).
Proof.
  intros Wt At Xt atype pt ft alpha_t.
  set (D0 := tel_ctx square_tail_parameters).
  set (C0 := square_tail_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [alpha;f;p;a;X;A;W]).
  assert (formed : derivable Σ (j_ty D0 C0)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D0 C0 args) (C0[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 38); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
