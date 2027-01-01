(* Compare the two target endpoint paths of the inverse base arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound CylinderEvaluationPostcomposition
  ContractionReflexivityTyping DirectedEndpointTransportLaws EndpointPathNormalForms Presupposition RunSound SubstitutionJudgment TermFormation PullbackEndpointProjectionPasting UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Section Endpoint.
Context (W J E X f p b z u D beta j tr trX r : tm).
Local Definition old := thenm W J E f b.
Local Definition flat := thenm W E X old p.
Local Definition bp := thenm J E X b p.
Local Definition new := thenm W E X z p.
Local Definition nested := thenm W J X f bp.
Local Definition carried := thenm W J X f u.
Local Definition assoc := assoc3 W J E X f b p.
Local Definition back := reverse_map_equality W X flat nested assoc.
Local Definition wb := wh W J X f u bp beta.
Local Definition pt := PullbackEndpointProjectionPasting.post_path W E X p old z tr.
Local Definition pt_rev := PullbackEndpointProjectionPasting.post_path W E X p z old
  (reverse_map_equality W E old z tr).
Local Definition rr := reflT (mapT J X) bp.
Local Definition q2 := PullbackEndpointProjectionPasting.post_path W E X p z z (reflT (mapT W E) z).
Local Definition q3 := reflT (mapT W X) new.
Definition normalized_target_relation :=
  eqq W X D new r
    (cylinder_endpoint_chain W X D nested new (cylinder_endpoint_chain W X D carried nested j wb) trX).
Definition normalized_posted_relation :=
  eqq W X nested new (cylinder_endpoint_chain W X nested flat new back pt) trX.
Definition normalized_target_alignment_type :=
  eqq W X D flat
    (four_endpoint_paths W X flat nested nested carried D back (wh W J X f bp bp rr) wb j)
    (cylinder_endpoint_chain W X D new flat (three_endpoint_paths W X new new new D q2 q3 r) pt_rev).
End Endpoint.

Local Definition parameters :=
  [star;star;star;star;mapT (v 0) (v 1);mapT (v 2) (v 3);mapT (v 1) (v 2);mapT (v 0) (v 2);
   mapT (v 1) (v 3);mapT (v 0) (v 3);
   eqm (v 1) (v 3) (v 8) (thenm (v 1) (v 2) (v 3) (v 6) (v 5));
   eqm (v 0) (v 3) (v 9) (thenm (v 0) (v 1) (v 3) (v 4) (v 8));
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (v 7);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 6) (v 5)))
     (thenm (v 0) (v 2) (v 3) (v 7) (v 5));
   eqm (v 0) (v 3) (v 9) (thenm (v 0) (v 2) (v 3) (v 7) (v 5));
   normalized_posted_relation (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 12) (v 13);
   normalized_target_relation (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 13) (v 14)].

Local Definition goal :=
  normalized_target_alignment_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 14).

Local Lemma coherence : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 55). vm_compute. reflexivity. Qed.

Definition normalized_target_alignment W J E X f p b z u D beta j tr trX r posted_relation target_relation :=
  gencoh parameters goal [W;J;E;X;f;p;b;z;u;D;beta;j;tr;trX;r;posted_relation;target_relation].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 70 [] _ empty); vm_compute; reflexivity. Qed.

Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 60 70 _ _ context_typed); vm_compute; reflexivity. Qed.

Theorem normalized_target_alignment_typed Σ Γ W J E X f p b z u D beta j tr trX r posted_relation target_relation :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W J)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ b (mapT J E)) -> derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ u (mapT J X)) -> derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ beta (eqm J X u (thenm J E X b p))) ->
  derivable Σ (j_tm Γ j (eqm W X D (thenm W J X f u))) ->
  derivable Σ (j_tm Γ tr (eqm W E (thenm W J E f b) z)) ->
  derivable Σ (j_tm Γ trX (eqm W X (thenm W J X f (thenm J E X b p)) (thenm W E X z p))) ->
  derivable Σ (j_tm Γ r (eqm W X D (thenm W E X z p))) ->
  derivable Σ (j_tm Γ posted_relation (normalized_posted_relation W J E X f p b z tr trX)) ->
  derivable Σ (j_tm Γ target_relation (normalized_target_relation W J E X f p b z u D beta j trX r)) ->
  derivable Σ (j_tm Γ (normalized_target_alignment W J E X f p b z u D beta j tr trX r posted_relation target_relation)
    (normalized_target_alignment_type W J E X f p b z u D beta j tr r)).
Proof.
  intros Wt Jt Et Xt ft pt bt zt ut Dt betat jt trt trXt rt posted target.
  set (ctx := tel_ctx parameters).
  set (T := lower_ty (length parameters) goal).
  set (args := [target_relation;posted_relation;r;trX;tr;j;beta;D;u;z;b;p;f;X;E;J;W]).
  pose proof (derivable_registry_extension [] Σ _ formed) as model.
  change (derivable Σ (j_tm Γ (coh ctx T args) (normalized_target_alignment_type W J E X f p b z u D beta j tr r))).
  replace (normalized_target_alignment_type W J E X f p b z u D beta j tr r) with (T[^args]) by reflexivity.
  apply reflexivity_apply_coherence; [exact model|apply coherence|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ model)|].
  unfold args, ctx, parameters.
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
