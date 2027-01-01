(* Compare the source transport through the two base cones and the chosen lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound CylinderEvaluationPostcomposition
  DirectedEndpointTransportLaws ContractionReflexivityTyping EndpointPathNormalForms Presupposition RunSound SubstitutionJudgment TermFormation PullbackEndpointProjectionPasting UnaryArrowTransport UnaryMapEquations SolveLeftSquare.
Import ListNotations.
Local Abbreviation v := var.

Section Source.
Context (W J B V E X f g q d b h a p A ell betaL betaR trB trV : tm).
Local Definition u := thenm V E X a p.
Local Definition p0 := thenm B V X d u.
Local Definition fg := thenm W J B f g.
Local Definition gd := thenm J B V g d.
Local Definition qd := thenm W B V q d.
Local Definition bu := thenm J V X b u.
Local Definition gd_u := thenm J V X gd u.
Local Definition hu := thenm W V X h u.
Local Definition D := thenm W B X fg p0.
Local Definition Q := thenm W B X q p0.
Local Definition P := thenm J B X g p0.
Local Definition new := thenm W E X A p.
Local Definition ha := thenm W V E h a.
Local Definition ha_p := thenm W E X ha p.
Local Definition ba := thenm J V E b a.
Local Definition fba := thenm W J E f ba.
Local Definition fb := thenm W J V f b.
Local Definition fb_a := thenm W V E fb a.
Local Definition flat := thenm W E X fba p.
Local Definition posted_ba := thenm J E X ba p.
Local Definition nested x := thenm W J X f x.
Local Definition post W Y T v x y path := PullbackEndpointProjectionPasting.post_path W Y T v x y path.
Local Definition reverse W T x y path := reverse_map_equality W T x y path.
Local Definition chain := cylinder_endpoint_chain.
Local Definition pre_tail :=
  chain W V (thenm W B V fg d) (thenm W J V f gd) fb
    (assoc3 W J B V f g d) (wh W J V f gd b betaL).
Local Definition total_comma :=
  chain W V (thenm W B V fg d) qd h (post W B V d fg q trB) betaR.
Definition normalized_source_relation :=
  eqq W V fb h (SolveLeftSquare.unprefix W V (thenm W B V fg d) fb h pre_tail total_comma) trV.

Local Definition left_beta := glue (mH J X) [P;gd_u;bu]
  [(1,0,assoc3 J B V X g d u);(1,2,post J V X u gd b betaL)] 0 2.
Local Definition left_path :=
  four_endpoint_paths W X flat (nested posted_ba) (nested bu) (nested P) D
    (reverse W X flat (nested posted_ba) (assoc3 W J E X f ba p))
    (wh W J X f bu posted_ba (reverse J X posted_ba bu (assoc3 J V E X b a p)))
    (wh W J X f P bu left_beta) (assoc3 W J B X f g p0).
Local Definition right_beta := glue (mH W X) [Q;thenm W V X qd u;hu]
  [(1,0,assoc3 W B V X q d u);(1,2,post W V X u qd h betaR)] 0 2.
Local Definition p4 := chain W X D Q hu (post W B X p0 fg q trB) right_beta.
Local Definition right_path := three_endpoint_paths W X new ha_p hu D
  (post W E X p ha A ell) (reverse W X ha_p hu (assoc3 W V E X h a p)) p4.
Local Definition source_to_flat := unary_map_span W E ha A fb_a ell
  (reverse W E fb_a ha (post W V E a fb h trV)).
Local Definition total_path := chain W E A fb_a fba source_to_flat (assoc3 W J V E f b a).
Definition normalized_source_alignment_type :=
  eqq W X D flat left_path (chain W X D new flat right_path (post W E X p A fba total_path)).
End Source.

Local Definition parameters :=
  [star;star;star;star;star;star;
   mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 0) (v 2);mapT (v 2) (v 3);
   mapT (v 1) (v 3);mapT (v 0) (v 3);mapT (v 3) (v 4);mapT (v 4) (v 5);mapT (v 0) (v 4);
   eqm (v 0) (v 4) (thenm (v 0) (v 3) (v 4) (v 11) (v 12)) (v 14);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 9)) (v 10);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 8) (v 9)) (v 11);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 6) (v 7)) (v 8);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 6) (v 10)) (v 11);
   normalized_source_relation
     (v 0) (v 1) (v 2) (v 3) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 16) (v 17) (v 18) (v 19)].

Local Definition goal := normalized_source_alignment_type (v 0) (v 1) (v 2) (v 3) (v 4)
  (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19).
Local Lemma coherence : coherent (tel_ctx parameters) (lower_ty (length parameters) goal).
Proof. apply (coherent_b_sound 80). vm_compute. reflexivity. Qed.

Definition normalized_source_alignment W J B V E X f g q d b h a p A ell betaL betaR trB trV same :=
  gencoh parameters goal [W;J;B;V;E;X;f;g;q;d;b;h;a;p;A;ell;betaL;betaR;trB;trV;same].

Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof. apply (run_sound [] 80 [] _ empty); vm_compute; reflexivity. Qed.

Local Lemma formed : derivable [] (j_ty (tel_ctx parameters) (lower_ty (length parameters) goal)).
Proof. apply (run_at_sound [] 80 100 _ _ context_typed); vm_compute; reflexivity. Qed.

Theorem normalized_source_alignment_typed Σ Γ W J B V E X f g q d b h a p A ell betaL betaR trB trV same :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W J)) ->
  derivable Σ (j_tm Γ g (mapT J B)) ->
  derivable Σ (j_tm Γ q (mapT W B)) ->
  derivable Σ (j_tm Γ d (mapT B V)) ->
  derivable Σ (j_tm Γ b (mapT J V)) ->
  derivable Σ (j_tm Γ h (mapT W V)) ->
  derivable Σ (j_tm Γ a (mapT V E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ A (mapT W E)) ->
  derivable Σ (j_tm Γ ell (eqm W E (thenm W V E h a) A)) ->
  derivable Σ (j_tm Γ betaL (eqm J V (thenm J B V g d) b)) ->
  derivable Σ (j_tm Γ betaR (eqm W V (thenm W B V q d) h)) ->
  derivable Σ (j_tm Γ trB (eqm W B (thenm W J B f g) q)) ->
  derivable Σ (j_tm Γ trV (eqm W V (thenm W J V f b) h)) ->
  derivable Σ (j_tm Γ same (normalized_source_relation W J B V f g q d b h betaL betaR trB trV)) ->
  derivable Σ (j_tm Γ (normalized_source_alignment W J B V E X f g q d b h a p A ell betaL betaR trB trV same)
    (normalized_source_alignment_type W J B V E X f g q d b h a p A ell betaL betaR trB trV)).
Proof.
  intros Wt Jt Bt Vt Et Xt ft gt qt dt bt ht a_type pt At ellt betaLt betaRt trBt trVt samet.
  set (ctx := tel_ctx parameters).
  set (T := lower_ty (length parameters) goal).
  set (args := [same;trV;trB;betaR;betaL;ell;A;p;a;h;b;d;q;g;f;X;E;V;B;J;W]).
  pose proof (derivable_registry_extension [] Σ _ formed) as model.
  change (derivable Σ (j_tm Γ (coh ctx T args) (normalized_source_alignment_type W J B V E X f g q d b h a p A ell betaL betaR trB trV))).
  replace (normalized_source_alignment_type W J B V E X f g q d b h a p A ell betaL betaR trB trV) with (T[^args]) by (vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact model|apply coherence|].
  apply substitution_iff. split; [exact (Presupposition.type_context _ _ _ model)|].
  unfold args, ctx, parameters.
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
