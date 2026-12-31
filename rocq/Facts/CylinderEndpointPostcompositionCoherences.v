(* Endpoint evaluation of the associator and postcomposition of a binary map equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPostcompositionComparisons CoherenceSound ContractionReflexivityTyping
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition Presupposition
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.

Local Abbreviation v := var.
Local Definition inputs := CylinderPostcomposition.shape.
Local Definition eval := CylinderPostcomposition.eval.
Local Definition post := CylinderPostcomposition.post.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition endpoint := cylinder_post_endpoint.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition post_eq W E X a b path p := term (postc (Cel (Hm W E a b) path) X p).
Local Definition binary_assoc_at side W J U E X g f p :=
  match side with
  | After => binary_assoc W J U E X g f p
  | Before => binary_assoc J W U E X g f p
  end.
Local Definition binary_post_eq_at side W J E X a b h p :=
  match side with
  | After => binary_post_equation W J E X a b h p
  | Before => binary_post_equation J W E X a b h p
  end.

Local Definition assoc_parameters side :=
  [star; star; star; star; star; maps (inputs side (v 0) (v 1)) (v 2);
   mapT (v 2) (v 3); mapT (v 3) (v 4); maps [] (v 1)].
Definition cylinder_endpoint_assoc_type side W J U E X g f p j :=
  let m := post side W J U E g f in
  let outer := post side W J E X m p in
  let nested := post side W J U X g (thenm U E X f p) in
  let at_outer := eval side W J X outer j in
  let at_nested := eval side W J X nested j in
  let at_g := eval side W J U g j in
  let at_m := eval side W J E m j in
  let g_f := thenm W U E at_g f in
  let outer_at := thenm W E X at_m p in
  let composed := thenm W E X g_f p in
  let nested_at := thenm W U X at_g (thenm U E X f p) in
  eqq W X at_outer at_nested (ap side W J X outer nested (binary_assoc_at side W J U E X g f p) j)
    (chain W X at_outer nested_at at_nested
      (chain W X at_outer outer_at nested_at (endpoint side W J E X m p j)
        (chain W X outer_at composed nested_at (post_eq W E X at_m g_f (endpoint side W J U E g f j) p)
          (assoc3 W U E X at_g f p)))
      (reverse W X at_nested nested_at (endpoint side W J U X g (thenm U E X f p) j))).
Definition cylinder_endpoint_assoc side W J U E X g f p j :=
  gencoh (assoc_parameters side) (cylinder_endpoint_assoc_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; J; U; E; X; g; f; p; j].

Local Definition post_parameters side :=
  [star; star; star; star; maps (inputs side (v 0) (v 1)) (v 2); maps (inputs side (v 0) (v 1)) (v 2);
   eqT (maps (inputs side (v 0) (v 1)) (v 2)) (v 4) (v 5); mapT (v 2) (v 3); maps [] (v 1)].
Definition cylinder_endpoint_post_eq_type side W J E X a b h p j :=
  let ap' := post side W J E X a p in let bp' := post side W J E X b p in
  let a' := eval side W J E a j in let b' := eval side W J E b j in
  let A := eval side W J X ap' j in let B := eval side W J X bp' j in
  let A' := thenm W E X a' p in let B' := thenm W E X b' p in
  eqq W X A B (ap side W J X ap' bp' (binary_post_eq_at side W J E X a b h p) j)
    (chain W X A B' B
      (chain W X A A' B' (endpoint side W J E X a p j) (post_eq W E X a' b' (ap side W J E a b h j) p))
      (reverse W X B B' (endpoint side W J E X b p j))).
Definition cylinder_endpoint_post_eq side W J E X a b h p j :=
  gencoh (post_parameters side) (cylinder_endpoint_post_eq_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; J; E; X; a; b; h; p; j].

Local Definition whisk_parameters side :=
  [star; star; star; star; maps (inputs side (v 0) (v 1)) (v 2); mapT (v 2) (v 3); mapT (v 2) (v 3);
   eqm (v 2) (v 3) (v 5) (v 6); maps [] (v 1)].
Local Definition binary_whisk_eq_at side W J U X m f g h :=
  match side with
  | After => binary_whisk_equation W J U X m f g h
  | Before => binary_whisk_equation J W U X m f g h
  end.
Definition cylinder_endpoint_whisk_eq_type side W J U X m f g h j :=
  let f_map := post side W J U X m f in let g_map := post side W J U X m g in
  let F := eval side W J X f_map j in let G := eval side W J X g_map j in
  let m' := eval side W J U m j in
  let F' := thenm W U X m' f in let G' := thenm W U X m' g in
  eqq W X F G (ap side W J X f_map g_map (binary_whisk_eq_at side W J U X m f g h) j)
    (chain W X F G' G (chain W X F F' G' (endpoint side W J U X m f j) (wh W U X m' f g h))
      (reverse W X G G' (endpoint side W J U X m g j))).
Definition cylinder_endpoint_whisk_eq side W J U X m f g h j :=
  gencoh (whisk_parameters side) (cylinder_endpoint_whisk_eq_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; J; U; X; m; f; g; h; j].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_endpoint_coherence Sigma Gamma D C args W_type side :=
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      destruct side; apply (run_sound [] 110 [] _ empty_context); vm_compute; reflexivity);
  apply reflexivity_apply_coherence;
    [exact formed|destruct side; apply (coherent_b_sound 105); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Theorem cylinder_endpoint_assoc_typed Sigma Gamma side W J U E X g f p j :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma J star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma g (maps (inputs side W J) U)) -> derivable Sigma (j_tm Gamma f (mapT U E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma j (maps [] J)) ->
  derivable Sigma (j_tm Gamma (cylinder_endpoint_assoc side W J U E X g f p j) (cylinder_endpoint_assoc_type side W J U E X g f p j)).
Proof.
  intros W_type J_type U_type E_type X_type g_type f_type p_type j_type.
  set (D := tel_ctx (assoc_parameters side)).
  set (C := lower_ty 9 (cylinder_endpoint_assoc_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  set (args := [j; p; f; g; X; E; U; J; W]).
  replace (cylinder_endpoint_assoc_type side W J U E X g f p j) with (C[^ args]) by (destruct side; lazy; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  check_endpoint_coherence Sigma Gamma D C args W_type side.
Qed.

Theorem cylinder_endpoint_post_eq_typed Sigma Gamma side W J E X a b h p j :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma J star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps (inputs side W J) E)) -> derivable Sigma (j_tm Gamma b (maps (inputs side W J) E)) ->
  derivable Sigma (j_tm Gamma h (eqT (maps (inputs side W J) E) a b)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma j (maps [] J)) ->
  derivable Sigma (j_tm Gamma (cylinder_endpoint_post_eq side W J E X a b h p j)
    (cylinder_endpoint_post_eq_type side W J E X a b h p j)).
Proof.
  intros W_type J_type E_type X_type a_type b_type h_type p_type j_type.
  set (D := tel_ctx (post_parameters side)).
  set (C := lower_ty 9 (cylinder_endpoint_post_eq_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  set (args := [j; p; h; b; a; X; E; J; W]).
  replace (cylinder_endpoint_post_eq_type side W J E X a b h p j) with (C[^ args]) by (destruct side; lazy; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  check_endpoint_coherence Sigma Gamma D C args W_type side.
Qed.


Theorem cylinder_endpoint_whisk_eq_typed Sigma Gamma side W J U X m f g h j :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma J star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps (inputs side W J) U)) ->
  derivable Sigma (j_tm Gamma f (mapT U X)) -> derivable Sigma (j_tm Gamma g (mapT U X)) ->
  derivable Sigma (j_tm Gamma h (eqm U X f g)) -> derivable Sigma (j_tm Gamma j (maps [] J)) ->
  derivable Sigma (j_tm Gamma (cylinder_endpoint_whisk_eq side W J U X m f g h j)
    (cylinder_endpoint_whisk_eq_type side W J U X m f g h j)).
Proof.
  intros W_type J_type U_type X_type m_type f_type g_type h_type j_type.
  set (D := tel_ctx (whisk_parameters side)).
  set (C := lower_ty 9 (cylinder_endpoint_whisk_eq_type side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  set (args := [j; h; g; f; m; X; U; J; W]).
  replace (cylinder_endpoint_whisk_eq_type side W J U X m f g h j) with (C[^ args]) by (destruct side; lazy; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  check_endpoint_coherence Sigma Gamma D C args W_type side.
Qed.
