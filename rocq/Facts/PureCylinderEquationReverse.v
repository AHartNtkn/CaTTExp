(* The directed evaluation of an operation-free binary reversal. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualitySpanNormalization CanonicalCylinderPostcomposition CoherenceSound
  CylinderEndpointProjection CylinderEquationEvaluation CylinderMoveInverse CylinderMoveLaws CylinderPostcomposition
  DirectedArrowEquality DirectedPullbackCylinder ContractionReflexivityTyping Presupposition SubstitutionJudgment TermFormation RunSound UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition T s W J X := maps (CylinderEndpointProjection.shape s W J) X.
Section Reverse.
Context (s : side) (W J X m n p i j arrow : tm).
Local Definition A := T s W J X.
Local Definition reverse := pure_binary_span s W J X m n m p (reflT A m).
Local Definition e f x := CylinderEndpointProjection.evaluate s W J X f x.
Local Definition read f g h := cylinder_equation_evaluation s W J X f g h i j arrow.
Local Definition path f g h := CylinderEndpointProjection.evaluated_equation s W J X f g h.
Local Definition z f := term (at_arrow (Slot J i j arrow (gap_at s)) (CylinderPostcomposition.cyl s W J X f)).
Local Definition a := e m i.
Local Definition b := e m j.
Local Definition c := e n i.
Local Definition d := e n j.
Local Definition l := path m n p i.
Local Definition r := path m n p j.
Local Definition L := path n m reverse i.
Local Definition R := path n m reverse j.
Local Definition back_l := reverse_map_equality W X a c l.
Local Definition back_r := reverse_map_equality W X b d r.
Local Definition move := mv (gap_at s) (cylinder_hom s W X) c d a b (z n).
Local Definition original := move L R.
Local Definition corrected := move back_l back_r.
End Reverse.
Local Definition parameters s :=
  [star;star;star;T s (v 0) (v 1) (v 2);T s (v 0) (v 1) (v 2);
   eqT (T s (v 0) (v 1) (v 2)) (v 3) (v 4);maps [] (v 1);maps [] (v 1);cell To 0 (maps [] (v 1)) (v 6) (v 7)].
Definition endpoint_reverse_type s W J X m n p k :=
  let A := T s W J X in
  let a := e s W J X m k in let b := e s W J X n k in
  let l := path s W J X m n p k in
  eqq W X b a (path s W J X n m (pure_binary_span s W J X m n m p (reflT A m)) k)
    (reverse_map_equality W X a b l).
Local Definition endpoint_parameters s :=
  [star;star;star;T s (v 0) (v 1) (v 2);T s (v 0) (v 1) (v 2);
   eqT (T s (v 0) (v 1) (v 2)) (v 3) (v 4);maps [] (v 1)].
Definition endpoint_reverse s W J X m n p k :=
  gencoh (endpoint_parameters s) (endpoint_reverse_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W;J;X;m;n;p;k].
Definition adjustment s W J X m n p i j arrow :=
  let a := e s W J X m i in let b := e s W J X m j in
  let c := e s W J X n i in let d := e s W J X n j in
  let x := z s W J X i j arrow m in let y := z s W J X i j arrow n in
cylinder_move_congruence s W X c d a b
    (L s W J X m n p i) (R s W J X m n p j)
    (back_l s W J X m n p i) (back_r s W J X m n p j) y y
    (endpoint_reverse s W J X m n p i) (endpoint_reverse s W J X m n p j) (reflT (cellT s W X c d) y).
Definition inverse_comparison s W J X m n p i j arrow :=
  let a := e s W J X m i in let b := e s W J X m j in
  let c := e s W J X n i in let d := e s W J X n j in
  let x := z s W J X i j arrow m in let y := z s W J X i j arrow n in
  cylinder_move_inverse s W X a b c d (l s W J X m n p i) (r s W J X m n p j) x y
    (cylinder_equation_evaluation s W J X m n p i j arrow).
Definition pure_cylinder_equation_reverse_type s W J X m n p i j arrow :=
  let a := e s W J X m i in let b := e s W J X m j in
  let c := e s W J X n i in let d := e s W J X n j in
  let x := z s W J X i j arrow m in let y := z s W J X i j arrow n in
  let original := original s W J X m n p i j arrow in
  let corrected := corrected s W J X m n p i j arrow in
  let forward := cylinder_equation_evaluation s W J X m n p i j arrow in
  let adjust := adjustment s W J X m n p i j arrow in
  let inverse := inverse_comparison s W J X m n p i j arrow in
  eqT (eqT (cellT s W X a b) original x)
    (cylinder_equation_evaluation s W J X n m (reverse s W J X m n p) i j arrow)
    (directed_arrow_equality_chain Cocart s W X a b original corrected x adjust inverse).
Local Definition model s := pure_cylinder_equation_reverse_type s (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma model_coherent s : side_holds (s_coherent (tel_ctx (parameters s)) (model s)).
Proof. apply (coherent_b_sound 75); destruct s; vm_compute; reflexivity. Qed.
Definition pure_cylinder_equation_reverse s W J X m n p i j arrow :=
  coh (tel_ctx (parameters s)) (model s) [arrow;j;i;p;n;m;X;J;W].
Definition pure_cylinder_equation_reverse_instance s W J X m n p i j arrow :=
  (model s)[^ [arrow;j;i;p;n;m;X;J;W]].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma context_ok s : derivable [] (j_ctx (tel_ctx (parameters s))).
Proof. destruct s; apply (run_sound [] 24 [] _ empty_context); vm_compute; reflexivity. Qed.
Local Lemma type_after : derivable [] (j_ty (tel_ctx (parameters After)) (model After)).
Proof. apply (run_at_sound [] 60 60 _ _ (context_ok After)). vm_compute. reflexivity. Qed.
Local Lemma type_before : derivable [] (j_ty (tel_ctx (parameters Before)) (model Before)).
Proof. apply (run_at_sound [] 60 60 _ _ (context_ok Before)). vm_compute. reflexivity. Qed.
Local Lemma model_typed s : derivable [] (j_ty (tel_ctx (parameters s)) (model s)).
Proof. destruct s; [exact type_after | exact type_before]. Qed.
Theorem pure_cylinder_equation_reverse_typed Σ Γ s W J X m n p i j arrow :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (T s W J X)) -> derivable Σ (j_tm Γ n (T s W J X)) ->
  derivable Σ (j_tm Γ p (eqT (T s W J X) m n)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (pure_cylinder_equation_reverse s W J X m n p i j arrow)
    (pure_cylinder_equation_reverse_instance s W J X m n p i j arrow)).
Proof.
  intros Wt Jt Xt mt nt pt it jt atype.
  unfold pure_cylinder_equation_reverse, pure_cylinder_equation_reverse_instance.
  pose proof (derivable_registry_extension [] Σ _ (model_typed s)) as formed.
  apply reflexivity_apply_coherence; [exact formed | exact (model_coherent s) |].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
Lemma pure_cylinder_equation_reverse_instance_shape s W J X m n p i j arrow :
  pure_cylinder_equation_reverse_instance s W J X m n p i j arrow =
    pure_cylinder_equation_reverse_type s W J X m n p i j arrow.
Proof. destruct s; reflexivity. Qed.
