(* The pullback square at a map is natural in an equality of maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  CompleteSubstitution ConeSubstitution EqualityPointElimination PasteSubstitution Presupposition PullbackSquareAt
  RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Facts Require Import CylinderEquationAnchoredReconstruction PullbackSquareSubstitution DiagonalPathSubstitution.
Import ListNotations.
Local Abbreviation v := var.

Section Naturality.
Context (W U E S X e q p t sq m n h : tm).
Local Definition left x := thenm W E X (thenm W U E x e) p.
Local Definition right x := thenm W S X (thenm W U S x q) t.
Local Definition post Y f g :=
  term (postc (Cel (Hm W Y (thenm W U Y m f) (thenm W U Y n f))
    (term (postc (Cel (Hm W U m n) h) Y f))) X g).
Local Definition square x := pullback_square_at W U E S X x e q p t sq.
Definition pullback_square_at_path_type :=
  eqq W X (left m) (right m) (square m)
    (cylinder_endpoint_chain W X (left m) (right n) (right m)
      (cylinder_endpoint_chain W X (left m) (left n) (right n) (post E e p) (square n))
      (reverse_map_equality W X (right m) (right n) (post S q t))).
End Naturality.

Local Definition params :=
  [star;star;star;star;star;mapT (v 1) (v 2);mapT (v 1) (v 3);
   mapT (v 2) (v 4);mapT (v 3) (v 4);eqm (v 1) (v 4)
     (thenm (v 1) (v 2) (v 4) (v 5) (v 7)) (thenm (v 1) (v 3) (v 4) (v 6) (v 8));
   mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 10) (v 11)].
Local Definition template :=
  pullback_square_at_path_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Definition double_post_parameters :=
  [star;star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2);mapT (v 2) (v 3)].
Local Definition double_post_identity_type W U E X m e p :=
  let a := thenm W E X (thenm W U E m e) p in
  let id := reflT (mapT W U) m in
  eqq W X a a (post W U X m m id E e p) (reflT (mapT W X) a).
Local Definition double_post_identity W U E X m e p :=
  gencoh double_post_parameters (double_post_identity_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;U;E;X;m;e;p].
Local Definition center_params :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);eqm (v 0) (v 1) (v 2) (v 2);eqm (v 0) (v 1) (v 3) (v 3);
   eqq (v 0) (v 1) (v 2) (v 2) (v 5) (reflT (mapT (v 0) (v 1)) (v 2));
   eqq (v 0) (v 1) (v 3) (v 3) (v 6) (reflT (mapT (v 0) (v 1)) (v 3))].
Local Definition center_type W X a b sq e f :=
  eqq W X a b sq
    (cylinder_endpoint_chain W X a b b (cylinder_endpoint_chain W X a a b e sq)
      (reverse_map_equality W X b b f)).
Local Definition center_fill W X a b sq e f he hf :=
  gencoh center_params (center_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W;X;a;b;sq;e;f;he;hf].

Local Definition motive W U E S X e q p t sq m :=
  pullback_square_at_path_type (wk 2 W) (wk 2 U) (wk 2 E) (wk 2 S) (wk 2 X)
    (wk 2 e) (wk 2 q) (wk 2 p) (wk 2 t) (wk 2 sq) (wk 2 m) (v 1) (v 0).
Local Definition instance W U E S X e q p t sq m n h :=
  let id := reflT (mapT W U) m in
  con (ordinary_motive (ePt true 1 (mapT W U) m)) (motive W U E S X e q p t sq m)
    (center_fill W X (left W U E X e p m) (right W U S X q t m) (square W U E S X e q p t sq m)
      (post W U X m m id E e p) (post W U X m m id S q t)
      (double_post_identity W U E X m e p) (double_post_identity W U S X m q t)) [h;n].

Local Definition term_template := instance (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma instance_typed : derivable [] (j_tm (tel_ctx params) term_template template).
Proof. apply (run_sound [] 85 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma square_substitution rho W U E S X m e q p t sq :
  sub rho (pullback_square_at W U E S X m e q p t sq) =
  pullback_square_at (sub rho W) (sub rho U) (sub rho E) (sub rho S) (sub rho X)
    (sub rho m) (sub rho e) (sub rho q) (sub rho p) (sub rho t) (sub rho sq).
Proof.
  unfold pullback_square_at.
  rewrite subst_three, subst_mH, !subst_assoc3, subst_wh, !subst_thenm.
  reflexivity.
Qed.

Local Lemma type_substitution rho W U E S X e q p t sq m n h :
  sub_ty rho (pullback_square_at_path_type W U E S X e q p t sq m n h) =
  pullback_square_at_path_type (sub rho W) (sub rho U) (sub rho E) (sub rho S) (sub rho X)
    (sub rho e) (sub rho q) (sub rho p) (sub rho t) (sub rho sq) (sub rho m) (sub rho n) (sub rho h).
Proof.
  unfold pullback_square_at_path_type, left, right, square, post.
  rewrite subst_eqq, !CylinderEquationAnchoredReconstruction.chain_sub, reverse_map_equality_substitution.
  now rewrite !square_substitution, !DiagonalPathSubstitution.post_equation_substitution, !subst_thenm.
Qed.

Definition pullback_square_at_path W U E S X e q p t sq m n h :=
  term_template[! [h;n;m;sq;t;p;q;e;X;S;E;U;W]].

Theorem pullback_square_at_path_typed Σ Γ W U E S X e q p t sq m n h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ q (mapT U S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ sq (eqm U X (thenm U E X e p) (thenm U S X q t))) ->
  derivable Σ (j_tm Γ m (mapT W U)) -> derivable Σ (j_tm Γ n (mapT W U)) -> derivable Σ (j_tm Γ h (eqm W U m n)) ->
  derivable Σ (j_tm Γ (pullback_square_at_path W U E S X e q p t sq m n h)
    (pullback_square_at_path_type W U E S X e q p t sq m n h)).
Proof.
  intros registry Wt Ut Et St Xt et qt pt tt sqt mt nt ht.
  pose proof (derivable_registry_extension [] Σ _ instance_typed) as typed.
  assert (args : derivable Σ (j_sub Γ [h;n;m;sq;t;p;q;e;X;S;E;U;W] (tel_ctx params))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args typed) as result.
  unfold pullback_square_at_path, template in *.
  now rewrite type_substitution in result.
Qed.
