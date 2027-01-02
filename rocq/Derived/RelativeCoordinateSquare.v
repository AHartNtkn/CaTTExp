(* Project a carrier square assembled from two relative maps and a pointwise change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ProductProjectionTyping CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  DiagonalPathComparison GenericTemplateInstantiation JudgmentPresentations LastRelativeMapEquationSyntax PasteSubstitution
  Presupposition PullbackConeBaseNaturality PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import RelativeMapPathEquations RelativeMapPathPasting.
Import ListNotations.
Local Abbreviation v := var.

Module Reverse.
Local Definition parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 6);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 3)) (v 6);
   map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8) (v 9) (v 7)].
Local Definition goal :=
  map_path_projection_type (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (v 6) (v 9) (v 8)
    (reverse_map_equality (v 0) (v 1) (v 4) (v 5) (v 7)).
Definition map_path_projection_reverse W B C p a b z path eA eB h :=
  gencoh parameters goal [W;B;C;p;a;b;z;path;eA;eB;h].
Local Lemma empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem map_path_projection_reverse_typed Σ Γ W B C p a b z path eA eB h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ p (mapT B C)) -> derivable Σ (j_tm Γ a (mapT W B)) ->
  derivable Σ (j_tm Γ b (mapT W B)) -> derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ path (eqm W B a b)) ->
  derivable Σ (j_tm Γ eA (eqm W C (thenm W B C a p) z)) ->
  derivable Σ (j_tm Γ eB (eqm W C (thenm W B C b p) z)) ->
  derivable Σ (j_tm Γ h (map_path_projection_type W B C p a b z eA eB path)) ->
  derivable Σ (j_tm Γ (map_path_projection_reverse W B C p a b z path eA eB h)
    (map_path_projection_type W B C p b a z eB eA (reverse_map_equality W B a b path))).
Proof.
  intros Wt Bt Ct pt at_ bt zt patht eAt eBt ht.
  set (D := tel_ctx parameters).
  set (T := lower_ty 11 goal).
  set (args := [h;eB;eA;path;z;b;a;p;C;B;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 56 [] _ empty). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D T args) (T[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 42); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
End Reverse.

Section Square.
Context (W H J B C f g p f1 g1 a b z x y eA eB eF eG fa gb fx gy change l r c : tm).
Local Definition lhs := thenm W H B f f1.
Local Definition rhs := thenm W J B g g1.
Local Definition on x' := thenm W B C x' p.
Local Definition chain := cylinder_endpoint_chain W B.
Local Definition back := reverse_map_equality W B rhs b gb.
Local Definition first := chain lhs a b fa change.
Local Definition path := chain lhs b rhs first back.
Local Definition left_route := relative_map_equation_right W H B C f p f1 z x eF fx.
Local Definition right_route := relative_map_equation_right W J B C g p g1 z y eG gy.
Local Definition reverse_project :=
  Reverse.map_path_projection_reverse W B C p rhs b z gb right_route eB r.
Local Definition prefix :=
  map_path_projection_paste W B C p lhs a b z fa change left_route eA eB l c.

Definition relative_coordinate_square :=
  map_path_projection_paste W B C p lhs b rhs z first back left_route eB right_route prefix reverse_project.
Definition relative_coordinate_square_type :=
  map_path_projection_type W B C p lhs rhs z left_route right_route path.

Theorem relative_coordinate_square_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ J star) ->
  derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (mapT W H)) -> derivable Σ (j_tm Γ g (mapT W J)) ->
  derivable Σ (j_tm Γ p (mapT B C)) -> derivable Σ (j_tm Γ f1 (mapT H B)) -> derivable Σ (j_tm Γ g1 (mapT J B)) ->
  derivable Σ (j_tm Γ a (mapT W B)) -> derivable Σ (j_tm Γ b (mapT W B)) -> derivable Σ (j_tm Γ z (mapT W C)) ->
  derivable Σ (j_tm Γ eA (eqm W C (on a) z)) -> derivable Σ (j_tm Γ eB (eqm W C (on b) z)) ->
  derivable Σ (j_tm Γ fa (eqm W B lhs a)) -> derivable Σ (j_tm Γ gb (eqm W B rhs b)) ->
  derivable Σ (j_tm Γ change (eqm W B a b)) ->
  derivable Σ (j_tm Γ l (relative_map_equation_naturality_type W H B C f p a f1 z x eA eF fa fx)) ->
  derivable Σ (j_tm Γ r (relative_map_equation_naturality_type W J B C g p b g1 z y eB eG gb gy)) ->
  derivable Σ (j_tm Γ c (map_path_projection_type W B C p a b z eA eB change)) ->
  derivable Σ (j_tm Γ relative_coordinate_square relative_coordinate_square_type).
Proof.
  intros registry Wt Ht Jt Bt Ct ft gt pt f1t g1t at_ bt zt eAt eBt fa_t gb_t change_t lt rt ct.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Bt ft f1t) as lhs_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Bt gt g1t) as rhs_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Ct lhs_t pt) as lhs_on_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Ct rhs_t pt) as rhs_on_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry lt)) as l_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as r_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ l_type) as (_ & left_new_t & left_t & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ r_type) as (_ & right_new_t & right_t & _).
  pose proof (Reverse.map_path_projection_reverse_typed Σ Γ W B C p rhs b z gb right_route eB r
    Wt Bt Ct pt rhs_t bt zt gb_t right_t eBt rt) as final.
  pose proof (map_path_projection_paste_typed Σ Γ W B C p lhs a b z fa change left_route eA eB l c
    Wt Bt Ct pt lhs_t at_ bt zt fa_t change_t left_t eAt eBt lt ct) as first_projected.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W B lhs a b fa change Wt Bt lhs_t at_ bt fa_t change_t) as first_t.
  pose proof (reverse_map_equality_typed Σ Γ W B rhs b gb Wt Bt rhs_t bt gb_t) as back_t.
  exact (map_path_projection_paste_typed Σ Γ W B C p lhs b rhs z first back left_route eB right_route prefix reverse_project
    Wt Bt Ct pt lhs_t bt rhs_t zt first_t back_t left_t eBt right_t first_projected final).
Qed.
End Square.
