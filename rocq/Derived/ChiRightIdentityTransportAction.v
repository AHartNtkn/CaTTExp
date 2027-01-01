From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import Substitution.
(* Collapse consecutive moves after precomposition by an identity. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  FibrationUnaryWhiskering DirectedArrowEquality EqualityTelescopeFormation GenericTemplateInstantiation LiftArrowTransformEquations
  Presupposition PullbackLiftTotalArrow ProductProjectionTyping PullbackSquarePastingLaws
  JudgmentPresentations ResultTypeFormation RunSound SubstitutionJudgment TermFormation TypedRenaming UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.

Lemma lowered_template_identity n A :
  (lower_ty (S n) A)[^ids (S n)] = lower_ty (S n) A.
Proof.
  unfold lower_ty. rewrite ren_ty_as_sub.
  apply sub_ty_comp.
  intro i.
  change (at_ (ids (S n)) (S n - 1 - i) = var (S n - 1 - i)).
  apply at_ids. lia.
Qed.

Section Action.
Context (variance : sign) (side : side)
  (W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation a1 := (thenm W W X I a).
Local Abbreviation b1 := (thenm W W X I b).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Abbreviation chain := (cylinder_endpoint_chain W X).
Local Definition source_route :=
  chain a5 a4 a l5 (chain a4 a3 a l4 (chain a3 a2 a l3 (chain a2 a1 a l2 (unit_l W X a)))).
Local Definition target_route :=
  chain b5 b4 b r5 (chain b4 b3 b r4 (chain b3 b2 b r3 (chain b2 b1 b r2 (unit_l W X b)))).
Local Definition raw x :=
  move a4 b4 a5 b5 l5 r5 (move a3 b3 a4 b4 l4 r4 (move a2 b2 a3 b3 l3 r3
    (move a1 b1 a2 b2 l2 r2 (pre_lift_cell variance side W W X I a b x)))).
Local Definition canonical := move a b a5 b5 L R.
Definition identity_transport_arrow_type x := eqT (arrv variance side W X a5 b5) (raw x) (canonical x).
End Action.

Local Definition parameters variance side :=
  let I x := thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v x) in
  let Q i j := eqm (v 0) (v 1) (v i) (v j) in
  let F := mapT (v 0) (v 1) in
  let chain := cylinder_endpoint_chain (v 0) (v 1) in
  let route a a2 a3 a4 a5 l2 l3 l4 l5 :=
    chain (v a5) (v a4) (v a) (v l5)
      (chain (v a4) (v a3) (v a) (v l4)
        (chain (v a3) (v a2) (v a) (v l3) (chain (v a2) (I a) (v a) (v l2) (unit_l (v 0) (v 1) (v a))))) in
  [star;star;F;F;F;F;F;F;F;F;F;F;
   eqm (v 0) (v 1) (v 4) (I 2); eqm (v 0) (v 1) (v 5) (I 3);
   Q 6 4;Q 7 5;Q 8 6;Q 9 7;Q 10 8;Q 11 9;Q 10 2;Q 11 3;
   eqq (v 0) (v 1) (v 10) (v 2) (route 2 4 6 8 10 12 14 16 18) (v 20);
   eqq (v 0) (v 1) (v 11) (v 3) (route 3 5 7 9 11 13 15 17 19) (v 21);
   arrv variance side (v 0) (v 1) (v 2) (v 3)].

Local Definition arrow_template variance side := lower_ty 25
  (identity_transport_arrow_type variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21) (v 24)).
Local Lemma arrow_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (arrow_template variance side)).
Proof. apply (coherent_b_sound 130). destruct variance, side; vm_compute; reflexivity. Qed.

Definition identity_transport_arrow variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x :=
  coh (tel_ctx (parameters variance side)) (arrow_template variance side)
    [x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W].

Section Equation.
Context (variance : sign) (side : side)
  (W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation a1 := (thenm W W X I a).
Local Abbreviation b1 := (thenm W W X I b).
Local Abbreviation move := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Abbreviation move2 := (move a1 b1 a2 b2 l2 r2).
Local Abbreviation move3 := (move a2 b2 a3 b3 l3 r3).
Local Abbreviation move4 := (move a3 b3 a4 b4 l4 r4).
Local Abbreviation pre := (pre_lift_cell variance side W W X I a b).
Local Abbreviation T := (arrv variance side W X a5 b5).
Local Abbreviation transport := (lift_transport_arrow_equation variance side W X).
Local Abbreviation raw := (raw variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5).
Local Abbreviation can := (canonical variance side W X a b a5 b5 L R).
Local Abbreviation adj := (identity_transport_arrow variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR).
Local Definition raw_path :=
  let p1 := pre_lift_arrow_equation variance side W W X I a b x y e in
  let p2 := transport a1 b1 a2 b2 l2 r2 (pre x) (pre y) p1 in
  let p3 := transport a2 b2 a3 b3 l3 r3 (move2 (pre x)) (move2 (pre y)) p2 in
  let p4 := transport a3 b3 a4 b4 l4 r4 (move3 (move2 (pre x))) (move3 (move2 (pre y))) p3 in
  transport a4 b4 a5 b5 l5 r5 (move4 (move3 (move2 (pre x)))) (move4 (move3 (move2 (pre y)))) p4.
Definition identity_transport_equation_type :=
  eqT (eqT T (can x) (can y))
    (rebase_directed_equation variance side W X a5 b5 (raw x) (can x) (raw y) (can y) (adj x) raw_path (adj y))
    (transport a b a5 b5 L R x y e).
End Equation.

Local Definition equation_parameters variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  parameters variance side ++ [A;eqT A (v 24) (v 25)].
Local Definition equation_template variance side := lower_ty 27
  (identity_transport_equation_type variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21)
    (v 22) (v 23) (v 24) (v 25) (v 26)).
Local Lemma equation_coherent variance side : side_holds (s_coherent (tel_ctx (equation_parameters variance side)) (equation_template variance side)).
Proof. apply (coherent_b_sound 150). destruct variance, side; vm_compute; reflexivity. Qed.

Definition identity_transport_equation variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e :=
  coh (tel_ctx (equation_parameters variance side)) (equation_template variance side) [e;y;x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W].


Lemma identity_transport_raw_path_typed Sigma Gamma variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 x y e :
  let a1 := thenm W W X (id_ob W) a in
  let b1 := thenm W W X (id_ob W) b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma a2 (mapT W X)) -> derivable Sigma (j_tm Gamma b2 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a3 (mapT W X)) -> derivable Sigma (j_tm Gamma b3 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a4 (mapT W X)) -> derivable Sigma (j_tm Gamma b4 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a5 (mapT W X)) -> derivable Sigma (j_tm Gamma b5 (mapT W X)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X a2 a1)) -> derivable Sigma (j_tm Gamma r2 (eqm W X b2 b1)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X a3 a2)) -> derivable Sigma (j_tm Gamma r3 (eqm W X b3 b2)) ->
  derivable Sigma (j_tm Gamma l4 (eqm W X a4 a3)) -> derivable Sigma (j_tm Gamma r4 (eqm W X b4 b3)) ->
  derivable Sigma (j_tm Gamma l5 (eqm W X a5 a4)) -> derivable Sigma (j_tm Gamma r5 (eqm W X b5 b4)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma y (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma e (eqT (arrv variance side W X a b) x y)) ->
  derivable Sigma (j_tm Gamma
    (raw_path variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 x y e)
    (eqT (arrv variance side W X a5 b5)
      (raw variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 x)
      (raw variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 y))).
Proof.
  intros a1 b1 registry W_type X_type a_type b_type a2_type b2_type a3_type b3_type a4_type b4_type a5_type b5_type
    l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type x_type y_type e_type.
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity.
  pose proof (thenm_typed Sigma Gamma W W X (id_ob W) a W_type W_type X_type identity a_type) as a1_type.
  pose proof (thenm_typed Sigma Gamma W W X (id_ob W) b W_type W_type X_type identity b_type) as b1_type.
  pose proof (pre_lift_arrow_equation_typed Sigma Gamma variance side W W X (id_ob W) a b x y e
    W_type W_type X_type identity a_type b_type x_type y_type e_type) as pre_typed.
  unfold raw_path, raw.
  eapply lift_transport_arrow_equation_typed; try eassumption.
  eapply lift_transport_arrow_equation_typed; try eassumption.
  eapply lift_transport_arrow_equation_typed; try eassumption.
  exact (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a1 b1 a2 b2 l2 r2 _ _ _
    registry W_type X_type a1_type b1_type a2_type b2_type l2_type r2_type pre_typed).
Qed.

Local Lemma identity_transport_arrow_type_formed Sigma Gamma variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R x :
  let a1 := thenm W W X (id_ob W) a in
  let b1 := thenm W W X (id_ob W) b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma a2 (mapT W X)) -> derivable Sigma (j_tm Gamma b2 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a3 (mapT W X)) -> derivable Sigma (j_tm Gamma b3 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a4 (mapT W X)) -> derivable Sigma (j_tm Gamma b4 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a5 (mapT W X)) -> derivable Sigma (j_tm Gamma b5 (mapT W X)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X a2 a1)) -> derivable Sigma (j_tm Gamma r2 (eqm W X b2 b1)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X a3 a2)) -> derivable Sigma (j_tm Gamma r3 (eqm W X b3 b2)) ->
  derivable Sigma (j_tm Gamma l4 (eqm W X a4 a3)) -> derivable Sigma (j_tm Gamma r4 (eqm W X b4 b3)) ->
  derivable Sigma (j_tm Gamma l5 (eqm W X a5 a4)) -> derivable Sigma (j_tm Gamma r5 (eqm W X b5 b4)) ->
  derivable Sigma (j_tm Gamma L (eqm W X a5 a)) -> derivable Sigma (j_tm Gamma R (eqm W X b5 b)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side W X a b)) ->
  derivable Sigma (j_ty Gamma (identity_transport_arrow_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R x)).
Proof.
  intros a1 b1 registry W_type X_type a_type b_type a2_type b2_type a3_type b3_type a4_type b4_type a5_type b5_type
    l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type L_type R_type x_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X a b x registry x_type) as point.
  pose proof (identity_transport_raw_path_typed Sigma Gamma variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5
    l2 r2 l3 r3 l4 r4 l5 r5 x x _ registry W_type X_type a_type b_type a2_type b2_type
    a3_type b3_type a4_type b4_type a5_type b5_type l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type x_type x_type point)
    as raw_path_typed.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a b a5 b5 L R x x _
    registry W_type X_type a_type b_type a5_type b5_type L_type R_type point) as moved_path_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry raw_path_typed)) as raw_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry moved_path_typed)) as moved_type.
  unfold identity_transport_arrow_type, canonical.
  destruct variance, side;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ raw_type) as [left _];
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ moved_type) as [right _];
    exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ registry left)) left right).
Qed.

Local Lemma arrow_context_formed variance side :
  derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  apply (run_sound [] 95 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma arrow_template_instantiation variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x :
  (arrow_template variance side)[^[x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W]] = identity_transport_arrow_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R x.
Proof.
  destruct variance, side;
    lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Local Lemma arrow_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (arrow_template variance side)).
Proof.
  pose proof (arrow_context_formed variance side) as frame.
  assert (shape : arrow_template variance side =
    identity_transport_arrow_type variance side (v 24) (v 23) (v 22) (v 21)
      (v 20) (v 19) (v 18) (v 17) (v 16) (v 15) (v 14) (v 13)
      (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 0)).
  { transitivity ((arrow_template variance side)[^ids 25]).
    - symmetry. apply lowered_template_identity.
    - apply arrow_template_instantiation. }
  rewrite shape.
  apply identity_transport_arrow_type_formed.
  all: first [exact no_definitions |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      pose proof (variable_derivable [] _ j _ frame eq_refl) as located; exact located
    end | destruct variance, side; exact (variable_derivable [] _ 0 _ frame eq_refl)].
Qed.

Theorem identity_transport_arrow_typed Sigma Gamma variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x :
  let a1 := thenm W W X (id_ob W) a in
  let b1 := thenm W W X (id_ob W) b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma a2 (mapT W X)) -> derivable Sigma (j_tm Gamma b2 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a3 (mapT W X)) -> derivable Sigma (j_tm Gamma b3 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a4 (mapT W X)) -> derivable Sigma (j_tm Gamma b4 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a5 (mapT W X)) -> derivable Sigma (j_tm Gamma b5 (mapT W X)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X a2 a1)) -> derivable Sigma (j_tm Gamma r2 (eqm W X b2 b1)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X a3 a2)) -> derivable Sigma (j_tm Gamma r3 (eqm W X b3 b2)) ->
  derivable Sigma (j_tm Gamma l4 (eqm W X a4 a3)) -> derivable Sigma (j_tm Gamma r4 (eqm W X b4 b3)) ->
  derivable Sigma (j_tm Gamma l5 (eqm W X a5 a4)) -> derivable Sigma (j_tm Gamma r5 (eqm W X b5 b4)) ->
  derivable Sigma (j_tm Gamma L (eqm W X a5 a)) -> derivable Sigma (j_tm Gamma R (eqm W X b5 b)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma pL (eqq W X a5 a
    (source_route W X a a2 a3 a4 a5 l2 l3 l4 l5) L)) ->
  derivable Sigma (j_tm Gamma pR (eqq W X b5 b
    (target_route W X b b2 b3 b4 b5 r2 r3 r4 r5) R)) ->
  derivable Sigma (j_tm Gamma (identity_transport_arrow variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x)
    (identity_transport_arrow_type variance side
      W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R x)).
Proof.
  intros a1 b1 W_type X_type a_type b_type a2_type b2_type a3_type b3_type a4_type b4_type a5_type b5_type
    l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type L_type R_type x_type pL_type pR_type.
  set (args := [x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W]).
  assert (instance : (arrow_template variance side)[^args] = identity_transport_arrow_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R x).
  { apply arrow_template_instantiation. }
  rewrite <- instance.
  unfold identity_transport_arrow. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (arrow_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply arrow_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, parameters, source_route, target_route in *.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma identity_transport_equation_type_formed Sigma Gamma variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e :
  let a1 := thenm W W X (id_ob W) a in
  let b1 := thenm W W X (id_ob W) b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma a2 (mapT W X)) -> derivable Sigma (j_tm Gamma b2 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a3 (mapT W X)) -> derivable Sigma (j_tm Gamma b3 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a4 (mapT W X)) -> derivable Sigma (j_tm Gamma b4 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a5 (mapT W X)) -> derivable Sigma (j_tm Gamma b5 (mapT W X)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X a2 a1)) -> derivable Sigma (j_tm Gamma r2 (eqm W X b2 b1)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X a3 a2)) -> derivable Sigma (j_tm Gamma r3 (eqm W X b3 b2)) ->
  derivable Sigma (j_tm Gamma l4 (eqm W X a4 a3)) -> derivable Sigma (j_tm Gamma r4 (eqm W X b4 b3)) ->
  derivable Sigma (j_tm Gamma l5 (eqm W X a5 a4)) -> derivable Sigma (j_tm Gamma r5 (eqm W X b5 b4)) ->
  derivable Sigma (j_tm Gamma L (eqm W X a5 a)) -> derivable Sigma (j_tm Gamma R (eqm W X b5 b)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma pL (eqq W X a5 a
    (source_route W X a a2 a3 a4 a5 l2 l3 l4 l5) L)) ->
  derivable Sigma (j_tm Gamma pR (eqq W X b5 b
    (target_route W X b b2 b3 b4 b5 r2 r3 r4 r5) R)) ->
  derivable Sigma (j_tm Gamma y (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma e (eqT (arrv variance side W X a b) x y)) ->
  derivable Sigma (j_ty Gamma (identity_transport_equation_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e)).
Proof.
  intros a1 b1 registry W_type X_type a_type b_type a2_type b2_type a3_type b3_type a4_type b4_type a5_type b5_type
    l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type L_type R_type x_type pL_type pR_type y_type e_type.
  pose proof (identity_transport_raw_path_typed Sigma Gamma variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5
    l2 r2 l3 r3 l4 r4 l5 r5 x y e registry W_type X_type a_type b_type a2_type b2_type
    a3_type b3_type a4_type b4_type a5_type b5_type l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type
    x_type y_type e_type) as computed.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a b a5 b5 L R x y e
    registry W_type X_type a_type b_type a5_type b5_type L_type R_type e_type) as canonical.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5
    l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x W_type X_type a_type b_type a2_type b2_type
    a3_type b3_type a4_type b4_type a5_type b5_type l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type
    L_type R_type x_type pL_type pR_type) as left.
  pose proof (identity_transport_arrow_typed Sigma Gamma variance side W X a b a2 b2 a3 b3 a4 b4 a5 b5
    l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR y W_type X_type a_type b_type a2_type b2_type
    a3_type b3_type a4_type b4_type a5_type b5_type l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type
    L_type R_type y_type pL_type pR_type) as right.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry computed)) as computed_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canonical)) as canonical_formed.
  unfold identity_transport_arrow_type in left, right.
  unfold identity_transport_equation_type.
  apply equality_type_formation_at_last_gap; try assumption.
  destruct variance, side;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ computed_formed) as [raw_x raw_y];
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ canonical_formed) as [can_x can_y];
    lazymatch type of raw_x with
    | derivable _ (j_tm _ (raw ?sgn ?sd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _) =>
      exact (rebase_directed_equation_typed Sigma Gamma sgn sd W X a5 b5 _ _ _ _ _ _ _
        registry W_type X_type a5_type b5_type raw_x can_x raw_y can_y left computed right)
    end.
Qed.

Local Lemma equation_context_formed variance side :
  derivable [] (j_ctx (tel_ctx (equation_parameters variance side))).
Proof.
  apply (run_sound [] 95 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma equation_template_instantiation variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e :
  (equation_template variance side)[^[e;y;x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W]] = identity_transport_equation_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e.
Proof.
  destruct variance, side;
    lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Local Lemma equation_formed variance side :
  derivable [] (j_ty (tel_ctx (equation_parameters variance side)) (equation_template variance side)).
Proof.
  pose proof (equation_context_formed variance side) as frame.
  assert (shape : equation_template variance side =
    identity_transport_equation_type variance side (v 26) (v 25) (v 24) (v 23)
      (v 22) (v 21) (v 20) (v 19) (v 18) (v 17) (v 16) (v 15)
      (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
      (v 4) (v 3) (v 2) (v 1) (v 0)).
  { transitivity ((equation_template variance side)[^ids 27]).
    - symmetry. apply lowered_template_identity.
    - apply equation_template_instantiation. }
  rewrite shape.
  apply identity_transport_equation_type_formed.
  all: first [exact no_definitions |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      pose proof (variable_derivable [] _ j _ frame eq_refl) as located; exact located
    end |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      destruct variance, side; exact (variable_derivable [] _ j _ frame eq_refl)
    end].
Qed.

Theorem identity_transport_equation_typed Sigma Gamma variance side
  W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e :
  let a1 := thenm W W X (id_ob W) a in
  let b1 := thenm W W X (id_ob W) b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma a2 (mapT W X)) -> derivable Sigma (j_tm Gamma b2 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a3 (mapT W X)) -> derivable Sigma (j_tm Gamma b3 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a4 (mapT W X)) -> derivable Sigma (j_tm Gamma b4 (mapT W X)) ->
  derivable Sigma (j_tm Gamma a5 (mapT W X)) -> derivable Sigma (j_tm Gamma b5 (mapT W X)) ->
  derivable Sigma (j_tm Gamma l2 (eqm W X a2 a1)) -> derivable Sigma (j_tm Gamma r2 (eqm W X b2 b1)) ->
  derivable Sigma (j_tm Gamma l3 (eqm W X a3 a2)) -> derivable Sigma (j_tm Gamma r3 (eqm W X b3 b2)) ->
  derivable Sigma (j_tm Gamma l4 (eqm W X a4 a3)) -> derivable Sigma (j_tm Gamma r4 (eqm W X b4 b3)) ->
  derivable Sigma (j_tm Gamma l5 (eqm W X a5 a4)) -> derivable Sigma (j_tm Gamma r5 (eqm W X b5 b4)) ->
  derivable Sigma (j_tm Gamma L (eqm W X a5 a)) -> derivable Sigma (j_tm Gamma R (eqm W X b5 b)) ->
  derivable Sigma (j_tm Gamma x (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma pL (eqq W X a5 a
    (source_route W X a a2 a3 a4 a5 l2 l3 l4 l5) L)) ->
  derivable Sigma (j_tm Gamma pR (eqq W X b5 b
    (target_route W X b b2 b3 b4 b5 r2 r3 r4 r5) R)) ->
  derivable Sigma (j_tm Gamma y (arrv variance side W X a b)) ->
  derivable Sigma (j_tm Gamma e (eqT (arrv variance side W X a b) x y)) ->
  derivable Sigma (j_tm Gamma (identity_transport_equation variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e)
    (identity_transport_equation_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e)).
Proof.
  intros a1 b1 W_type X_type a_type b_type a2_type b2_type a3_type b3_type a4_type b4_type a5_type b5_type
    l2_type r2_type l3_type r3_type l4_type r4_type l5_type r5_type L_type R_type x_type pL_type pR_type y_type e_type.
  set (args := [e;y;x;pR;pL;R;L;r5;l5;r4;l4;r3;l3;r2;l2;b5;a5;b4;a4;b3;a3;b2;a2;b;a;X;W]).
  assert (instance : (equation_template variance side)[^args] = identity_transport_equation_type variance side
    W X a b a2 b2 a3 b3 a4 b4 a5 b5 l2 r2 l3 r3 l4 r4 l5 r5 L R pL pR x y e).
  { apply equation_template_instantiation. }
  rewrite <- instance.
  unfold identity_transport_equation. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (equation_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply equation_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, equation_parameters, parameters, source_route, target_route in *.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
