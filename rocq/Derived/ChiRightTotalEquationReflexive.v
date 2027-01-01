From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* The explicitly transported top equation at the reflexive total path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  DirectedEndpointTransportLaws EqualityTelescopeFormation FibrationUnaryWhiskering
  LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition ProductProjectionTyping
  PullbackConeCenterComputation PullbackEndpointProjectionPasting PullbackLiftTotalArrow
  PullbackSquarePastingLaws ResultTypeFormation RunSound SphereBridgeTyping SubstitutionJudgment
  TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiOutgoingTransportReturn
  ChiRestrictionEquation ChiRightConeRebase ChiRightMoveConePaste ChiRightTotalEquationExplicit
  ChiRightTotalRebaseUnit ChiTotalRightUnitPaste ChiTotalUnitPrimitive ChiUnitTransportEquation.

(* Postcomposition of the reflexive equation of a directed arrow. *)
Module PostArrowUnit.
Import ListNotations.

Lemma post_arrow_unit_typed Sigma Gamma variance side W E X p a z m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (ChiRightConeRebase.post_unit variance side W E X p a z m)
    (ChiRightConeRebase.post_unit_type variance side W E X p a z m)).
Proof.
  intros W_type E_type X_type p_type a_type z_type m_type.
  set (args := [m;z;a;p;X;E;W]).
  set (T := lower_ty 7
    (ChiRightConeRebase.post_unit_type variance side (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))).
  assert (shape : T[^args] = ChiRightConeRebase.post_unit_type variance side W E X p a z m).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  unfold ChiRightConeRebase.post_unit, gencoh. fold T args.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma _ _ args 90 80).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, ChiRightConeRebase.post_unit_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End PostArrowUnit.

Import PostArrowUnit.
Import ListNotations.

(* Paste the unit action on the original equation and the two endpoint comparisons. *)
Module ReflexivePaste.
Local Abbreviation v := var.

Section Paste.
Context (variance : sign) (side : side) (W X a b x xm xf y ym ys yn yf L l e R act ux uy d1 d2 d3 fu : tm).
Local Abbreviation A := (arrv variance side W X a b).
Local Definition action_expansion :=
  glue (view A) [x;xm;y;ym] [(0,1,ux);(0,2,e);(2,3,uy)] 1 3.
Local Definition left_route := directed_arrow_equality_chain variance side W X a b x xf xm L l.
Local Definition right_route :=
  glue (view A) [y;ym;ys;yn;yf] [(0,1,uy);(1,2,d1);(2,3,d2);(3,4,d3)] 0 4.
Local Definition action_path :=
  glue (view A) [xf;xm;ym;ys;yn] [(0,1,l);(1,2,act);(2,3,d1);(3,4,d2)] 0 4.
Local Definition original_paste :=
  glue (view A) [xf;xf;yn;yf] [(0,1,fu);(0,2,action_path);(2,3,d3)] 1 3.
Local Definition reflexive_paste :=
  glue (view A) [x;xf;y;yf] [(0,1,L);(0,2,e);(2,3,R)] 1 3.
Definition right_total_reflexive_paste_type :=
  eqT (eqT A xf yf) reflexive_paste original_paste.
End Paste.

Local Definition parameters variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let edge i j := eqT A (v i) (v j) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);
   A;A;A;A;A;A;A;A;
   edge 4 6;edge 6 5;edge 4 7;edge 7 11;edge 5 8;edge 4 5;edge 7 8;edge 8 9;edge 9 10;edge 10 11;edge 6 6;
   eqT (edge 5 8) (v 16) (action_expansion variance side (v 0) (v 1) (v 2) (v 3)
     (v 4) (v 5) (v 7) (v 8) (v 14) (v 17) (v 18));
   eqT (edge 4 5) (left_route variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 12) (v 13)) (v 17);
   eqT (edge 7 11) (right_route variance side (v 0) (v 1) (v 2) (v 3)
     (v 7) (v 8) (v 9) (v 10) (v 11) (v 18) (v 19) (v 20) (v 21)) (v 15);
   eqT (edge 6 6) (v 22) (reflT A (v 6))].
Local Definition template variance side := lower_ty 27
  (right_total_reflexive_paste_type variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
    (v 12) (v 13) (v 14) (v 15) (v 16) (v 19) (v 20) (v 21) (v 22)).
Local Lemma paste_coherent variance side : side_holds (s_coherent (tel_ctx (parameters variance side)) (template variance side)).
Proof. apply (coherent_b_sound 140). destruct variance, side; vm_compute; reflexivity. Qed.

Definition right_total_reflexive_paste variance side W X a b x xm xf y ym ys yn yf L l e R act ux uy d1 d2 d3 fu cmpA cmpL cmpR cmpFu :=
  coh (tel_ctx (parameters variance side)) (template variance side) [cmpFu;cmpR;cmpL;cmpA;fu;d3;d2;d1;uy;ux;act;R;e;l;L;yf;yn;ys;ym;y;xf;xm;x;b;a;X;W].
Local Lemma paste_type_formed Sigma Gamma variance side W X a b x xm xf y ym ys yn yf L l e R act ux uy d1 d2 d3 fu :
  let A := arrv variance side W X a b in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma xm A) ->
  derivable Sigma (j_tm Gamma xf A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma ym A) ->
  derivable Sigma (j_tm Gamma ys A) ->
  derivable Sigma (j_tm Gamma yn A) ->
  derivable Sigma (j_tm Gamma yf A) ->
  derivable Sigma (j_tm Gamma L (eqT A x xf)) ->
  derivable Sigma (j_tm Gamma l (eqT A xf xm)) ->
  derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma R (eqT A y yf)) ->
  derivable Sigma (j_tm Gamma act (eqT A xm ym)) ->
  derivable Sigma (j_tm Gamma ux (eqT A x xm)) ->
  derivable Sigma (j_tm Gamma uy (eqT A y ym)) ->
  derivable Sigma (j_tm Gamma d1 (eqT A ym ys)) ->
  derivable Sigma (j_tm Gamma d2 (eqT A ys yn)) ->
  derivable Sigma (j_tm Gamma d3 (eqT A yn yf)) ->
  derivable Sigma (j_tm Gamma fu (eqT A xf xf)) ->
  derivable Sigma (j_ty Gamma (right_total_reflexive_paste_type variance side W X a b x xm xf y ym ys yn yf L l e R act d1 d2 d3 fu)).
Proof.
  intros A registry W_type X_type a_type b_type x_type xm_type xf_type y_type ym_type ys_type yn_type yf_type
    L_type l_type e_type R_type act_type ux_type uy_type d1_type d2_type d3_type fu_type.
  pose proof (right_move_cone_paste_typed Sigma Gamma variance side W X a b xf xm ym ys yn l act d1 d2
    W_type X_type a_type b_type xf_type xm_type ym_type ys_type yn_type l_type act_type d1_type d2_type) as grouped.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry grouped)) as grouped_formed.
  assert (action_typed : derivable Sigma (j_tm Gamma
    (action_path variance side W X a b xm xf ym ys yn l act d1 d2) (eqT A xf yn))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ grouped_formed)). }
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X a b x xf y yf L e R
    registry W_type X_type a_type b_type x_type xf_type y_type yf_type L_type e_type R_type) as reflexive.
  pose proof (rebase_directed_equation_typed Sigma Gamma variance side W X a b xf xf yn yf fu _ d3
    registry W_type X_type a_type b_type xf_type xf_type yn_type yf_type fu_type action_typed d3_type) as original.
  unfold right_total_reflexive_paste_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry reflexive)) reflexive original).
Qed.

Local Lemma template_context variance side :
  derivable [] (j_ctx (tel_ctx (parameters variance side))).
Proof.
  apply (RunSound.run_sound [] 120 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma template_formed variance side :
  derivable [] (j_ty (tel_ctx (parameters variance side)) (template variance side)).
Proof.
  pose proof (template_context variance side) as frame.
  assert (shape : template variance side =
    right_total_reflexive_paste_type variance side (v 26) (v 25) (v 24) (v 23)
      (v 22) (v 21) (v 20) (v 19) (v 18) (v 17) (v 16) (v 15)
      (v 14) (v 13) (v 12) (v 11) (v 10) (v 7) (v 6) (v 5) (v 4)).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite shape.
  apply (paste_type_formed _ _ variance side _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (v 9) (v 8) _ _ _ _).
  all: first [exact no_definitions |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      pose proof (variable_derivable [] _ j _ frame eq_refl) as located; exact located
    end |
    lazymatch goal with |- derivable _ (j_tm _ (var ?j) _) =>
      destruct variance, side; exact (variable_derivable [] _ j _ frame eq_refl)
    end].
Qed.

Theorem right_total_reflexive_paste_typed Sigma Gamma variance side W X a b x xm xf y ym ys yn yf L l e R act ux uy d1 d2 d3 fu cmpA cmpL cmpR cmpFu :
  let A := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma xm A) ->
  derivable Sigma (j_tm Gamma xf A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma ym A) ->
  derivable Sigma (j_tm Gamma ys A) ->
  derivable Sigma (j_tm Gamma yn A) ->
  derivable Sigma (j_tm Gamma yf A) ->
  derivable Sigma (j_tm Gamma L (eqT A x xf)) ->
  derivable Sigma (j_tm Gamma l (eqT A xf xm)) ->
  derivable Sigma (j_tm Gamma e (eqT A x y)) ->
  derivable Sigma (j_tm Gamma R (eqT A y yf)) ->
  derivable Sigma (j_tm Gamma act (eqT A xm ym)) ->
  derivable Sigma (j_tm Gamma ux (eqT A x xm)) ->
  derivable Sigma (j_tm Gamma uy (eqT A y ym)) ->
  derivable Sigma (j_tm Gamma d1 (eqT A ym ys)) ->
  derivable Sigma (j_tm Gamma d2 (eqT A ys yn)) ->
  derivable Sigma (j_tm Gamma d3 (eqT A yn yf)) ->
  derivable Sigma (j_tm Gamma fu (eqT A xf xf)) ->
  derivable Sigma (j_tm Gamma cmpA (eqT (eqT A xm ym) act (action_expansion variance side W X a b x xm y ym e ux uy))) ->
  derivable Sigma (j_tm Gamma cmpL (eqT (eqT A x xm) (left_route variance side W X a b x xm xf L l) ux)) ->
  derivable Sigma (j_tm Gamma cmpR (eqT (eqT A y yf) (right_route variance side W X a b y ym ys yn yf uy d1 d2 d3) R)) ->
  derivable Sigma (j_tm Gamma cmpFu (eqT (eqT A xf xf) fu (reflT A xf))) ->
  derivable Sigma (j_tm Gamma (right_total_reflexive_paste variance side W X a b x xm xf y ym ys yn yf L l e R act ux uy d1 d2 d3 fu cmpA cmpL cmpR cmpFu)
    (right_total_reflexive_paste_type variance side W X a b x xm xf y ym ys yn yf L l e R act d1 d2 d3 fu)).
Proof.
  intros A W_type X_type a_type b_type x_type xm_type xf_type y_type ym_type ys_type yn_type yf_type L_type l_type e_type R_type act_type ux_type uy_type d1_type d2_type d3_type fu_type cmpA_type cmpL_type cmpR_type cmpFu_type.
  set (args := [cmpFu;cmpR;cmpL;cmpA;fu;d3;d2;d1;uy;ux;act;R;e;l;L;yf;yn;ys;ym;y;xf;xm;x;b;a;X;W]).
  assert (shape : (template variance side)[^args] = right_total_reflexive_paste_type variance side W X a b x xm xf y ym ys yn yf L l e R act d1 d2 d3 fu).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  unfold right_total_reflexive_paste. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (template_formed variance side)) as formed.
  apply reflexivity_apply_coherence; [exact formed|apply paste_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  unfold args, parameters, action_expansion, left_route, right_route in *.
  destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
End ReflexivePaste.

(* Compare the endpoint paths of total-coordinate transport at reflexivity. *)
Module ReflexivePaths.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Local Abbreviation v := var.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation join := directed_arrow_equality_chain.

Section Reflexive.
Context (variance : sign) (side : side) (W E X p a b z : tm).
Local Definition on x := thenm W E X x p.
Local Definition refl x := reflT (mapT W E) x.
Local Definition reverse_z := reverse_map_equality W E z z (refl z).
Definition image x := post W E X p x x (refl x).
Definition image_z := post W E X p z z reverse_z.
Definition image_refl x := PullbackConeCenterComputation.post_refl W E X p x.
Definition image_z_refl := ChiRightTotalRebaseUnit.posted_unit W E X p z.
Definition on_move x :=
  move variance side W X (on a) (on z) (on a) (on z) (image a) image_z x.
Definition on_move_unit x :=
  move_unit variance side W X (on a) (on z) (image a) image_z x (image_refl a) image_z_refl.

Section First.
Context (m : tm).
Local Definition M := right_total_first_moved variance side W E a z z (refl z) m.
Definition image_first m := post_lift_cell variance side W E X a z m p.
Definition first_move :=
  lift_moved_arrow_postcomposition variance side W E X a z a z (refl a) reverse_z m p.
Definition first_unit :=
  post_lift_arrow_equation variance side W E X p a z m M (right_total_first_unit variance side W E a z m).
Definition right_total_left_reflexive_type :=
  eqT (eqT (arrv variance side W X (on a) (on z)) (image_first m) (on_move (image_first m)))
    (join variance side W X (on a) (on z) (image_first m) (image_first M) (on_move (image_first m)) first_unit first_move)
    (on_move_unit (image_first m)).
End First.

Section Second.
Context (prefix k : tm).
Local Definition cmp f j := ChiRightConeRebase.prefix_compose variance side W X (on a) (on b) (on z) f j.
Definition pref := post_lift_cell variance side W E X a b prefix p.
Definition moved_pref := move variance side W X (on a) (on b) (on a) (on b) (image a) (image b) pref.
Definition k' := ChiRightTotalEquationExplicit.k_moved_with_post variance side W E X p b z z (refl z) k.
Local Definition K := right_total_second_moved variance side W E X p b z z (refl z) k.
Definition composition_move :=
  ChiRestrictionEquation.chi_transport_composite variance side W X (on a) (on b) (on z) (on a) (on b) (on z)
    (image a) (image b) image_z pref k.
Local Definition prefix_move :=
  ChiRestrictionEquation.prefix_comparison variance side W E X p a b a b (refl a) (refl b)
    prefix prefix (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E a b prefix).
Local Definition prefix_unit_inverse :=
  directed_arrow_equality_reverse variance side W X (on a) (on b) pref moved_pref
    (move_unit variance side W X (on a) (on b) (image a) (image b) pref (image_refl a) (image_refl b)).
Local Definition prefix_unit_comparison_type :=
  eqT (eqT (arrv variance side W X (on a) (on b)) moved_pref pref) prefix_move prefix_unit_inverse.
Definition prefix_change :=
  ChiRestrictionEquation.chi_compose_comparison variance side W X (on a) (on b) (on z) moved_pref pref k' prefix_move.
Definition second_move :=
  ChiRightConeRebase.change_outgoing variance side W X (on a) (on b) (on z) pref k' K
    (ChiRightTotalEquationExplicit.k_comparison variance side W E X p b z z (refl z) k).
Definition second_unit :=
  ChiRightConeRebase.change_outgoing variance side W X (on a) (on b) (on z) pref k K
    (right_total_second_unit variance side W E X p b z k).
Definition right_total_right_reflexive_type :=
  let A := arrv variance side W X (on a) (on z) in
  eqT (eqT A (cmp pref k) (cmp pref K))
    (glue (view A) [cmp pref k;on_move (cmp pref k);cmp moved_pref k';cmp pref k';cmp pref K]
      [(0,1,on_move_unit (cmp pref k));(1,2,composition_move);(2,3,prefix_change);(3,4,second_move)] 0 4)
    second_unit.
End Second.
End Reflexive.

Local Definition left_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 4) (v 5)].
Local Definition left_template variance side := lower_ty 7
  (right_total_left_reflexive_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Definition prefix_parameters variance side :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 1);arrv variance side (v 0) (v 1) (v 4) (v 5)].
Local Definition prefix_template variance side := lower_ty 7
  (prefix_unit_comparison_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Lemma prefix_coherent variance side :
  side_holds (s_coherent (tel_ctx (prefix_parameters variance side)) (prefix_template variance side)).
Proof. apply (coherent_b_sound 115). destruct variance, side; vm_compute; reflexivity. Qed.

Definition right_total_left_reflexive variance side W E X p a z m :=
  coh (tel_ctx (left_parameters variance side)) (left_template variance side) [m;z;a;p;X;E;W].
Lemma right_total_left_reflexive_typed Sigma Gamma variance side W E X p a z m :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E a z)) ->
  derivable Sigma (j_tm Gamma (right_total_left_reflexive variance side W E X p a z m)
    (right_total_left_reflexive_type variance side W E X p a z m)).
Proof.
  intros W_type E_type X_type p_type a_type endpoint_type arrow_type.
  set (args := [m;z;a;p;X;E;W]).
  assert (shape : (left_template variance side)[^args] = right_total_left_reflexive_type variance side W E X p a z m).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx (left_parameters variance side))
    (left_template variance side) args 110 115).
  - destruct variance, side. all: vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, left_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition prefix_unit_comparison variance side W E X p a b prefix :=
  coh (tel_ctx (prefix_parameters variance side)) (prefix_template variance side) [prefix;b;a;p;X;E;W].
Lemma prefix_unit_comparison_typed Sigma Gamma variance side W E X p a b prefix :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma (prefix_unit_comparison variance side W E X p a b prefix)
    (prefix_unit_comparison_type variance side W E X p a b prefix)).
Proof.
  intros W_type E_type X_type p_type a_type endpoint_type arrow_type.
  set (args := [prefix;b;a;p;X;E;W]).
  assert (shape : (prefix_template variance side)[^args] = prefix_unit_comparison_type variance side W E X p a b prefix).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx (prefix_parameters variance side))
    (prefix_template variance side) args 110 115).
  - destruct variance, side. all: vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, prefix_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Section RightSpecialized.
Context (variance : sign) (side : side) (W E X p a b z prefix k : tm).
Local Abbreviation on x := (thenm W E X x p).
Local Abbreviation source x := (image W E X p x).
Local Abbreviation source_unit x := (image_refl W E X p x).
Definition right_total_right_reflexive :=
  total_right_unit_paste variance side W X (on a) (on b) (on z)
    (source a) (source b) (image_z W E X p z) (source_unit a) (source_unit b) (image_z_refl W E X p z)
    (post_lift_cell variance side W E X a b prefix p) k
    (prefix_move variance side W E X p a b prefix)
    (prefix_unit_comparison variance side W E X p a b prefix).
Theorem right_total_right_reflexive_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma right_total_right_reflexive
    (right_total_right_reflexive_type variance side W E X p a b z prefix k)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type prefix_type k_type.
  pose proof (fun g typed => thenm_typed Sigma Gamma W E X g p W_type E_type X_type typed p_type) as projected.
  pose proof (fun g typed => UnaryMapEquations.unary_map_refl_typed Sigma Gamma W E g W_type E_type typed) as point_E.
  pose proof (fun g typed => sphere_post_equation_typed Sigma Gamma W E X g g _ p
    registry W_type E_type X_type typed typed (point_E g typed) p_type) as source_type.
  pose proof (fun g typed => PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p g
    W_type E_type X_type p_type typed) as source_unit_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z z _ W_type E_type z_type z_type (point_E z z_type)) as inverse.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p registry W_type E_type X_type z_type z_type
    inverse p_type) as target_type.
  pose proof (ChiRightTotalRebaseUnit.posted_unit_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type)
    as target_unit_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X a b prefix p
    registry W_type E_type X_type a_type b_type prefix_type p_type) as pref_type.
  pose proof (prefix_unit_comparison_typed Sigma Gamma variance side W E X p a b prefix
    W_type E_type X_type p_type a_type b_type prefix_type) as prefix_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefix_compared)) as comp_formed.
  assert (prefix_move_type : derivable Sigma (j_tm Gamma (prefix_move variance side W E X p a b prefix)
    (eqT (arrv variance side W X (on a) (on b))
      (move variance side W X (on a) (on b) (on a) (on b) (source a) (source b)
        (post_lift_cell variance side W E X a b prefix p)) (post_lift_cell variance side W E X a b prefix p)))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ comp_formed)). }
  pose proof (total_right_unit_paste_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    (source a) (source b) (image_z W E X p z) (source_unit a) (source_unit b) (image_z_refl W E X p z)
    (post_lift_cell variance side W E X a b prefix p) k (prefix_move variance side W E X p a b prefix)
    (prefix_unit_comparison variance side W E X p a b prefix)
    W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (source_type _ a_type) (source_type _ b_type) target_type
    (source_unit_type _ a_type) (source_unit_type _ b_type) target_unit_type
    pref_type k_type prefix_move_type prefix_compared) as result.
  unfold right_total_right_reflexive, right_total_right_reflexive_type, second_unit,
    second_move, prefix_change, composition_move, on_move_unit, on_move, moved_pref, k', K, cmp, pref.
  unfold total_right_unit_paste_type in result.
  unfold ChiRightTotalRebaseUnit.right_total_second_unit, ChiRightTotalRebaseUnit.posted_refl_inverse,
    ChiRightTotalEquationExplicit.k_comparison, ChiRightTotalEquationExplicit.k_moved_with_post,
    ChiRightTotalEquationExplicit.k_source, ChiRightTotalEquationExplicit.k_target,
    ChiRightTotalEquationExplicit.k_identity, ChiRightTotalEquationExplicit.pZ,
    ChiRightTotalEquationExplicit.pB, right_total_second_moved.
  exact result.
Qed.
End RightSpecialized.
End ReflexivePaths.

(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Module E := ChiRightTotalEquationExplicit.
Module P := ReflexivePaths.
Import ReflexivePaste.

Section Reflexive.
Context (variance : sign) (side : side) (W E0 X p a b z pref m k r : tm).
Local Abbreviation on x := (thenm W E0 X x p).
Local Abbreviation I x := (reflT (mapT W E0) x).
Local Abbreviation M := (right_total_first_moved variance side W E0 a z z (I z) m).
Local Abbreviation K := (right_total_second_moved variance side W E0 X p b z z (I z) k).
Local Abbreviation prefix := (P.pref variance side W E0 X p a b pref).
Local Abbreviation prefix' := (P.moved_pref variance side W E0 X p a b pref).
Local Abbreviation k' := (P.k' variance side W E0 X p b z k).
Local Abbreviation cmp f k := (ChiRightConeRebase.prefix_compose variance side W X (on a) (on b) (on z) f k).
Local Abbreviation x := (P.image_first variance side W E0 X p a z m).
Local Abbreviation xm := (P.on_move variance side W E0 X p a z x).
Local Abbreviation xf := (P.image_first variance side W E0 X p a z M).
Local Abbreviation y := (cmp prefix k).
Local Abbreviation ym := (P.on_move variance side W E0 X p a z y).
Local Abbreviation ys := (cmp prefix' k').
Local Abbreviation yn := (cmp prefix k').
Local Abbreviation yf := (cmp prefix K).
Local Abbreviation L := (P.first_unit variance side W E0 X p a z m).
Local Abbreviation l := (P.first_move variance side W E0 X p a z m).
Local Abbreviation R := (P.second_unit variance side W E0 X p a b z pref k).
Local Abbreviation d1 := (P.composition_move variance side W E0 X p a b z pref k).
Local Abbreviation d2 := (P.prefix_change variance side W E0 X p a b z pref k).
Local Abbreviation d3 := (P.second_move variance side W E0 X p a b z pref k).
Local Abbreviation ux := (P.on_move_unit variance side W E0 X p a z x).
Local Abbreviation uy := (P.on_move_unit variance side W E0 X p a z y).
Local Abbreviation a_loop := (P.image W E0 X p a).
Local Abbreviation z_loop := (P.image_z W E0 X p z).
Local Abbreviation A_unit := (P.image_refl W E0 X p a).
Local Abbreviation Z_unit := (P.image_z_refl W E0 X p z).
Local Abbreviation act := (lift_transport_arrow_equation variance side W X (on a) (on z) (on a) (on z) a_loop z_loop x y r).
Local Abbreviation fu := (post_lift_arrow_equation variance side W E0 X p a z M M (reflT (arrv variance side W E0 a z) M)).
Definition explicit_total_reflexive_comparison :=
  right_total_reflexive_paste variance side W X (on a) (on z) x xm xf y ym ys yn yf L l r R act ux uy d1 d2 d3 fu
    (transport_unit_equation variance side W X (on a) (on z) a_loop z_loop x y r A_unit Z_unit)
    (P.right_total_left_reflexive variance side W E0 X p a z m)
    (P.right_total_right_reflexive variance side W E0 X p a b z pref k)
    (ChiRightConeRebase.post_unit variance side W E0 X p a z M).
Local Lemma center_shape :
    ReflexivePaste.reflexive_paste variance side W X (on a) (on z) x xf y yf L r R =
    E.reflexive_equation variance side W E0 X p a b z pref m k r.
Proof.
    unfold ReflexivePaste.reflexive_paste, E.reflexive_equation, ChiRightConeRebase.rebase_right_cone_equation,
      ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on, P.image_first, P.first_unit, P.second_unit, P.pref, P.K.
    reflexivity.
Qed.

Local Lemma explicit_shape :
    ReflexivePaste.original_paste variance side W X (on a) (on z) xm xf ym ys yn yf l act d1 d2 d3 fu =
    E.right_total_equation_explicit variance side W E0 X p a b z z (I z) pref m k r.
Proof.
    unfold ReflexivePaste.original_paste, ReflexivePaste.action_path,
      E.right_total_equation_explicit, E.moved_equation, E.m_moved, E.k_moved, E.k_moved_with_post,
      E.k_source, E.k_target, E.pA, E.pB, E.pZ, E.prefix_base, E.on,
      ChiRightConeRebase.rebase_right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on,
      move_cone_equation, P.image_first, P.first_move, P.second_move, P.composition_move, P.prefix_change, P.pref, P.k', P.K,
      P.on_move, P.image, P.image_z, P.reverse_z, ChiRestrictionEquation.post_arrow, ChiRestrictionEquation.seq_base,
      ChiRestrictionEquation.on, ChiRestrictionEquation.l', ChiRestrictionEquation.r', ChiRestrictionEquation.last',
      ChiRestrictionEquation.image_path, right_total_first_moved.
    reflexivity.
Qed.

Theorem explicit_total_reflexive_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E0 star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E0 X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E0)) -> derivable Sigma (j_tm Gamma b (mapT W E0)) ->
  derivable Sigma (j_tm Gamma z (mapT W E0)) ->
  derivable Sigma (j_tm Gamma pref (arrv variance side W E0 a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E0 a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side W E0 X p a b z prefix m k)) ->
  derivable Sigma (j_tm Gamma explicit_total_reflexive_comparison
    (E.explicit_total_reflexive_comparison_type variance side W E0 X p a b z pref m k r)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type pref_type m_type k_type r_type.
  pose proof (fun g gt => thenm_typed Sigma Gamma W E0 X g p W_type E_type X_type gt p_type) as projected.
  pose proof (fun g gt => unary_map_refl_typed Sigma Gamma W E0 g W_type E_type gt) as point_E.
  pose proof (fun g gt => sphere_post_equation_typed Sigma Gamma W E0 X g g _ p registry
    W_type E_type X_type gt gt (point_E g gt) p_type) as loop_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E0 z z _ W_type E_type z_type z_type (point_E z z_type))
    as inv_z_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E0 X z z _ p
    registry W_type E_type X_type z_type z_type inv_z_type p_type) as z_loop_type.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E0 X p a W_type E_type X_type p_type a_type) as a_unit_type.
  pose proof (ChiRightTotalRebaseUnit.posted_unit_typed Sigma Gamma W E0 X p z W_type E_type X_type p_type z_type)
    as z_unit_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E0 X a b pref p registry
    W_type E_type X_type a_type b_type pref_type p_type) as prefix_type.
  change (derivable Sigma (j_tm Gamma r (eqT (arrv variance side W X (on a) (on z)) x y))) in r_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (on a) (on z) x y r registry r_type) as (x_type & y_type).
  pose proof (right_total_first_unit_typed Sigma Gamma variance side W E0 a z m
    W_type E_type a_type z_type m_type) as m_unit.
  pose proof (right_total_second_unit_typed Sigma Gamma variance side W E0 X p b z k registry
    W_type E_type X_type p_type b_type z_type k_type) as k_unit.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E0
    a z m M _ registry m_unit) as (_ & M_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (on b) (on z) k K _ registry k_unit) as (_ & K_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E0 a z M registry M_type) as M_refl.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E0 X p a z m M _
    W_type E_type X_type p_type a_type z_type m_type M_type m_unit) as L_type.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E0 X p a z M M _
    W_type E_type X_type p_type a_type z_type M_type M_type M_refl) as fu_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E0 X a z a z (I a)
    (P.reverse_z W E0 z) m p W_type E_type X_type a_type z_type a_type z_type (point_E _ a_type)
    inv_z_type m_type p_type) as l_type.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix k K _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix_type k_type K_type k_unit) as R_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X (on a) (on z) (on a) (on z)
    a_loop z_loop x y r registry W_type X_type (projected _ a_type) (projected _ z_type)
    (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type r_type) as act_type.
  pose proof (fun v vt => move_unit_typed Sigma Gamma variance side W X (on a) (on z) a_loop z_loop v A_unit Z_unit
    W_type X_type (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type vt a_unit_type z_unit_type)
    as unit_arrow.
  pose proof (transport_unit_equation_typed Sigma Gamma variance side W X (on a) (on z) a_loop z_loop x y r A_unit Z_unit
    W_type X_type (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type
    x_type y_type r_type a_unit_type z_unit_type) as action_comparison.
  pose proof (P.right_total_left_reflexive_typed Sigma Gamma variance side W E0 X p a z m
    W_type E_type X_type p_type a_type z_type m_type) as left_comparison.
  pose proof (P.right_total_right_reflexive_typed variance side W E0 X p a b z pref k Sigma Gamma
    registry W_type E_type X_type p_type a_type b_type z_type pref_type k_type) as right_comparison.
  pose proof (post_arrow_unit_typed Sigma Gamma variance side W E0 X p a z M
    W_type E_type X_type p_type a_type z_type M_type) as reflexive_comparison.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    (on a) (on b) (on z) a_loop (P.image W E0 X p b) z_loop prefix k
    W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (loop_type _ a_type) (loop_type _ b_type) z_loop_type prefix_type k_type) as d1_type.
  pose proof (P.prefix_unit_comparison_typed Sigma Gamma variance side W E0 X p a b pref
    W_type E_type X_type p_type a_type b_type pref_type) as prefix_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefix_compared)) as pref_formed.
  assert (prefix_move_type : derivable Sigma (j_tm Gamma (P.prefix_move variance side W E0 X p a b pref)
    (eqT (arrv variance side W X (on a) (on b)) prefix' prefix))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ pref_formed)). }
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on b)
    prefix' prefix _ registry prefix_move_type) as (prefix'_type & _).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on z)
    (P.image W E0 X p b) z_loop k W_type X_type (projected _ b_type) (projected _ z_type)
    (projected _ b_type) (projected _ z_type) (loop_type _ b_type) z_loop_type k_type) as k'_type.
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix' prefix k' _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix'_type prefix_type k'_type prefix_move_type) as d2_type.
  (* Align the correction from the moved right arrow to the chosen total-moved arrow. *)
  assert (k_correction : derivable Sigma (j_tm Gamma (E.k_comparison variance side W E0 X p b z z (I z) k)
    (eqT (arrv variance side W X (on b) (on z)) k' K))).
  {
    exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on z)
      _ _ _ _ k k _ _ _ W_type X_type (projected _ b_type) (projected _ z_type)
      (projected _ b_type) (projected _ z_type) (loop_type _ b_type) z_loop_type
      (unary_map_refl_typed Sigma Gamma W X _ W_type X_type (projected _ b_type)) z_loop_type k_type k_type
      (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E0 X p b W_type E_type X_type p_type b_type)
      (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X (on z) (on z) z_loop registry z_loop_type)
      (directed_arrow_refl_typed Sigma Gamma variance side W X (on b) (on z) k registry k_type)).
  }
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix k' K _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix_type k'_type K_type k_correction) as d3_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    x xm _ registry (unit_arrow x x_type)) as (_ & xm_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    x xf _ registry L_type) as (_ & xf_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    y ym _ registry (unit_arrow y y_type)) as (_ & ym_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    ys yn _ registry d2_type) as (ys_type & yn_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    y yf _ registry R_type) as (_ & yf_type).
  pose proof (right_total_reflexive_paste_typed Sigma Gamma variance side W X (on a) (on z) x xm xf y ym ys yn yf
    L l r R act ux uy d1 d2 d3 fu _ _ _ _ W_type X_type (projected _ a_type) (projected _ z_type)
    x_type xm_type xf_type y_type ym_type ys_type yn_type yf_type L_type l_type r_type R_type act_type
    (unit_arrow x x_type) (unit_arrow y y_type) d1_type d2_type d3_type fu_type
    action_comparison left_comparison right_comparison reflexive_comparison) as result.
  unfold right_total_reflexive_paste_type in result.
  rewrite center_shape, explicit_shape in result.
  exact result.
Qed.
End Reflexive.
