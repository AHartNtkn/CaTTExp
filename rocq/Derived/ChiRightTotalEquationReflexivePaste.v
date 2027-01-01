(* Paste the unit action on the original equation and the two endpoint comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  Presupposition ResultTypeFormation EqualityTelescopeFormation TypedRenaming PullbackSquarePastingLaws RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase ChiRightMoveConePaste.
Import ListNotations.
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
