(* Reassemble the raw commuting triangle after changing its legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CubeComposition
  DiagonalPathComparison Presupposition PullbackConeComparison ResultTypeFormation
  RunSound SquarePastingAlgebra SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import PullbackSquarePastingLaws.
Import ListNotations.
Local Abbreviation v := var.
Local Definition c := PullbackConeComparison.square_chain.
Local Definition rev := reverse_path_comparison.
Local Ltac check_template Sigma Gamma D C args W_type :=
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])));
  apply (checked_pasting_coherence Sigma Gamma D C args 34 27);
  [vm_compute; reflexivity | vm_compute; reflexivity |];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Definition expose_parameters :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 8);
   eqq (v 0) (v 1) (v 2) (v 3) (v 8) (v 9)].
Local Definition expose_type W B a b x X y w z Z U H P L V :=
  let front := c W B a b x z Z L V in
  let old := c W B a b x y w (c W B a b x X y U H) P in
  eqT (eqq W B a b Z w)
    (c W B a b Z z w (rev W B a b z Z V)
      (c W B a b z x w (rev W B a b x z L)
        (c W B a b x X w U (c W B a b X y w H P))))
    (c W B a b Z x w (rev W B a b x Z front) old).
Local Definition expose W B a b x X y w z Z U H P L V :=
  coh (tel_ctx expose_parameters) (expose_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [V;L;P;H;U;Z;z;w;y;X;x;b;a;B;W].
Local Lemma expose_typed Sigma Gamma W B a b x X y w z Z U H P L V :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma X (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma w (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma Z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma U (eqq W B a b x X)) ->
  derivable Sigma (j_tm Gamma H (eqq W B a b X y)) ->
  derivable Sigma (j_tm Gamma P (eqq W B a b y w)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x z)) ->
  derivable Sigma (j_tm Gamma V (eqq W B a b z Z)) ->
  derivable Sigma (j_tm Gamma (expose W B a b x X y w z Z U H P L V) (expose_type W B a b x X y w z Z U H P L V)).
Proof.
  intros W_type B_type a_type b_type x_type X_type y_type w_type z_type Z_type U_type H_type P_type L_type V_type.
  set (D := tel_ctx expose_parameters).
  set (C := expose_type (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [V;L;P;H;U;Z;z;w;y;X;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Definition close_parameters :=
  [star;
   star;
   mapT (v 0) (v 1);
   mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 2) (v 3) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 5) (v 6);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7)].
Local Definition close_type W B a b x z Z w L V F :=
  eqT (eqq W B a b Z w)
    (c W B a b Z x w (rev W B a b x Z (c W B a b x z Z L V))
      (c W B a b x z w L (c W B a b z Z w V F))) F.
Local Definition close W B a b x z Z w L V F :=
  coh (tel_ctx close_parameters) (close_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [F;V;L;w;Z;z;x;b;a;B;W].
Local Lemma close_typed Sigma Gamma W B a b x z Z w L V F :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma Z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma w (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma L (eqq W B a b x z)) ->
  derivable Sigma (j_tm Gamma V (eqq W B a b z Z)) ->
  derivable Sigma (j_tm Gamma F (eqq W B a b Z w)) ->
  derivable Sigma (j_tm Gamma (close W B a b x z Z w L V F) (close_type W B a b x z Z w L V F)).
Proof.
  intros W_type B_type a_type b_type x_type z_type Z_type w_type L_type V_type F_type.
  set (D := tel_ctx close_parameters).
  set (C := close_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [F;V;L;w;Z;z;x;b;a;B;W]).
  check_template Sigma Gamma D C args W_type.
Qed.

Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Theorem diagonal_raw_square_reassemble Sigma Gamma W B a b x X y w z Z U H P L V F cube :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma x (eqm W B a b)) -> derivable Sigma (j_tm Gamma X (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W B a b)) -> derivable Sigma (j_tm Gamma w (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma z (eqm W B a b)) -> derivable Sigma (j_tm Gamma Z (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma U (eqq W B a b x X)) -> derivable Sigma (j_tm Gamma H (eqq W B a b X y)) ->
  derivable Sigma (j_tm Gamma P (eqq W B a b y w)) -> derivable Sigma (j_tm Gamma L (eqq W B a b x z)) ->
  derivable Sigma (j_tm Gamma V (eqq W B a b z Z)) -> derivable Sigma (j_tm Gamma F (eqq W B a b Z w)) ->
  derivable Sigma (j_tm Gamma cube
    (eqT (eqq W B a b x w) (c W B a b x y w (c W B a b x X y U H) P)
      (c W B a b x z w L (c W B a b z Z w V F)))) ->
  exists result, derivable Sigma (j_tm Gamma result
    (eqT (eqq W B a b Z w)
      (c W B a b Z z w (rev W B a b z Z V)
        (c W B a b z x w (rev W B a b x z L)
          (c W B a b x X w U (c W B a b X y w H P)))) F)).
Proof.
  intros checked W_type B_type a_type b_type x_type X_type y_type w_type z_type Z_type
    U_type H_type P_type L_type V_type F_type cube_type.
  pose proof (expose_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type X_type y_type w_type z_type Z_type U_type H_type P_type L_type V_type) as expose_face.
  pose proof (close_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    x_type z_type Z_type w_type L_type V_type F_type) as close_face.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type z_type Z_type L_type V_type) as crossing.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type x_type Z_type crossing) as undo.
  endpoints checked cube_type old_type new_type.
  pose proof (cube_prepend_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type Z_type x_type w_type undo old_type new_type cube_type) as cross.
  endpoints checked expose_face final_type before_cross.
  endpoints checked close_face after_cross ignored.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type Z_type w_type final_type before_cross after_cross expose_face cross) as first.
  eexists. exact (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type Z_type w_type final_type after_cross F_type first close_face).
Qed.
