(* Group the boundary edges around the transported right-cone equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality FibrationUnaryWhiskering
  Presupposition PullbackSquarePastingLaws SubstitutionJudgment TermFormation SignatureProjectionTyping.
From CaTTExp.Derived Require Import ChiDirectedEquationRebase.
Import ListNotations.
Local Abbreviation v := var.

Section Group.
Context (variance : sign) (side : side) (W X a b m xm ym yc y l e q k : tm).
Local Abbreviation T := (arrv variance side W X a b).
Local Definition moved_paste :=
  glue (view T) [m;xm;ym;yc;y] [(0,1,l);(1,2,e);(2,3,q);(3,4,k)] 0 4.
Local Definition grouped_paste :=
  rebase_directed_equation variance side W X a b xm m ym y
    (directed_arrow_equality_reverse variance side W X a b m xm l) e
    (directed_arrow_equality_chain variance side W X a b ym yc y q k).
Definition right_move_cone_paste_type := eqT (eqT T m y) moved_paste grouped_paste.
End Group.

Local Definition parameters variance side :=
  let T := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);T;T;T;T;T;
   eqT T (v 4) (v 5);eqT T (v 5) (v 6);eqT T (v 6) (v 7);eqT T (v 7) (v 8)].
Local Definition template variance side := lower_ty 13
  (right_move_cone_paste_type variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)).
Definition right_move_cone_paste variance side W X a b m xm ym yc y l e q k :=
  coh (tel_ctx (parameters variance side)) (template variance side) [k;q;e;l;y;yc;ym;xm;m;b;a;X;W].
Theorem right_move_cone_paste_typed Sigma Gamma variance side W X a b m xm ym yc y l e q k :
  let T := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma m T) -> derivable Sigma (j_tm Gamma xm T) ->
  derivable Sigma (j_tm Gamma ym T) -> derivable Sigma (j_tm Gamma yc T) ->
  derivable Sigma (j_tm Gamma y T) ->
  derivable Sigma (j_tm Gamma l (eqT T m xm)) -> derivable Sigma (j_tm Gamma e (eqT T xm ym)) ->
  derivable Sigma (j_tm Gamma q (eqT T ym yc)) -> derivable Sigma (j_tm Gamma k (eqT T yc y)) ->
  derivable Sigma (j_tm Gamma (right_move_cone_paste variance side W X a b m xm ym yc y l e q k)
    (right_move_cone_paste_type variance side W X a b m xm ym yc y l e q k)).
Proof.
  intros T W_type X_type a_type b_type m_type xm_type ym_type yc_type y_type l_type e_type q_type k_type.
  set (args := [k;q;e;l;y;yc;ym;xm;m;b;a;X;W]).
  assert (shape : (template variance side)[^args] = right_move_cone_paste_type variance side W X a b m xm ym yc y l e q k).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma (tel_ctx (parameters variance side))
    (template variance side) args 105 85).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold args, parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem right_move_cone_paste_from_typing Sigma Gamma variance side W X a b m xm ym yc y l e q k :
  let T := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma
    (moved_paste variance side W X a b m xm ym yc y l e q k) (eqT T m y)) ->
  derivable Sigma (j_tm Gamma (right_move_cone_paste variance side W X a b m xm ym yc y l e q k)
    (right_move_cone_paste_type variance side W X a b m xm ym yc y l e q k)).
Proof.
  intros T typed.
  unfold moved_paste in typed.
  destruct variance, side;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    apply arguments_ext_iff in typed as [typed k_type];
    apply arguments_ext_iff in typed as [typed q_type];
    apply arguments_ext_iff in typed as [typed e_type];
    apply arguments_ext_iff in typed as [typed l_type];
    apply arguments_ext_iff in typed as [typed y_type];
    apply arguments_ext_iff in typed as [typed yc_type];
    apply arguments_ext_iff in typed as [typed ym_type];
    apply arguments_ext_iff in typed as [typed xm_type];
    apply arguments_ext_iff in typed as [typed m_type];
    apply arguments_ext_iff in typed as [typed b_type];
    apply arguments_ext_iff in typed as [typed a_type];
    apply arguments_ext_iff in typed as [typed X_type];
    apply arguments_ext_iff in typed as [_ W_type];
    (apply right_move_cone_paste_typed;
    [exact W_type|exact X_type|first [exact a_type|exact b_type]|first [exact b_type|exact a_type]|exact m_type|exact xm_type|exact ym_type|exact yc_type|exact y_type
     |exact l_type|exact e_type|exact q_type|exact k_type]).
Qed.
