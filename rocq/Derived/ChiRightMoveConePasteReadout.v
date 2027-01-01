(* Read the grouped boundary directly from a typed five-vertex cone paste. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering SignatureProjectionTyping SubstitutionJudgment.
From CaTTExp.Derived Require Import ChiRightMoveConePaste.
Import ListNotations.

Theorem right_move_cone_paste_from_typing Sigma Gamma variance side W X a b m xm ym yc y l e q k :
  let T := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma
    (ChiRightMoveConePaste.moved_paste variance side W X a b m xm ym yc y l e q k) (eqT T m y)) ->
  derivable Sigma (j_tm Gamma (right_move_cone_paste variance side W X a b m xm ym yc y l e q k)
    (right_move_cone_paste_type variance side W X a b m xm ym yc y l e q k)).
Proof.
  intros T typed.
  unfold ChiRightMoveConePaste.moved_paste in typed.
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
