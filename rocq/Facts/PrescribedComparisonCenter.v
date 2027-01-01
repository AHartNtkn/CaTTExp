(* Recover the exact comparison over the base from the computation of
   transport with a prescribed final endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityDifferenceReadback EqualityPathTransport
  EqualityTransportDifference Presupposition ResultTypeFormation.

Section Center.
Context (g : nat) (A0 : ty) (a b u v z q first second beta : tm).
Local Definition A := cell Eq g A0 a b.
Local Definition span := cell Eq g A u v.
Local Definition moved := target_transport g A u v z q second.
Local Definition prescribed := equality_path_rebase false g A u z v first second.
Local Definition normal := equality_path_rebase false g A u z v moved second.
Local Definition difference := equality_path_difference_congruence g A u z v second first moved beta.
Local Definition readback := equality_transport_difference g A v z second u q.
Local Definition agreement := equality_path_rebase true g span prescribed normal q difference readback.
Definition prescribed_comparison_center :=
  equality_path_rebase false g span q q prescribed (reflT span q) agreement.

Theorem prescribed_comparison_center_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma z A) ->
  derivable Sigma (j_tm Gamma q span) ->
  derivable Sigma (j_tm Gamma first (cell Eq g A u z)) ->
  derivable Sigma (j_tm Gamma second (cell Eq g A v z)) ->
  derivable Sigma (j_tm Gamma beta (eqT (cell Eq g A u z) first moved)) ->
  derivable Sigma (j_tm Gamma prescribed_comparison_center (eqT span q prescribed)).
Proof.
  intros checked A_type ut vt zt qt ft st beta_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (T_type : derivable Sigma (j_ty Gamma span))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked qt)).
  assert (T_gap : derivable Sigma (j_side (s_gap Eq g span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma Gamma g A u v z q second
    checked A_type gap ut vt zt qt st) as moved_t.
  pose proof (equality_path_difference_congruence_typed g A u z v second Sigma Gamma
    first moved beta checked A_type gap ut zt vt st ft moved_t beta_type) as difference_t.
  pose proof (equality_transport_difference_typed g A v z second Sigma Gamma u q
    checked A_type gap ut vt zt st qt) as readback_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u z v first second
    checked A_type gap ut zt vt ft st) as prescribed_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false g A u z v moved second
    checked A_type gap ut zt vt moved_t st) as normal_t.
  assert (shape : forall x y, eqT span x y = cell Eq g span x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ T_type). }
  fold normal in readback_t.
  rewrite shape in difference_t, readback_t |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma true g span prescribed normal q
    difference readback checked T_type T_gap prescribed_t normal_t qt difference_t readback_t) as agreement_t.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T_type qt) as id_t.
  rewrite shape in id_t.
  exact (equality_path_rebase_typed Sigma Gamma false g span q q prescribed
    (reflT span q) agreement checked T_type T_gap qt qt prescribed_t id_t agreement_t).
Qed.
End Center.
