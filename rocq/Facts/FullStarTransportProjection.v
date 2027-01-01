(* Typing the relative projection of a chosen comma lift (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NamedTermSubstitution Presupposition PullbackSquarePastingLaws
  SubstitutionJudgment TransportCommaNaturality.
Import ListNotations.

Local Definition projection_template :=
  transport_projection_cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10).
Local Definition projection_parameters :=
  match projection_template with coh D _ _ => D | _ => [] end.
Local Definition projection_type :=
  match projection_template with coh _ A _ => A | _ => star end.

Theorem transport_projection_cell_typed Σ Γ W U E X l a p f x o b :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ l (mapT W U)) -> derivable Σ (j_tm Γ a (mapT U E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ f (mapT U X)) ->
  derivable Σ (j_tm Γ x (mapT W X)) ->
  derivable Σ (j_tm Γ o (eqm U X (thenm U E X a p) f)) ->
  derivable Σ (j_tm Γ b (eqm W X (thenm W U X l f) x)) ->
  derivable Σ (j_tm Γ (transport_projection_cell W U E X l a p f x o b)
    (eqm W X (thenm W E X (thenm W U E l a) p) x)).
Proof.
  intros W_type U_type E_type X_type l_type a_type p_type f_type x_type o_type b_type.
  set (args := [b; o; x; f; p; a; l; X; E; U; W]).
  change (derivable Σ (j_tm Γ (coh projection_parameters projection_type args) (projection_type[^ args]))).
  apply (checked_pasting_coherence _ _ _ _ _ 28 22).
  1,2: vm_compute; reflexivity.
  unfold args, projection_parameters, projection_template, transport_projection_cell.
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
