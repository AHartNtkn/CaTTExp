(* Transfer invertibility from a moved arrow back to its original endpoints. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition RunSound
  SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import UnaryDirectedTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition arrow_from_last_gap g W X a b e := arrow_in g (mH W X) a b e.

Local Definition endpoints :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3)].
Local Definition inverse_parameters g := endpoints ++ [cell Eq g (mapT (v 0) (v 1)) (v 4) (v 5)].

Definition original_unary_inverse g W X a b A B l r e :=
  gencoh (inverse_parameters g) (eqm (v 0) (v 1) (v 2) (v 3)) [W; X; a; b; A; B; l; r; e].

Local Definition forward_unary_arrow g W X a b A B l r phi :=
  gencoh (endpoints ++ [unary_arrow g (v 0) (v 1) (v 4) (v 5)])
    (unary_arrow g (v 0) (v 1) (v 2) (v 3)) [W; X; a; b; A; B; l; r; phi].

Local Definition comparison_type g W X a b A B l r e phi :=
  unary_arrow_eq g W X a b
    (arrow_from_last_gap g W X a b (original_unary_inverse g W X a b A B l r e))
    (forward_unary_arrow g W X a b A B l r phi).

Local Definition compare_parameters g := inverse_parameters g ++
  [unary_arrow g (v 0) (v 1) (v 4) (v 5);
   unary_arrow_eq g (v 0) (v 1) (v 4) (v 5)
     (arrow_of (Hom (Some ([v 0], v 1)) g []) (v 4) (v 5) (v 8)) (v 9)].
Local Definition original_inverse_forward_comparison g W X a b A B l r e phi h :=
  gencoh (compare_parameters g)
    (comparison_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; X; a; b; A; B; l; r; e; phi; h].

Local Definition roundtrip_type g W X a b A B l r z :=
  unary_arrow_eq g W X a b (forward_unary_arrow g W X a b A B l r (move_unary_arrow g W X a b A B l r z)) z.
Local Definition move_roundtrip g W X a b A B l r z :=
  gencoh (endpoints ++ [unary_arrow g (v 0) (v 1) (v 2) (v 3)])
    (roundtrip_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; A; B; l; r; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac static_type gap :=
  match goal with |- derivable ?Σ (j_ty ?D ?A) =>
    change (derivable ([] ++ Σ) (j_ty D A)); apply derivable_registry_extension;
    apply (run_sound [] 30 [] _ empty_context);
    destruct gap as [|[|gap]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]
  end.

Local Ltac static_template g :=
  match goal with |- derivable ?Σ (j_tm ?Γ (coh ?D ?C ?s) (sub_ty (at_ ?s) ?C)) =>
    let formed := fresh "formed" in
    assert (formed : derivable Σ (j_ty D C)) by static_type g;
    apply reflexivity_apply_coherence;
      [exact formed|apply (coherent_b_sound 22); destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]|
       apply substitution_iff; split; [exact (type_context _ _ _ formed)|]]
  end.

Lemma arrow_from_last_gap_typed Σ Γ g W X a b e :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ e (eqm W X a b)) ->
  derivable Σ (j_tm Γ (arrow_from_last_gap g W X a b e) (unary_arrow g W X a b)).
Proof.
  intros gap W_typed X_typed a_typed b_typed e_typed.
  set (D := [eqm (v 3) (v 2) (v 1) (v 0); mapT (v 2) (v 1); mapT (v 1) (v 0); star; star]).
  set (C := unary_arrow g (v 4) (v 3) (v 2) (v 1)). set (s := [e; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  static_template g. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Lemma forward_unary_arrow_typed Σ Γ g W X a b A B l r phi :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ phi (unary_arrow g W X A B)) ->
  derivable Σ (j_tm Γ (forward_unary_arrow g W X a b A B l r phi) (unary_arrow g W X a b)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed phi_typed.
  set (D := tel_ctx (endpoints ++ [unary_arrow g (v 0) (v 1) (v 4) (v 5)])).
  set (C := unary_arrow g (v 8) (v 7) (v 6) (v 5)). set (s := [phi; r; l; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  static_template g. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Theorem original_unary_inverse_typed Σ Γ g W X a b A B l r e :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ e (cell Eq g (mapT W X) A B)) ->
  derivable Σ (j_tm Γ (original_unary_inverse g W X a b A B l r e) (eqm W X a b)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed e_typed.
  set (D := tel_ctx (inverse_parameters g)). set (C := eqm (v 8) (v 7) (v 6) (v 5)).
  set (s := [e; r; l; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  static_template g. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Lemma original_inverse_forward_comparison_typed Σ Γ g W X a b A B l r e phi h :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ e (cell Eq g (mapT W X) A B)) -> derivable Σ (j_tm Γ phi (unary_arrow g W X A B)) ->
  derivable Σ (j_tm Γ h (unary_arrow_eq g W X A B (arrow_of (Hom (Some ([W], X)) g []) A B e) phi)) ->
  derivable Σ (j_tm Γ (original_inverse_forward_comparison g W X a b A B l r e phi h)
    (comparison_type g W X a b A B l r e phi)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed e_typed phi_typed h_typed.
  set (D := tel_ctx (compare_parameters g)).
  set (C := comparison_type g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (s := [h; phi; e; r; l; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  static_template g. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Lemma move_roundtrip_typed Σ Γ g W X a b A B l r z :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ (move_roundtrip g W X a b A B l r z) (roundtrip_type g W X a b A B l r z)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed z_typed.
  set (D := tel_ctx (endpoints ++ [unary_arrow g (v 0) (v 1) (v 2) (v 3)])).
  set (C := roundtrip_type g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (s := [z; r; l; B; A; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  static_template g. repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed).
Qed.

Local Definition arrow_two_domain g (through : bool) :=
  tel_ctx [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3); unary_arrow g (v 0) (v 1) (v 2) (v 3); unary_arrow g (v 0) (v 1) (v 2) (v 3);
    unary_arrow_eq g (v 0) (v 1) (v 2) (v 3) (if through then v 4 else v 5) (if through then v 5 else v 4);
    unary_arrow_eq g (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)].
Local Definition arrow_two_codomain g := unary_arrow_eq g (v 8) (v 7) (v 6) (v 5) (v 4) (v 2).
Definition unary_arrow_two g through W X a b x y z p q :=
  coh (arrow_two_domain g through) (arrow_two_codomain g) [q; p; z; y; x; b; a; X; W].

Lemma unary_arrow_two_typed Σ Γ g (through : bool) W X a b x y z p q :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x (unary_arrow g W X a b)) -> derivable Σ (j_tm Γ y (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ z (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ p (unary_arrow_eq g W X a b (if through then x else y) (if through then y else x))) ->
  derivable Σ (j_tm Γ q (unary_arrow_eq g W X a b y z)) ->
  derivable Σ (j_tm Γ (unary_arrow_two g through W X a b x y z p q) (unary_arrow_eq g W X a b x z)).
Proof.
  intros gap W_typed X_typed a_typed b_typed x_typed y_typed z_typed p_typed q_typed.
  set (C := arrow_two_codomain g). set (s := [q; p; z; y; x; b; a; X; W]).
  change (derivable Σ (j_tm Γ (coh (arrow_two_domain g through) C s) (C[^ s]))).
  destruct through; static_template g;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed).
Qed.

Definition original_unary_inverse_comparison g W X a b A B l r e z h :=
  let z' := move_unary_arrow g W X a b A B l r z in
  unary_arrow_two g true W X a b (arrow_from_last_gap g W X a b (original_unary_inverse g W X a b A B l r e))
    (forward_unary_arrow g W X a b A B l r z') z
    (original_inverse_forward_comparison g W X a b A B l r e z' h) (move_roundtrip g W X a b A B l r z).

Theorem original_unary_inverse_comparison_typed Σ Γ g W X a b A B l r e z h :
  g <= 1 -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ e (cell Eq g (mapT W X) A B)) -> derivable Σ (j_tm Γ z (unary_arrow g W X a b)) ->
  derivable Σ (j_tm Γ h (unary_arrow_eq g W X A B (arrow_of (Hom (Some ([W], X)) g []) A B e)
    (move_unary_arrow g W X a b A B l r z))) ->
  derivable Σ (j_tm Γ (original_unary_inverse_comparison g W X a b A B l r e z h)
    (unary_arrow_eq g W X a b (arrow_from_last_gap g W X a b (original_unary_inverse g W X a b A B l r e)) z)).
Proof.
  intros gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed e_typed z_typed h_typed.
  pose proof (move_unary_arrow_typed Σ Γ g W X a b A B l r z gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed z_typed) as moved.
  pose proof (original_inverse_forward_comparison_typed Σ Γ g W X a b A B l r e _ h gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed e_typed moved h_typed) as comparison.
  pose proof (move_roundtrip_typed Σ Γ g W X a b A B l r z gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed z_typed) as roundtrip.
  pose proof (original_unary_inverse_typed Σ Γ g W X a b A B l r e gap W_typed X_typed a_typed b_typed A_typed B_typed l_typed r_typed e_typed) as inverse.
  pose proof (arrow_from_last_gap_typed Σ Γ g W X a b _ gap W_typed X_typed a_typed b_typed inverse) as arrow_typed.
  unfold original_unary_inverse_comparison; cbv zeta. apply unary_arrow_two_typed; try assumption.
  now apply forward_unary_arrow_typed.
Qed.
