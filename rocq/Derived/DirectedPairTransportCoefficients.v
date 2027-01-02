(* Directed pair transport respects changes of the three comparison paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedPostcompositionPair
  EqualityTelescopeFormation Presupposition PullbackLiftTotalArrow ResultTypeFormation
  RunSound SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import DirectedPairTransportFusion.
Import ListNotations.

Section Congruence.
Context (v : sign) (s : side) (W X a b c A B C l m n x p k y q j r hx hp hk hx' hp' hk' : tm).
Local Definition carry hx0 hp0 hk0 := directed_pair_transport v s W X a b c A B C l m n x p k y q j r hx0 hp0 hk0.
Local Definition old_type := eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k).
Local Definition new_type := eqT (arrv v s W X A C) y (DirectedPostcompositionPair.seq_ v s W X A B C q j).
Definition directed_pair_transport_coefficients_type := eqT new_type (carry hx hp hk) (carry hx' hp' hk').

Local Lemma congruence_type_formed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ m (eqm W X B b)) -> derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) -> derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) -> derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) -> derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ r old_type) ->
  derivable Σ (j_tm Γ hx (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hk (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k))) ->
  derivable Σ (j_tm Γ hx' (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp' (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hk' (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k))) ->
  derivable Σ (j_ty Γ directed_pair_transport_coefficients_type).
Proof.
  intros registry Wt Xt atype btype ctype At Bt Ct lt mt nt xt pt kt yt qt jt rt hxt hpt hkt hx't hp't hk't.
  pose proof (fun hx0 hp0 hk0 hxt0 hpt0 hkt0 => directed_pair_transport_typed v s W X a b c A B C l m n x p k y q j r hx0 hp0 hk0 Σ Γ
    registry Wt Xt atype btype ctype At Bt Ct lt mt nt xt pt kt yt qt jt rt hxt0 hpt0 hkt0) as moved.
  unfold directed_pair_transport_coefficients_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry (moved hx hp hk hxt hpt hkt))).
  - exact (moved hx hp hk hxt hpt hkt).
  - exact (moved hx' hp' hk' hx't hp't hk't).
Qed.
End Congruence.

Local Definition parameters v s :=
  let S a b := arrv v s (var 0) (var 1) (var a) (var b) in
  let move := PullbackLiftTotalArrow.move_lift_leg v s (var 0) (var 1) in
  let map := mapT (var 0) (var 1) in
  let eqm a b := eqm (var 0) (var 1) (var a) (var b) in
  let C := eqT (S 2 4) (var 11) (DirectedPostcompositionPair.seq_ v s (var 0) (var 1)
    (var 2) (var 3) (var 4) (var 12) (var 13)) in
  let Hx := eqT (S 5 7) (var 14) (move (var 2) (var 4) (var 5) (var 7) (var 8) (var 10) (var 11)) in
  let Hp := eqT (S 5 6) (var 15) (move (var 2) (var 3) (var 5) (var 6) (var 8) (var 9) (var 12)) in
  let Hk := eqT (S 6 7) (var 16) (move (var 3) (var 4) (var 6) (var 7) (var 9) (var 10) (var 13)) in
  [star; star; map; map; map; map; map; map; eqm 5 2; eqm 6 3; eqm 7 4;
   S 2 4; S 2 3; S 3 4; S 5 7; S 5 6; S 6 7; C;
   Hx; Hp; Hk; Hx; Hp; Hk;
   eqT Hx (var 18) (var 21); eqT Hp (var 19) (var 22); eqT Hk (var 20) (var 23)].

Local Definition template v s :=
  directed_pair_transport_coefficients_type v s
    (var 26) (var 25) (var 24) (var 23) (var 22) (var 21) (var 20) (var 19)
    (var 18) (var 17) (var 16) (var 15) (var 14) (var 13) (var 12) (var 11)
    (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3).
Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 140). destruct v, s; vm_compute; reflexivity. Qed.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  set (Θ := tel_ctx (parameters v s)).
  assert (formed : derivable [] (j_ctx Θ)).
  { apply (run_sound [] 100 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  unfold template.
  apply congruence_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?Γ (var ?i) _) =>
    pose proof (variable_derivable [] Γ i _ formed eq_refl) as located;
    first [exact located | destruct v, s; exact located]
  end.
Qed.

Definition directed_pair_transport_coefficients v s W X a b c A B C l m n
    x p k y q j r hx hp hk hx' hp' hk'
    hxpath hppath hkpath :=
  coh (tel_ctx (parameters v s)) (template v s) [hkpath;hppath;hxpath;hk';hp';hx';hk;hp;hx;r;j;q;y;k;p;x;n;m;l;C;B;A;c;b;a;X;W].

Theorem directed_pair_transport_coefficients_typed Σ Γ v s W X a b c A B C l m n
    x p k y q j r hx hp hk hx' hp' hk'
    hxpath hppath hkpath :
  let equation := eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k) in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ m (eqm W X B b)) -> derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) -> derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) -> derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) -> derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ r equation) ->
  derivable Σ (j_tm Γ hx (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hk (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k))) ->
  derivable Σ (j_tm Γ hx' (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp' (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hk' (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k))) ->
  derivable Σ (j_tm Γ hxpath (eqT (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x)) hx hx')) ->
  derivable Σ (j_tm Γ hppath (eqT (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p)) hp hp')) ->
  derivable Σ (j_tm Γ hkpath (eqT (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k)) hk hk')) ->
  derivable Σ (j_tm Γ (directed_pair_transport_coefficients v s W X a b c A B C l m n
    x p k y q j r hx hp hk hx' hp' hk'
    hxpath hppath hkpath)
    (directed_pair_transport_coefficients_type v s W X a b c A B C l m n x p k y q j r hx hp hk hx' hp' hk')).
Proof.
  intros equation Wt Xt atype btype ctype At Bt Ct lt mt nt xt pt kt yt qt jt rt hxt hpt hkt hx't hp't hk't hxpatht hppatht hkpatht.
  set (Θ := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [hkpath;hppath;hxpath;hk';hp';hx';hk;hp;hx;r;j;q;y;k;p;x;n;m;l;C;B;A;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_transport_coefficients_type v s W X a b c A B C l m n x p k y q j r hx hp hk hx' hp' hk') with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_transport_coefficients.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
