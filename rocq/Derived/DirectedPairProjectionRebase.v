(* Rebasing the output of a directed factoring equation after endpoint transport. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality DirectedArrowPrecomposition
  EqualityTelescopeFormation GlueTyping LaxCommaProjectionTransport Presupposition ResultTypeFormation
  SubstitutionJudgment TermFormation TypedRenaming DirectedPostcompositionPair
  PullbackLiftTotalArrow RunSound.
From CaTTExp.Derived Require Import ChiRightConeRebase ChiRightPrefixTransportTyping DirectedPairTransportFusion.
Import ListNotations.

Section Rebase.
Context (v : sign) (s : side) (W X a b c A B C l m n x p k y q z j r hx hp hy hk : tm).
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition moved_k := move b c B C m n k.
Local Definition moved_y := move a c A C l n x.
Local Definition seq k0 := DirectedPostcompositionPair.seq_ v s W X A B C q k0.
Local Definition aligned := precompose_directed_transport v s W X a b c A B C l m n x p k y q r hx hp.
Local Definition adjust := ChiRightConeRebase.change_outgoing v s W X A B C q moved_k j hk.
Local Definition comparison_type := arrv v s W X A C.
Local Definition rebased :=
  glue (view comparison_type) [y;z;seq moved_k;seq j] [(0,1,hy); (0,2,aligned); (2,3,adjust)] 1 3.
Local Definition return_y := directed_arrow_equality_reverse v s W X A C y z hy.
Local Definition return_k := directed_arrow_equality_reverse v s W X B C moved_k j hk.
Local Definition compare_y := directed_arrow_equality_chain v s W X A C z y moved_y return_y hx.
Local Definition transport := directed_pair_transport v s W X a b c A B C l m n x p k z q j r compare_y hp return_k.
Definition directed_pair_projection_rebase_type := eqT (eqT comparison_type z (seq j)) rebased transport.
Local Lemma rebase_paste_typed Σ Γ A' C' x0 x1 x2 x3 e0 e1 e2 :
  let D := arrv v s W X A' C' in
  derivable Σ (j_ty Γ D) ->
  derivable Σ (j_tm Γ x0 D) -> derivable Σ (j_tm Γ x1 D) ->
  derivable Σ (j_tm Γ x2 D) -> derivable Σ (j_tm Γ x3 D) ->
  derivable Σ (j_tm Γ e0 (eqT D x0 x1)) -> derivable Σ (j_tm Γ e1 (eqT D x0 x2)) ->
  derivable Σ (j_tm Γ e2 (eqT D x2 x3)) ->
  derivable Σ (j_tm Γ (glue (view D) [x0;x1;x2;x3] [(0,1,e0);(0,2,e1);(2,3,e2)] 1 3) (eqT D x1 x3)).
Proof.
  intros D formed x0t x1t x2t x3t e0t e1t e2t.
  destruct v, s; eapply glue_typed_from_coherent_template; try exact formed; try reflexivity.
  all: try solve [repeat (apply Forall_cons; [assumption|]); constructor].
  all: try solve [repeat (apply Forall_cons; [unfold typed_glue_edge; do 2 eexists;
    split; [reflexivity|split; [reflexivity|assumption]]|]); constructor].
  all: try solve [change Σ with ([] ++ Σ); apply derivable_registry_extension;
    apply (run_sound [] 75 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]].
  all: apply (coherent_b_sound 65); vm_compute; reflexivity.
Qed.

Local Lemma rebase_type_formed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) ->
  derivable Σ (j_tm Γ m (eqm W X B b)) ->
  derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) ->
  derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) ->
  derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) ->
  derivable Σ (j_tm Γ z (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ r (eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k))) ->
  derivable Σ (j_tm Γ hx (eqT (arrv v s W X A C) y moved_y)) ->
  derivable Σ (j_tm Γ hp (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hy (eqT (arrv v s W X A C) y z)) ->
  derivable Σ (j_tm Γ hk (eqT (arrv v s W X B C) moved_k j)) ->
  derivable Σ (j_ty Γ directed_pair_projection_rebase_type).
Proof.
  intros registry W_t X_t a_t b_t c_t A_t B_t C_t l_t m_t n_t x_t p_t k_t y_t q_t z_t j_t r_t hx_t hp_t hy_t hk_t.
  pose proof (precompose_directed_transport_typed Σ Γ v s W X a b c A B C l m n x p k y q r hx hp
    W_t X_t a_t b_t c_t A_t B_t C_t l_t m_t n_t x_t p_t k_t y_t q_t r_t hx_t hp_t) as align_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X B C moved_k j hk registry hk_t)
    as [moved_t _].
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Σ Γ v s W X A B C q moved_k j hk
    W_t X_t A_t B_t C_t q_t moved_t j_t hk_t) as adj_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X A C (seq moved_k) (seq j) adjust registry adj_t)
    as [old_t new_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry y_t)) as formed.
  pose proof (rebase_paste_typed Σ Γ A C y z (seq moved_k) (seq j) hy aligned adjust
    formed y_t z_t old_t new_t hy_t align_t adj_t) as rebased_t.
  pose proof (directed_arrow_refl_typed Σ Γ v s W X A C y registry y_t) as y_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X A C y z y hy _ W_t X_t A_t C_t y_t z_t y_t hy_t y_refl)
    as back_y.
  pose proof (directed_arrow_refl_typed Σ Γ v s W X B C moved_k registry moved_t) as k_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X B C moved_k j moved_k hk _
    W_t X_t B_t C_t moved_t j_t moved_t hk_t k_refl) as back_k.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X A C y moved_y hx registry hx_t)
    as [_ moved_y_t].
  pose proof (directed_arrow_equality_chain_typed Σ Γ v s W X A C z y moved_y return_y hx
    registry W_t X_t A_t C_t z_t y_t moved_y_t back_y hx_t) as compare_t.
  pose proof (directed_pair_transport_typed v s W X a b c A B C l m n x p k z q j r compare_y hp return_k Σ Γ
    registry W_t X_t a_t b_t c_t A_t B_t C_t l_t m_t n_t x_t p_t k_t z_t q_t j_t r_t compare_t hp_t back_k)
    as transport_t.
  unfold directed_pair_projection_rebase_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry rebased_t)).
  - exact rebased_t.
  - exact transport_t.
Qed.
End Rebase.

Local Definition parameters v s :=
  let W := var 0 in let X := var 1 in
  let map := mapT W X in let eqm := eqm W X in let arr := arrv v s W X in
  let a := var 2 in let b := var 3 in let c := var 4 in
  let A := var 5 in let B := var 6 in let C := var 7 in
  let l := var 8 in let m := var 9 in let n := var 10 in
  let x := var 11 in let p := var 12 in let k := var 13 in
  let y := var 14 in let q := var 15 in let z := var 16 in let j := var 17 in
  let move := PullbackLiftTotalArrow.move_lift_leg v s W X in
  [star; star; map; map; map; map; map; map;
   eqm A a; eqm B b; eqm C c; arr a c; arr a b; arr b c; arr A C; arr A B; arr A C; arr B C;
   eqT (arr a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k);
   eqT (arr A C) y (move a c A C l n x); eqT (arr A B) q (move a b A B l m p);
   eqT (arr A C) y z; eqT (arr B C) (move b c B C m n k) j].

Local Definition template v s :=
  directed_pair_projection_rebase_type v s (var 22) (var 21) (var 20) (var 19) (var 18)
    (var 17) (var 16) (var 15) (var 14) (var 13) (var 12) (var 11) (var 10) (var 9)
    (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 150). destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  set (Θ := tel_ctx (parameters v s)).
  assert (formed : derivable [] (j_ctx Θ)).
  { apply (run_sound [] 100 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  unfold template.
  apply rebase_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?Γ (var ?i) _) =>
    pose proof (variable_derivable [] Γ i _ formed eq_refl) as located;
    first [exact located | destruct v, s; exact located]
  end.
Qed.

Definition directed_pair_projection_rebase v s W X a b c A B C l m n x p k y q z j r hx hp hy hk :=
  coh (tel_ctx (parameters v s)) (template v s) [hk;hy;hp;hx;r;j;z;q;y;k;p;x;n;m;l;C;B;A;c;b;a;X;W].

Theorem directed_pair_projection_rebase_typed Σ Γ v s W X a b c A B C l m n x p k y q z j r hx hp hy hk :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) ->
  derivable Σ (j_tm Γ m (eqm W X B b)) ->
  derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) ->
  derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) ->
  derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) ->
  derivable Σ (j_tm Γ z (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ r (eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k))) ->
  derivable Σ (j_tm Γ hx (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hy (eqT (arrv v s W X A C) y z)) ->
  derivable Σ (j_tm Γ hk (eqT (arrv v s W X B C) (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k) j)) ->
  derivable Σ (j_tm Γ (directed_pair_projection_rebase v s W X a b c A B C l m n x p k y q z j r hx hp hy hk)
    (directed_pair_projection_rebase_type v s W X a b c A B C l m n x p k y q z j r hx hp hy hk)).
Proof.
  intros W_t X_t a_t b_t c_t A_t B_t C_t l_t m_t n_t x_t p_t k_t y_t q_t z_t j_t r_t hx_t hp_t hy_t hk_t.
  set (Θ := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [hk;hy;hp;hx;r;j;z;q;y;k;p;x;n;m;l;C;B;A;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_projection_rebase_type v s W X a b c A B C l m n x p k y q z j r hx hp hy hk) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_projection_rebase.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_t).
Qed.
