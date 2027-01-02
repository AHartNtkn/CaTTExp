(* Consecutive changes of boundary data of a directed factoring equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedEndpointTransportComposition DirectedArrowEquality DirectedArrowPrecomposition
  DirectedLiftTransportComposition DirectedPostcompositionPair FibrationUnaryWhiskering LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition
  PullbackLiftTotalArrow ResultTypeFormation RunSound SubstitutionJudgment TermFormation EqualityTelescopeFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiRightConeRebase ChiRightPrefixTransportTyping.
Import ListNotations.

Section Pair.
Context (v : sign) (s : side) (W X a b c A B C l m n x p k y q j r hx hp hk : tm).
Local Definition moved_k := PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k.
Local Definition seq k0 := DirectedPostcompositionPair.seq_ v s W X A B C q k0.
Local Definition aligned := precompose_directed_transport v s W X a b c A B C l m n x p k y q r hx hp.
Local Definition back := directed_arrow_equality_reverse v s W X B C j moved_k hk.
Local Definition adjust := ChiRightConeRebase.change_outgoing v s W X A B C q moved_k j back.
Definition directed_pair_transport := directed_arrow_equality_chain v s W X A C y (seq moved_k) (seq j) aligned adjust.
Theorem directed_pair_transport_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ m (eqm W X B b)) -> derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) -> derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) -> derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) -> derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ r (eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k))) ->
  derivable Σ (j_tm Γ hx (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ hp (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ hk (eqT (arrv v s W X B C) j moved_k)) ->
  derivable Σ (j_tm Γ directed_pair_transport (eqT (arrv v s W X A C) y (seq j))).
Proof.
  intros registry Wt Xt atype btype ctype At Bt Ct lt mt nt xt pt kt yt qt jt rt hxt hpt hkt.
  pose proof (precompose_directed_transport_typed Σ Γ v s W X a b c A B C l m n x p k y q r hx hp
     Wt Xt atype btype ctype At Bt Ct lt mt nt xt pt kt yt qt rt hxt hpt) as aligned_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X B C j moved_k hk registry hkt) as [_ moved_t].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X B C j registry jt) as j_refl.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X B C j moved_k j hk _ Wt Xt Bt Ct jt moved_t jt hkt j_refl) as back_t.
  pose proof (ChiRightPrefixTransportTyping.change_outgoing_typed Σ Γ v s W X A B C q moved_k j back
    Wt Xt At Bt Ct qt moved_t jt back_t) as adjust_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X A C
    (seq moved_k) (seq j) adjust registry adjust_t) as [old_t target_t].
  exact (directed_arrow_equality_chain_typed Σ Γ v s W X A C y (seq moved_k) (seq j) aligned adjust
    registry Wt Xt At Ct yt old_t target_t aligned_t adjust_t).
Qed.
End Pair.

Section Fusion.
Context (v : sign) (s : side) (W X a b c A B C D E F x p k y q j z r u l m n L M N eq a0 a1 a2 b0 b1 b2 : tm).
Local Definition chain := cylinder_endpoint_chain W X.
Local Definition l' := chain D A a L l.
Local Definition m' := chain E B b M m.
Local Definition n' := chain F C c N n.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition fuse a b A B C D l m L M h j z pq qk :=
  let before := move A B C D L M j in
  let mid := move A B C D L M (move a b A B l m h) in
  let finish := move a b C D (chain C A a L l) (chain D B b M m) h in
  let first := lift_transport_arrow_equation v s W X A B C D L M j (move a b A B l m h) pq in
  let last := lift_endpoint_transport_composition v s W X a b A B C D h l m L M in
  let paste := directed_arrow_equality_chain v s W X C D in
  paste z mid finish (paste z before mid qk first) last.
Local Lemma fuse_typed Σ Γ a0' b0' a1' b1' a2' b2' l0 r0 l1 r1 z0 z1 z2 k0 k1 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a0' (mapT W X)) -> derivable Σ (j_tm Γ b0' (mapT W X)) ->
  derivable Σ (j_tm Γ a1' (mapT W X)) -> derivable Σ (j_tm Γ b1' (mapT W X)) ->
  derivable Σ (j_tm Γ a2' (mapT W X)) -> derivable Σ (j_tm Γ b2' (mapT W X)) ->
  derivable Σ (j_tm Γ l0 (eqm W X a1' a0')) -> derivable Σ (j_tm Γ r0 (eqm W X b1' b0')) ->
  derivable Σ (j_tm Γ l1 (eqm W X a2' a1')) -> derivable Σ (j_tm Γ r1 (eqm W X b2' b1')) ->
  derivable Σ (j_tm Γ z0 (arrv v s W X a0' b0')) -> derivable Σ (j_tm Γ z1 (arrv v s W X a1' b1')) ->
  derivable Σ (j_tm Γ z2 (arrv v s W X a2' b2')) ->
  derivable Σ (j_tm Γ k0 (eqT (arrv v s W X a1' b1') z1 (move a0' b0' a1' b1' l0 r0 z0))) ->
  derivable Σ (j_tm Γ k1 (eqT (arrv v s W X a2' b2') z2 (move a1' b1' a2' b2' l1 r1 z1))) ->
  derivable Σ (j_tm Γ (fuse a0' b0' a1' b1' a2' b2' l0 r0 l1 r1 z0 z1 z2 k0 k1)
    (eqT (arrv v s W X a2' b2') z2
      (move a0' b0' a2' b2' (chain a2' a1' a0' l1 l0) (chain b2' b1' b0' r1 r0) z0))).
Proof.
  intros registry Wt Xt A0 B0 A1 B1 A2 B2 L0 R0 L1 R1 Z0 Z1 Z2 K0 K1.
  pose proof (lift_transport_arrow_equation_typed Σ Γ v s W X a1' b1' a2' b2' l1 r1 z1
    (move a0' b0' a1' b1' l0 r0 z0) k0 registry Wt Xt A1 B1 A2 B2 L1 R1 K0) as before.
  pose proof (lift_endpoint_transport_composition_typed Σ Γ v s W X a0' b0' a1' b1' a2' b2' z0 l0 r0 l1 r1
    Wt Xt A0 B0 A1 B1 A2 B2 Z0 L0 R0 L1 R1) as after.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a2' b2' _ _ _ registry before)
    as [one two].
  pose proof (directed_arrow_equality_chain_typed Σ Γ v s W X a2' b2' z2 _ _ k1 _
    registry Wt Xt A2 B2 Z2 one two K1 before) as first.
  cbv [lift_endpoint_transport_composition_type DirectedEndpointTransportComposition.chain] in after.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a2' b2' _ _ _ registry after)
    as [_ three].
  exact (directed_arrow_equality_chain_typed Σ Γ v s W X a2' b2' z2 _ _ _ _
    registry Wt Xt A2 B2 Z2 two three first after).
Qed.

Local Definition fused_m := fuse a c A C D F l n L N x y z a0 b0.
Local Definition fused_p := fuse a b A B D E l m L M p q r a1 b1.
Local Definition fused_k := fuse b c B C E F m n M N k j u a2 b2.
Local Definition initial := directed_pair_transport v s W X a b c A B C l m n x p k y q j eq a0 a1 a2.
Local Definition sequential := directed_pair_transport v s W X A B C D E F L M N y q j z r u initial b0 b1 b2.
Local Definition fused := directed_pair_transport v s W X a b c D E F l' m' n' x p k z r u eq fused_m fused_p fused_k.
Definition directed_pair_transport_fusion_type :=
  eqT (eqT (arrv v s W X D F) z (DirectedPostcompositionPair.seq_ v s W X D E F r u)) fused sequential.
Local Lemma fusion_type_formed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ E (mapT W X)) ->
  derivable Σ (j_tm Γ F (mapT W X)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) ->
  derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) ->
  derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) ->
  derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ z (arrv v s W X D F)) ->
  derivable Σ (j_tm Γ r (arrv v s W X D E)) ->
  derivable Σ (j_tm Γ u (arrv v s W X E F)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) ->
  derivable Σ (j_tm Γ m (eqm W X B b)) ->
  derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ L (eqm W X D A)) ->
  derivable Σ (j_tm Γ M (eqm W X E B)) ->
  derivable Σ (j_tm Γ N (eqm W X F C)) ->
  derivable Σ (j_tm Γ eq (eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k))) ->
  derivable Σ (j_tm Γ a0 (eqT (arrv v s W X A C) y (move a c A C l n x))) ->
  derivable Σ (j_tm Γ a1 (eqT (arrv v s W X A B) q (move a b A B l m p))) ->
  derivable Σ (j_tm Γ a2 (eqT (arrv v s W X B C) j (move b c B C m n k))) ->
  derivable Σ (j_tm Γ b0 (eqT (arrv v s W X D F) z (move A C D F L N y))) ->
  derivable Σ (j_tm Γ b1 (eqT (arrv v s W X D E) r (move A B D E L M q))) ->
  derivable Σ (j_tm Γ b2 (eqT (arrv v s W X E F) u (move B C E F M N j))) ->
  derivable Σ (j_ty Γ directed_pair_transport_fusion_type).
Proof.
  intros registry W_t X_t a_t b_t c_t A_t B_t C_t D_t E_t F_t x_t p_t k_t y_t q_t j_t z_t r_t u_t l_t m_t n_t L_t M_t N_t eq_t a0_t a1_t a2_t b0_t b1_t b2_t.
  pose proof (directed_pair_transport_typed v s W X a b c A B C l m n x p k y q j eq a0 a1 a2 Σ Γ
    registry W_t X_t a_t b_t c_t A_t B_t C_t l_t m_t n_t x_t p_t k_t y_t q_t j_t eq_t a0_t a1_t a2_t) as initial_t.
  pose proof (directed_pair_transport_typed v s W X A B C D E F L M N y q j z r u initial b0 b1 b2 Σ Γ
    registry W_t X_t A_t B_t C_t D_t E_t F_t L_t M_t N_t y_t q_t j_t z_t r_t u_t initial_t b0_t b1_t b2_t) as sequential_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X D A a L l W_t X_t D_t A_t a_t L_t l_t) as l'_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X E B b M m W_t X_t E_t B_t b_t M_t m_t) as m'_t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X F C c N n W_t X_t F_t C_t c_t N_t n_t) as n'_t.
  pose proof (fuse_typed Σ Γ a c A C D F l n L N x y z a0 b0 registry W_t X_t a_t c_t A_t C_t D_t F_t
    l_t n_t L_t N_t x_t y_t z_t a0_t b0_t) as fused_m_t.
  pose proof (fuse_typed Σ Γ a b A B D E l m L M p q r a1 b1 registry W_t X_t a_t b_t A_t B_t D_t E_t
    l_t m_t L_t M_t p_t q_t r_t a1_t b1_t) as fused_p_t.
  pose proof (fuse_typed Σ Γ b c B C E F m n M N k j u a2 b2 registry W_t X_t b_t c_t B_t C_t E_t F_t
    m_t n_t M_t N_t k_t j_t u_t a2_t b2_t) as fused_k_t.
  pose proof (directed_pair_transport_typed v s W X a b c D E F l' m' n' x p k z r u eq fused_m fused_p fused_k Σ Γ
    registry W_t X_t a_t b_t c_t D_t E_t F_t l'_t m'_t n'_t x_t p_t k_t z_t r_t u_t eq_t fused_m_t fused_p_t fused_k_t) as fused_t.
  unfold directed_pair_transport_fusion_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry sequential_t)).
  - exact fused_t.
  - exact sequential_t.
Qed.
End Fusion.

Local Definition parameters v s :=
  let W := var 0 in let X := var 1 in
  let map := mapT W X in let eqm := eqm W X in let arr := arrv v s W X in
  let a := var 2 in let b := var 3 in let c := var 4 in
  let A := var 5 in let B := var 6 in let C := var 7 in
  let D := var 8 in let E := var 9 in let F := var 10 in
  let x := var 11 in let p := var 12 in let k := var 13 in
  let y := var 14 in let q := var 15 in let j := var 16 in
  let z := var 17 in let r := var 18 in let u := var 19 in
  let l := var 20 in let m := var 21 in let n := var 22 in
  let L := var 23 in let M := var 24 in let N := var 25 in
  let move := PullbackLiftTotalArrow.move_lift_leg v s W X in
  [star; star; map; map; map; map; map; map; map; map; map;
   arr a c; arr a b; arr b c; arr A C; arr A B; arr B C; arr D F; arr D E; arr E F;
   eqm A a; eqm B b; eqm C c; eqm D A; eqm E B; eqm F C;
   eqT (arr a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k);
   eqT (arr A C) y (move a c A C l n x); eqT (arr A B) q (move a b A B l m p); eqT (arr B C) j (move b c B C m n k);
   eqT (arr D F) z (move A C D F L N y); eqT (arr D E) r (move A B D E L M q); eqT (arr E F) u (move B C E F M N j)].

Local Definition template v s :=
  directed_pair_transport_fusion_type v s (var 32) (var 31) (var 30) (var 29) (var 28) (var 27) (var 26) (var 25) (var 24) (var 23) (var 22) (var 21) (var 20) (var 19) (var 18) (var 17) (var 16) (var 15) (var 14) (var 13) (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 150). destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.


Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  set (D := tel_ctx (parameters v s)).
  assert (formed : derivable [] (j_ctx D)).
  { apply (run_sound [] 105 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  unfold template.
  apply fusion_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?Γ (var ?i) _) =>
    pose proof (variable_derivable [] Γ i _ formed eq_refl) as located;
    first [exact located | destruct v, s; exact located]
  end.
Qed.

Definition directed_pair_transport_fusion v s W X a b c A B C D E F
  x p k y q j z r u l m
  n L M N eq a0 a1 a2 b0 b1 b2 :=
  coh (tel_ctx (parameters v s)) (template v s) [b2;b1;b0;a2;a1;a0;eq;N;M;L;n;m;l;u;r;z;j;q;y;k;p;x;F;E;D;C;B;A;c;b;a;X;W].

Theorem directed_pair_transport_fusion_typed Σ Γ v s W X a b c A B C D E F
  x p k y q j z r u l m
  n L M N eq a0 a1 a2 b0 b1 b2 :
  derivable Σ (j_tm Γ W (star)) ->
  derivable Σ (j_tm Γ X (star)) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ D (mapT W X)) ->
  derivable Σ (j_tm Γ E (mapT W X)) ->
  derivable Σ (j_tm Γ F (mapT W X)) ->
  derivable Σ (j_tm Γ x (arrv v s W X a c)) ->
  derivable Σ (j_tm Γ p (arrv v s W X a b)) ->
  derivable Σ (j_tm Γ k (arrv v s W X b c)) ->
  derivable Σ (j_tm Γ y (arrv v s W X A C)) ->
  derivable Σ (j_tm Γ q (arrv v s W X A B)) ->
  derivable Σ (j_tm Γ j (arrv v s W X B C)) ->
  derivable Σ (j_tm Γ z (arrv v s W X D F)) ->
  derivable Σ (j_tm Γ r (arrv v s W X D E)) ->
  derivable Σ (j_tm Γ u (arrv v s W X E F)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) ->
  derivable Σ (j_tm Γ m (eqm W X B b)) ->
  derivable Σ (j_tm Γ n (eqm W X C c)) ->
  derivable Σ (j_tm Γ L (eqm W X D A)) ->
  derivable Σ (j_tm Γ M (eqm W X E B)) ->
  derivable Σ (j_tm Γ N (eqm W X F C)) ->
  derivable Σ (j_tm Γ eq (eqT (arrv v s W X a c) x (DirectedPostcompositionPair.seq_ v s W X a b c p k))) ->
  derivable Σ (j_tm Γ a0 (eqT (arrv v s W X A C) y (PullbackLiftTotalArrow.move_lift_leg v s W X a c A C l n x))) ->
  derivable Σ (j_tm Γ a1 (eqT (arrv v s W X A B) q (PullbackLiftTotalArrow.move_lift_leg v s W X a b A B l m p))) ->
  derivable Σ (j_tm Γ a2 (eqT (arrv v s W X B C) j (PullbackLiftTotalArrow.move_lift_leg v s W X b c B C m n k))) ->
  derivable Σ (j_tm Γ b0 (eqT (arrv v s W X D F) z (PullbackLiftTotalArrow.move_lift_leg v s W X A C D F L N y))) ->
  derivable Σ (j_tm Γ b1 (eqT (arrv v s W X D E) r (PullbackLiftTotalArrow.move_lift_leg v s W X A B D E L M q))) ->
  derivable Σ (j_tm Γ b2 (eqT (arrv v s W X E F) u (PullbackLiftTotalArrow.move_lift_leg v s W X B C E F M N j))) ->
  derivable Σ (j_tm Γ (directed_pair_transport_fusion v s W X a b c A B C D E F
    x p k y q j z r u l m
    n L M N eq a0 a1 a2 b0 b1 b2)
    (directed_pair_transport_fusion_type v s W X a b c A B C D E F
    x p k y q j z r u l m
    n L M N eq a0 a1 a2 b0 b1 b2)).
Proof.
  intros W_t X_t a_t b_t c_t A_t B_t C_t D_t E_t F_t x_t p_t k_t y_t q_t j_t z_t r_t u_t l_t m_t n_t L_t M_t N_t eq_t a0_t a1_t a2_t b0_t b1_t b2_t.
  set (context := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [b2;b1;b0;a2;a1;a0;eq;N;M;L;n;m;l;u;r;z;j;q;y;k;p;x;F;E;D;C;B;A;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty context T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_transport_fusion_type v s W X a b c A B C D E F
    x p k y q j z r u l m
    n L M N eq a0 a1 a2 b0 b1 b2) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_transport_fusion.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_t).
Qed.
