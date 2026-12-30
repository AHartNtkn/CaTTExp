(* Comparison of the current binary product symbol with its projection equations. *)
From CaTTExp.Kernel Require Import Judgments ProductProjectionEquations.
From CaTTExp.Facts Require Import BinaryPostcompositionComparisons BinaryPostcompositionTyping BinaryProductUniqueness
  CommaObjectFormation ContractionReflexivity EqualityTelescopeFormation ObjectArrowTyping Presupposition ResidualFormation ProductComparisonTyping ProductMixFormation
  ProductPairingBeta ProductProjectionTyping TensorFormation TensorUnit.
Import ListNotations.

Local Lemma binary_product_projection_typed Σ Γ (first : bool) A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (binary_product_projection first A B) (maps [A; B] (if first then A else B))).
Proof. destruct first; [apply proj1_typed|apply proj2_typed]. Qed.

Definition canonical_binary_product_projection (first : bool) A B :=
  let T := tensor A B in let Q := times A B in let n := tensor_m A B in
  let X := if first then A else B in let p := binary_product_projection first A B in
  let π := product_leg first A B in let k := tensor_lift_map A B X p in
  let f := can A B in let fπ := thenm T Q X f π in
  let lhs := binary_comp A B Q X (binary_comp A B T Q n f) π in
  let mid := binary_comp A B T X n fπ in let rhs := binary_comp A B T X n k in
  let beta := product_pairing_beta first A B T
    (tensor_lift_map A B A (proj1 A B)) (tensor_lift_map A B B (proj2 A B)) in
  let assoc := binary_assoc A B T Q X n f π in
  let comp := binary_whisk_equation A B T X n fπ k beta in
  binary_chain false A B X lhs rhs p
    (binary_chain false A B X lhs mid rhs assoc comp) (tensor_beta_witness A B X p).

Theorem canonical_binary_product_projection_typed Σ Γ (first : bool) A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  let X := if first then A else B in
  let T := tensor A B in let Q := times A B in let m := tensor_m A B in
  let lhs := binary_comp A B Q X (binary_comp A B T Q m (can A B)) (product_leg first A B) in
  derivable Σ (j_tm Γ (canonical_binary_product_projection first A B)
    (eqT (maps [A; B] X) lhs (binary_product_projection first A B))).
Proof.
  intros checked A_typed B_typed X T Q m lhs.
  assert (X_typed : derivable Σ (j_tm Γ X star)) by (unfold X; now destruct first).
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as m_typed.
  pose proof (can_typed Σ Γ A B checked A_typed B_typed) as can_typed.
  pose proof (product_leg_typed Σ Γ first A B checked A_typed B_typed) as leg_typed.
  set (p := binary_product_projection first A B).
  set (k := tensor_lift_map A B X p).
  set (π := product_leg first A B).
  set (canπ := thenm T Q X (can A B) π).
  pose proof (binary_product_projection_typed Σ Γ first A B checked A_typed B_typed) as p_typed.
  pose proof (tensor_lift_typed Σ Γ A B X p checked A_typed B_typed X_typed p_typed) as k_typed.
  pose proof (thenm_typed Σ Γ T Q X _ _ T_typed Q_typed X_typed can_typed leg_typed) as canπ_typed.
  set (e := product_pairing_beta first A B T
    (tensor_lift_map A B A (proj1 A B)) (tensor_lift_map A B B (proj2 A B))).
  assert (β : derivable Σ (j_tm Γ e (eqT (maps [T] X) canπ k))).
  { pose proof (proj1_typed Σ Γ A B checked A_typed B_typed) as p1_typed.
    pose proof (proj2_typed Σ Γ A B checked A_typed B_typed) as p2_typed.
    pose proof (tensor_lift_typed Σ Γ A B A _ checked A_typed B_typed A_typed p1_typed) as k1_typed.
    pose proof (tensor_lift_typed Σ Γ A B B _ checked A_typed B_typed B_typed p2_typed) as k2_typed.
    pose proof (product_pairing_beta_typed Σ Γ first A B T _ _ checked A_typed B_typed T_typed k1_typed k2_typed)
      as pairing_beta.
    destruct first; exact pairing_beta. }
  pose proof (binary_whisk_equation_typed Σ Γ A B T X m canπ k e checked A_typed B_typed
    T_typed X_typed m_typed canπ_typed k_typed β) as projected.
  pose proof (binary_assoc_typed Σ Γ A B T Q X m (can A B) π checked A_typed B_typed
    T_typed Q_typed X_typed m_typed can_typed leg_typed) as assoc.
  pose proof (tensor_lift_beta_typed Σ Γ A B X p checked A_typed B_typed X_typed p_typed) as tensor_beta.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q m (can A B) checked A_typed B_typed
    T_typed Q_typed m_typed can_typed) as mcan_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed mcan_typed leg_typed) as lhs_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T X m canπ checked A_typed B_typed
    T_typed X_typed m_typed canπ_typed) as mcanπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T X m k checked A_typed B_typed
    T_typed X_typed m_typed k_typed) as mk_typed.
  pose proof (binary_chain_typed Σ Γ false A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed mcanπ_typed mk_typed assoc projected) as composed.
  exact (binary_chain_typed Σ Γ false A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed mk_typed p_typed composed tensor_beta).
Qed.

Definition binary_product_symbol_projection_witness (first : bool) A B c e :=
  let P := gen (mix_sg A B) 0 in let T := tensor A B in let Q := times A B in
  let X := if first then A else B in
  let m := gen (mix_sg A B) 1 in let n := tensor_m A B in
  let f := cong_T star P Q c in let π := product_leg first A B in let p := binary_product_projection first A B in
  let left := binary_comp A B P Q m f in let right := binary_comp A B T Q n (can A B) in
  let lhs := binary_comp A B Q X left π in let rhs := binary_comp A B Q X right π in
  let projection := binary_comp A B P X m (thenm P Q X f π) in
  let projected := binary_post_equation A B Q X left right e π in
  let assoc := binary_assoc A B P Q X m f π in
  let combined := binary_chain false A B X lhs rhs p projected (canonical_binary_product_projection first A B) in
  binary_chain true A B X projection lhs p assoc combined.

Theorem binary_product_symbol_implies_projection_equation Σ Γ (first : bool) A B c e :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ c (fst (prod1 A B c))) ->
  derivable Σ (j_tm Γ e (snd (prod1 A B c))) ->
  derivable Σ (j_tm Γ (binary_product_symbol_projection_witness first A B c e)
    (binary_product_projection_equation first A B c)).
Proof.
  intros checked A_typed B_typed c_typed e_typed.
  set (P := gen (mix_sg A B) 0). set (T := tensor A B). set (Q := times A B).
  set (X := if first then A else B).
  set (m := gen (mix_sg A B) 1). set (n := tensor_m A B).
  set (f := cong_T star P Q c). set (π := product_leg first A B). set (p := binary_product_projection first A B).
  assert (X_typed : derivable Σ (j_tm Γ X star)) by (unfold X; now destruct first).
  pose proof (product_mix_object_typed Σ Γ A B checked A_typed B_typed) as P_typed.
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (product_mix_generator_typed Σ Γ A B checked A_typed B_typed) as m_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (can_typed Σ Γ A B checked A_typed B_typed) as can_typed.
  pose proof (product_leg_typed Σ Γ first A B checked A_typed B_typed) as leg_typed.
  pose proof (binary_product_projection_typed Σ Γ first A B checked A_typed B_typed) as p_typed.
  pose proof (object_arrow_typed Σ Γ P Q c P_typed Q_typed c_typed) as f_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B P Q m f checked A_typed B_typed
    P_typed Q_typed m_typed f_typed) as left_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q n (can A B) checked A_typed B_typed
    T_typed Q_typed n_typed can_typed) as right_typed.
  pose proof (binary_post_equation_typed Σ Γ A B Q X _ _ e π checked A_typed B_typed
    Q_typed X_typed left_typed right_typed e_typed leg_typed) as projected.
  pose proof (binary_assoc_typed Σ Γ A B P Q X m f π checked A_typed B_typed
    P_typed Q_typed X_typed m_typed f_typed leg_typed) as assoc.
  pose proof (canonical_binary_product_projection_typed Σ Γ first A B checked A_typed B_typed) as can_projection.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed left_typed leg_typed) as lhs_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed right_typed leg_typed) as rhs_typed.
  pose proof (thenm_typed Σ Γ P Q X f π P_typed Q_typed X_typed f_typed leg_typed) as fπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B P X m _ checked A_typed B_typed
    P_typed X_typed m_typed fπ_typed) as left_projection_typed.
  pose proof (binary_chain_typed Σ Γ false A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed rhs_typed p_typed projected can_projection) as combined.
  exact (binary_chain_typed Σ Γ true A B X _ _ _ _ _ checked A_typed B_typed X_typed
    left_projection_typed lhs_typed p_typed assoc combined).
Qed.

Local Definition comparison_from_projection_equation (first : bool) A B c e :=
  let P := gen (mix_sg A B) 0 in let T := tensor A B in let Q := times A B in
  let X := if first then A else B in let p := binary_product_projection first A B in
  let m := gen (mix_sg A B) 1 in let n := tensor_m A B in
  let f := cong_T star P Q c in let π := product_leg first A B in
  let lhs := binary_product_postprojection first A B (binary_comp A B P Q m f) in
  let rhs := binary_product_postprojection first A B (binary_comp A B T Q n (can A B)) in
  let given := binary_comp A B P X m (thenm P Q X f π) in
  let l := binary_chain false A B X lhs given p (binary_assoc A B P Q X m f π) e in
  let r := binary_chain true A B X p rhs rhs (canonical_binary_product_projection first A B)
    (reflT (maps [A; B] X) rhs) in
  binary_chain false A B X lhs p rhs l r.

Local Lemma comparison_from_projection_equation_typed Σ Γ (first : bool) A B c e :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ c (fst (prod1 A B c))) ->
  derivable Σ (j_tm Γ e (binary_product_projection_equation first A B c)) ->
  let P := gen (mix_sg A B) 0 in let T := tensor A B in let Q := times A B in let X := if first then A else B in
  let lhs := binary_product_postprojection first A B (binary_comp A B P Q (gen (mix_sg A B) 1) (cong_T star P Q c)) in
  let rhs := binary_product_postprojection first A B (binary_comp A B T Q (tensor_m A B) (can A B)) in
  derivable Σ (j_tm Γ (comparison_from_projection_equation first A B c e)
    (eqT (maps [A; B] X) lhs rhs)).
Proof.
  intros checked A_typed B_typed c_typed e_typed P T Q X lhs rhs.
  set (m := gen (mix_sg A B) 1). set (n := tensor_m A B).
  set (f := cong_T star P Q c). set (π := product_leg first A B). set (p := binary_product_projection first A B).
  assert (X_typed : derivable Σ (j_tm Γ X star)) by (unfold X; now destruct first).
  pose proof (product_mix_object_typed Σ Γ A B checked A_typed B_typed) as P_typed.
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (product_mix_generator_typed Σ Γ A B checked A_typed B_typed) as m_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (can_typed Σ Γ A B checked A_typed B_typed) as can_typed.
  pose proof (product_leg_typed Σ Γ first A B checked A_typed B_typed) as leg_typed.
  pose proof (binary_product_projection_typed Σ Γ first A B checked A_typed B_typed) as p_typed.
  pose proof (object_arrow_typed Σ Γ P Q c P_typed Q_typed c_typed) as f_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B P Q m f checked A_typed B_typed
    P_typed Q_typed m_typed f_typed) as left_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q n (can A B) checked A_typed B_typed
    T_typed Q_typed n_typed can_typed) as right_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed left_typed leg_typed) as lhs_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed right_typed leg_typed) as rhs_typed.
  pose proof (binary_assoc_typed Σ Γ A B P Q X m f π checked A_typed B_typed
    P_typed Q_typed X_typed m_typed f_typed leg_typed) as assoc.
  pose proof (thenm_typed Σ Γ P Q X f π P_typed Q_typed X_typed f_typed leg_typed) as fπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B P X m _ checked A_typed B_typed
    P_typed X_typed m_typed fπ_typed) as given_typed.
  pose proof (binary_chain_typed Σ Γ false A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed given_typed p_typed assoc e_typed) as left.
  pose proof (canonical_binary_product_projection_typed Σ Γ first A B checked A_typed B_typed) as can_projection.
  assert (refl_rhs : derivable Σ (j_tm Γ (reflT (maps [A; B] X) rhs) (eqT (maps [A; B] X) rhs rhs))).
  { apply (refl_at_typed Σ Γ 2 (maps [A; B] X) rhs rhs).
    apply (equality_type_formation_at_last_gap Σ Γ (maps [A; B] X) rhs rhs);
      [|exact rhs_typed|exact rhs_typed].
    apply maps_formation_iff. split; [exact (term_context _ _ _ _ A_typed)|].
    split; [exact X_typed|now repeat constructor]. }
  pose proof (binary_chain_typed Σ Γ true A B X _ _ _ _ _ checked A_typed B_typed X_typed
    p_typed rhs_typed rhs_typed can_projection refl_rhs) as right.
  exact (binary_chain_typed Σ Γ false A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed p_typed rhs_typed left right).
Qed.

Definition binary_product_symbol_witness A B c e1 e2 :=
  let P := gen (mix_sg A B) 0 in let T := tensor A B in let Q := times A B in
  let p := binary_comp A B P Q (gen (mix_sg A B) 1) (cong_T star P Q c) in
  let q := binary_comp A B T Q (tensor_m A B) (can A B) in
  binary_product_comparison A B p q
    (comparison_from_projection_equation true A B c e1) (comparison_from_projection_equation false A B c e2).

Theorem binary_product_projection_equations_imply_symbol Σ Γ A B c e1 e2 :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ c (fst (prod1 A B c))) ->
  derivable Σ (j_tm Γ e1 (binary_product_projection_equation true A B c)) ->
  derivable Σ (j_tm Γ e2 (binary_product_projection_equation false A B c)) ->
  derivable Σ (j_tm Γ (binary_product_symbol_witness A B c e1 e2) (snd (prod1 A B c))).
Proof.
  intros checked A_typed B_typed c_typed e1_typed e2_typed.
  set (P := gen (mix_sg A B) 0). set (T := tensor A B). set (Q := times A B).
  pose proof (product_mix_object_typed Σ Γ A B checked A_typed B_typed) as P_typed.
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (product_mix_generator_typed Σ Γ A B checked A_typed B_typed) as m_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (can_typed Σ Γ A B checked A_typed B_typed) as can_typed.
  pose proof (object_arrow_typed Σ Γ P Q c P_typed Q_typed c_typed) as f_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B P Q _ _ checked A_typed B_typed
    P_typed Q_typed m_typed f_typed) as p_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q _ _ checked A_typed B_typed
    T_typed Q_typed n_typed can_typed) as q_typed.
  pose proof (comparison_from_projection_equation_typed Σ Γ true A B c e1 checked
    A_typed B_typed c_typed e1_typed) as left.
  pose proof (comparison_from_projection_equation_typed Σ Γ false A B c e2 checked
    A_typed B_typed c_typed e2_typed) as right.
  exact (binary_product_comparison_typed Σ Γ A B _ _ _ _ checked A_typed B_typed p_typed q_typed left right).
Qed.

Theorem binary_product_projection_equations_iff Σ Γ A B c :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ c (fst (prod1 A B c))) ->
  (exists e, derivable Σ (j_tm Γ e (snd (prod1 A B c)))) <->
  (exists e1 e2,
    derivable Σ (j_tm Γ e1 (binary_product_projection_equation true A B c)) /\
    derivable Σ (j_tm Γ e2 (binary_product_projection_equation false A B c))).
Proof.
  intros checked A_typed B_typed c_typed. split.
  - intros (e & typed).
    exists (binary_product_symbol_projection_witness true A B c e),
      (binary_product_symbol_projection_witness false A B c e).
    split; now apply binary_product_symbol_implies_projection_equation.
  - intros (e1 & e2 & left & right).
    exists (binary_product_symbol_witness A B c e1 e2).
    now apply binary_product_projection_equations_imply_symbol.
Qed.
